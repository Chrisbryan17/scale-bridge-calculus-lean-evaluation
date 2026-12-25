import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set MeasureTheory
open Filter Asymptotics
open scoped Interval Topology

noncomputable section

namespace SBC

/-!
# Scale-Bridge Calculus (SBC)

This file formalizes a compact "finite-scale first" presentation of basic
one-variable calculus over `ℝ`.

Core exact primitives:
* `shift f h x = f (x + h)`
* `increment f h x = f (x + h) - f x`
* `finiteSlope f h x = increment f h x / h` for `h ≠ 0`, and `0` at `h = 0`
* `BridgeJet = (value, exact increment)`

Then we bridge back to the standard mathlib derivative/integral API.
-/

/-- Shift by a finite scale `h`. -/
def shift (f : ℝ → ℝ) (h : ℝ) : ℝ → ℝ :=
  fun x => f (x + h)

/-- Exact finite-scale increment. -/
def increment (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  f (x + h) - f x

/-- Exact second finite-scale increment. -/
def secondIncrement (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  f (x + 2 * h) - 2 * f (x + h) + f x

/-- Finite-scale slope, normalized by `h`, with the harmless convention `0` at `h = 0`. -/
def finiteSlope (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  if h = 0 then 0 else increment f h x / h

/-- Second finite-scale slope, normalized by `h^2`, with the harmless convention `0` at `h = 0`. -/
def secondSlope (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  if h = 0 then 0 else secondIncrement f h x / h^2

/-- The bridge jet stores the present value and the exact increment to the next scale point. -/
structure BridgeJet where
  val : ℝ
  inc : ℝ

namespace BridgeJet

/-- Exact jet addition. -/
def add (J K : BridgeJet) : BridgeJet :=
  ⟨J.val + K.val, J.inc + K.inc⟩

/-- Exact scalar multiplication on jets. -/
def smul (c : ℝ) (J : BridgeJet) : BridgeJet :=
  ⟨c * J.val, c * J.inc⟩

/-- Exact jet product. -/
def mul (J K : BridgeJet) : BridgeJet :=
  ⟨J.val * K.val, J.val * K.inc + K.val * J.inc + J.inc * K.inc⟩

/-- Evaluate the transported endpoint represented by the jet. -/
def eval (J : BridgeJet) : ℝ :=
  J.val + J.inc

theorem ext {J K : BridgeJet} (hval : J.val = K.val) (hinc : J.inc = K.inc) : J = K := by
  cases J
  cases K
  cases hval
  cases hinc
  rfl

@[simp] theorem val_add (J K : BridgeJet) :
    (add J K).val = J.val + K.val := by
  rfl

@[simp] theorem inc_add (J K : BridgeJet) :
    (add J K).inc = J.inc + K.inc := by
  rfl

@[simp] theorem val_smul (c : ℝ) (J : BridgeJet) :
    (smul c J).val = c * J.val := by
  rfl

@[simp] theorem inc_smul (c : ℝ) (J : BridgeJet) :
    (smul c J).inc = c * J.inc := by
  rfl

@[simp] theorem val_mul (J K : BridgeJet) :
    (mul J K).val = J.val * K.val := by
  rfl

@[simp] theorem inc_mul (J K : BridgeJet) :
    (mul J K).inc = J.val * K.inc + K.val * J.inc + J.inc * K.inc := by
  rfl

/-- Apply an outer scalar function exactly to a bridge jet. -/
def map (φ : ℝ → ℝ) (J : BridgeJet) : BridgeJet :=
  ⟨φ J.val, φ (eval J) - φ J.val⟩

theorem eval_add (J K : BridgeJet) :
    eval (add J K) = eval J + eval K := by
  simp [eval, add]
  ring_nf

theorem eval_smul (c : ℝ) (J : BridgeJet) :
    eval (smul c J) = c * eval J := by
  simp [eval, smul]
  ring_nf

theorem eval_mul (J K : BridgeJet) :
    eval (mul J K) = eval J * eval K := by
  simp [eval, mul]
  ring_nf

theorem val_map (φ : ℝ → ℝ) (J : BridgeJet) :
    (map φ J).val = φ J.val := by
  rfl

theorem inc_map (φ : ℝ → ℝ) (J : BridgeJet) :
    (map φ J).inc = φ (eval J) - φ J.val := by
  rfl

theorem eval_map (φ : ℝ → ℝ) (J : BridgeJet) :
    eval (map φ J) = φ (eval J) := by
  simp [map, eval]

end BridgeJet

/-- The bridge jet extracted from a function at point `x` and scale `h`. -/
def jetOf (f : ℝ → ℝ) (h x : ℝ) : BridgeJet :=
  ⟨f x, increment f h x⟩

/-- The secant kernel packages exact finite-scale outer change. -/
def secantKernel (φ : ℝ → ℝ) (u δ : ℝ) : ℝ :=
  if δ = 0 then 0 else (φ (u + δ) - φ u) / δ

section ExactScaleAlgebra

 theorem shift_zero (f : ℝ → ℝ) : shift f 0 = f := by
  funext x
  simp [shift]

theorem shift_add (f : ℝ → ℝ) (h k : ℝ) : shift (shift f h) k = shift f (h + k) := by
  funext x
  simp [shift, add_left_comm, add_comm]

 theorem increment_eq_shift_sub (f : ℝ → ℝ) (h x : ℝ) :
    increment f h x = shift f h x - f x := by
  rfl

 theorem increment_zero (f : ℝ → ℝ) (x : ℝ) : increment f 0 x = 0 := by
  simp [increment]

theorem secondIncrement_eq_increment_increment (f : ℝ → ℝ) (h x : ℝ) :
    secondIncrement f h x = increment (fun y => increment f h y) h x := by
  simp [secondIncrement, increment]
  ring_nf

theorem increment_add (f g : ℝ → ℝ) (h x : ℝ) :
    increment (f + g) h x = increment f h x + increment g h x := by
  simp [increment]
  ring_nf

theorem increment_sub (f g : ℝ → ℝ) (h x : ℝ) :
    increment (f - g) h x = increment f h x - increment g h x := by
  simp [increment]
  ring_nf

theorem increment_mul (f g : ℝ → ℝ) (h x : ℝ) :
    increment (f * g) h x =
      f x * increment g h x + g x * increment f h x + increment f h x * increment g h x := by
  simp [increment]
  ring_nf

 theorem finiteSlope_zero (f : ℝ → ℝ) (x : ℝ) : finiteSlope f 0 x = 0 := by
  simp [finiteSlope]

 theorem finiteSlope_add (f g : ℝ → ℝ) (h x : ℝ) :
    finiteSlope (f + g) h x = finiteSlope f h x + finiteSlope g h x := by
  by_cases hh : h = 0
  · simp [finiteSlope, hh]
  · simp [finiteSlope, hh, increment_add, add_div]

theorem finiteSlope_sub (f g : ℝ → ℝ) (h x : ℝ) :
    finiteSlope (f - g) h x = finiteSlope f h x - finiteSlope g h x := by
  by_cases hh : h = 0
  · simp [finiteSlope, hh]
  · simp [finiteSlope, hh, increment]
    field_simp [hh]
    ring_nf

theorem finiteSlope_mul (f g : ℝ → ℝ) (h x : ℝ) :
    finiteSlope (f * g) h x =
      f x * finiteSlope g h x + g x * finiteSlope f h x +
        h * finiteSlope f h x * finiteSlope g h x := by
  by_cases hh : h = 0
  · simp [finiteSlope, hh]
  · simp [finiteSlope, hh, increment_mul]
    field_simp [hh]

 theorem jetOf_add (f g : ℝ → ℝ) (h x : ℝ) :
    jetOf (f + g) h x = BridgeJet.add (jetOf f h x) (jetOf g h x) := by
  apply BridgeJet.ext
  · simp [jetOf, BridgeJet.add]
  · simp [jetOf, BridgeJet.add, increment_add]

 theorem jetOf_mul (f g : ℝ → ℝ) (h x : ℝ) :
    jetOf (f * g) h x = BridgeJet.mul (jetOf f h x) (jetOf g h x) := by
  apply BridgeJet.ext
  · simp [jetOf, BridgeJet.mul]
  · simp [jetOf, BridgeJet.mul, increment_mul]

 theorem jetEval_jetOf (f : ℝ → ℝ) (h x : ℝ) :
    BridgeJet.eval (jetOf f h x) = f (x + h) := by
  simp [BridgeJet.eval, jetOf, increment]

theorem secantKernel_mul_delta (φ : ℝ → ℝ) (u δ : ℝ) :
    secantKernel φ u δ * δ = φ (u + δ) - φ u := by
  by_cases hδ : δ = 0
  · simp [secantKernel, hδ]
  · simp [secantKernel, hδ]

theorem increment_comp_eq_secantKernel_mul_increment (φ f : ℝ → ℝ) (h x : ℝ) :
    increment (fun y => φ (f y)) h x =
      secantKernel φ (f x) (increment f h x) * increment f h x := by
  have hinc : f (x + h) = f x + increment f h x := by
    simp [increment]
  calc
    increment (fun y => φ (f y)) h x
      = φ (f (x + h)) - φ (f x) := by
          rfl
    _ = φ (f x + increment f h x) - φ (f x) := by
          rw [hinc]
    _ = secantKernel φ (f x) (increment f h x) * increment f h x := by
          symm
          exact secantKernel_mul_delta φ (f x) (increment f h x)

theorem finiteSlope_comp_eq_secantKernel_mul_finiteSlope (φ f : ℝ → ℝ) (h x : ℝ) :
    finiteSlope (fun y => φ (f y)) h x =
      secantKernel φ (f x) (increment f h x) * finiteSlope f h x := by
  by_cases hh : h = 0
  · simp [finiteSlope, hh]
  · simp [finiteSlope, hh, increment_comp_eq_secantKernel_mul_increment, mul_div_assoc]

end ExactScaleAlgebra

section ExactScaleExtensions

theorem jetOf_comp_map (φ f : ℝ → ℝ) (h x : ℝ) :
    jetOf (fun y => φ (f y)) h x = BridgeJet.map φ (jetOf f h x) := by
  apply BridgeJet.ext
  · simp [jetOf, BridgeJet.map]
  · simp [jetOf, BridgeJet.map, BridgeJet.eval, increment]

/-- Exact finite-scale reciprocal increment. -/
theorem increment_inv (f : ℝ → ℝ) (h x : ℝ)
    (hx : f x ≠ 0) (hxh : f (x + h) ≠ 0) :
    increment (fun y => (f y)⁻¹) h x =
      - increment f h x / (f x * f (x + h)) := by
  simp [increment]
  field_simp [hx, hxh]

/-- Exact finite-scale reciprocal slope. -/
theorem finiteSlope_inv (f : ℝ → ℝ) (h x : ℝ)
    (hx : f x ≠ 0) (hxh : f (x + h) ≠ 0) :
    finiteSlope (fun y => (f y)⁻¹) h x =
      - finiteSlope f h x / (f x * f (x + h)) := by
  by_cases hh : h = 0
  · simp [finiteSlope, hh]
  · simp [finiteSlope, hh, increment_inv, hx, hxh]
    field_simp [hh, hx, hxh]

/-- Second increment as the defect between consecutive first increments. -/
theorem secondIncrement_eq_increment_sub_increment (f : ℝ → ℝ) (h x : ℝ) :
    secondIncrement f h x = increment f h (x + h) - increment f h x := by
  simp [secondIncrement, increment]
  ring_nf

/-- Second increment is the increment of the first finite-slope field, up to the scale factor `h`. -/
theorem increment_finiteSlope (f : ℝ → ℝ) (h x : ℝ) :
    increment (fun y => finiteSlope f h y) h x = h * secondSlope f h x := by
  by_cases hh : h = 0
  · simp [increment, finiteSlope, secondSlope, hh]
  · simp [increment, finiteSlope, secondSlope, hh, secondIncrement]
    field_simp [hh]
    ring_nf

/-- The second finite-scale slope is the finite slope of the first finite-slope field. -/
theorem secondSlope_eq_finiteSlope_finiteSlope (f : ℝ → ℝ) (h x : ℝ) :
    secondSlope f h x = finiteSlope (fun y => finiteSlope f h y) h x := by
  by_cases hh : h = 0
  · simp [secondSlope, finiteSlope, hh]
  · simp [finiteSlope, secondSlope, hh, increment, secondIncrement]
    field_simp [hh]
    ring_nf

/-- Transport-defect form: the step-to-step change in first finite-slope is exactly `h * secondSlope`. -/
theorem finiteSlope_transport_defect (f : ℝ → ℝ) (h x : ℝ) :
    finiteSlope f h (x + h) - finiteSlope f h x = h * secondSlope f h x := by
  by_cases hh : h = 0
  · simp [finiteSlope, secondSlope, hh]
  · simp [finiteSlope, secondSlope, hh, increment, secondIncrement]
    field_simp [hh]
    ring_nf

/-- Equivalent transport-defect form solved for `secondIncrement`. -/
theorem secondIncrement_eq_h_mul_finiteSlope_transport_defect (f : ℝ → ℝ) (h x : ℝ) :
    secondIncrement f h x = h * (finiteSlope f h (x + h) - finiteSlope f h x) := by
  by_cases hh : h = 0
  · simp [secondIncrement, finiteSlope, hh]
    ring_nf
  · simp [finiteSlope, hh, secondIncrement, increment]
    field_simp [hh]
    ring_nf

/-- Equivalent transport-defect form solved for `secondSlope`. -/
theorem secondSlope_eq_transport_defect_div (f : ℝ → ℝ) (h x : ℝ) :
    secondSlope f h x =
      if h = 0 then 0 else (finiteSlope f h (x + h) - finiteSlope f h x) / h := by
  by_cases hh : h = 0
  · simp [secondSlope, hh]
  · simp [secondSlope, finiteSlope, hh, increment, secondIncrement]
    field_simp [hh]
    ring_nf

/-- The secant-kernel form of jet mapping on the increment slot. -/
theorem bridgeJet_map_inc_eq_secantKernel (φ : ℝ → ℝ) (J : BridgeJet) :
    (BridgeJet.map φ J).inc = secantKernel φ J.val J.inc * J.inc := by
  simp [BridgeJet.map, BridgeJet.eval]
  symm
  exact secantKernel_mul_delta φ J.val J.inc

end ExactScaleExtensions

section ExactScaleQuotientAndResiduals

@[simp] theorem jetOf_const (c h x : ℝ) :
    jetOf (fun _ : ℝ => c) h x = ⟨c, 0⟩ := by
  apply BridgeJet.ext
  · simp [jetOf]
  · simp [jetOf, increment]

@[simp] theorem jetOf_id (h x : ℝ) :
    jetOf (fun y : ℝ => y) h x = ⟨x, h⟩ := by
  apply BridgeJet.ext
  · simp [jetOf]
  · simp [jetOf, increment]

theorem jetOf_div (f g : ℝ → ℝ) (h x : ℝ) :
    jetOf (fun y => f y / g y) h x =
      BridgeJet.mul (jetOf f h x) (BridgeJet.map (fun u => u⁻¹) (jetOf g h x)) := by
  apply BridgeJet.ext
  · simp [jetOf, BridgeJet.mul, BridgeJet.map, div_eq_mul_inv]
  · simp [jetOf, BridgeJet.mul, BridgeJet.map, increment, BridgeJet.eval]
    ring_nf

theorem increment_eq_h_mul_finiteSlope (f : ℝ → ℝ) (h x : ℝ) :
    increment f h x = h * finiteSlope f h x := by
  by_cases hh : h = 0
  · simp [increment, finiteSlope, hh]
  · simp [finiteSlope, hh, increment]
    field_simp [hh]

theorem secondIncrement_eq_h_sq_mul_secondSlope (f : ℝ → ℝ) (h x : ℝ) :
    secondIncrement f h x = h^2 * secondSlope f h x := by
  by_cases hh : h = 0
  · simp [secondIncrement, secondSlope, hh]
    ring_nf
  · simp [secondSlope, hh, secondIncrement]
    field_simp [hh]

/-- Exact finite-scale quotient increment. -/
theorem increment_div (f g : ℝ → ℝ) (h x : ℝ)
    (gx : g x ≠ 0) (gxh : g (x + h) ≠ 0) :
    increment (fun y => f y / g y) h x =
      (g x * increment f h x - f x * increment g h x) / (g x * g (x + h)) := by
  simp [increment]
  field_simp [gx, gxh]
  ring_nf

/-- Exact finite-scale quotient slope. -/
theorem finiteSlope_div (f g : ℝ → ℝ) (h x : ℝ)
    (gx : g x ≠ 0) (gxh : g (x + h) ≠ 0) :
    finiteSlope (fun y => f y / g y) h x =
      (g x * finiteSlope f h x - f x * finiteSlope g h x) / (g x * g (x + h)) := by
  by_cases hh : h = 0
  · simp [finiteSlope, hh]
  · simp [finiteSlope, hh, increment_div, gx, gxh]
    field_simp [hh, gx, gxh]

/-- Exact first-order bridge residual relative to a candidate slope `f'`. -/
def firstBridgeResidual (f : ℝ → ℝ) (f' x h : ℝ) : ℝ :=
  increment f h x - h * f'

/-- Exact second-order bridge residual relative to a candidate second slope `s`. -/
def secondBridgeResidual (f : ℝ → ℝ) (s x h : ℝ) : ℝ :=
  secondIncrement f h x - h^2 * s

theorem firstBridgeResidual_eq_h_mul (f : ℝ → ℝ) (f' x h : ℝ) :
    firstBridgeResidual f f' x h = h * (finiteSlope f h x - f') := by
  by_cases hh : h = 0
  · simp [firstBridgeResidual, finiteSlope, hh, increment]
  · simp [firstBridgeResidual, finiteSlope, hh, increment]
    field_simp [hh]

theorem secondBridgeResidual_eq_h_sq_mul (f : ℝ → ℝ) (s x h : ℝ) :
    secondBridgeResidual f s x h = h^2 * (secondSlope f h x - s) := by
  by_cases hh : h = 0
  · simp [secondBridgeResidual, secondSlope, secondIncrement, hh]
    ring_nf
  · simp [secondBridgeResidual, secondSlope, secondIncrement, hh]
    field_simp [hh]

/-- Exact one-step reconstruction from the finite slope. -/
theorem reconstruct_one_step (f : ℝ → ℝ) (h x : ℝ) :
    f (x + h) = f x + h * finiteSlope f h x := by
  calc
    f (x + h) = f x + increment f h x := by
      simp [increment]
    _ = f x + h * finiteSlope f h x := by
      rw [increment_eq_h_mul_finiteSlope]

/-- Exact two-step reconstruction from the second slope. -/
theorem reconstruct_two_step (f : ℝ → ℝ) (h x : ℝ) :
    f (x + 2 * h) = 2 * f (x + h) - f x + h^2 * secondSlope f h x := by
  have h₂ := secondIncrement_eq_h_sq_mul_secondSlope f h x
  calc
    f (x + 2 * h)
        = secondIncrement f h x + 2 * f (x + h) - f x := by
            simp [secondIncrement]
            ring_nf
    _ = h^2 * secondSlope f h x + 2 * f (x + h) - f x := by
            rw [h₂]
    _ = 2 * f (x + h) - f x + h^2 * secondSlope f h x := by
            ring_nf

/-- The quotient law written directly at the jet level. -/
theorem jetOf_div_map (f g : ℝ → ℝ) (h x : ℝ) :
    jetOf (fun y => f y / g y) h x =
      BridgeJet.mul (jetOf f h x) (BridgeJet.map (fun u => u⁻¹) (jetOf g h x)) := by
  exact jetOf_div f g h x

end ExactScaleQuotientAndResiduals

section AsymptoticBridge

/-- First residual normalized by `h`, with a total definition at `h = 0`. -/
def normalizedFirstBridgeResidual (f : ℝ → ℝ) (f' x h : ℝ) : ℝ :=
  if h = 0 then 0 else firstBridgeResidual f f' x h / h

/-- The first bridge residual is exactly the standard shifted first-order error term. -/
theorem firstBridgeResidual_eq_shift_error (f : ℝ → ℝ) (f' x h : ℝ) :
    firstBridgeResidual f f' x h = f (x + h) - f x - h * f' := by
  simp [firstBridgeResidual, increment]

/-- SBC first residual is exactly the `o(h)` error term for differentiability. -/
theorem hasDerivAt_iff_firstBridgeResidual_isLittleO
    (f : ℝ → ℝ) (f' x : ℝ) :
    HasDerivAt f f' x ↔
      (fun h : ℝ => firstBridgeResidual f f' x h) =o[𝓝 0] fun h : ℝ => h := by
  simpa [firstBridgeResidual_eq_shift_error, smul_eq_mul] using
    (hasDerivAt_iff_isLittleO_nhds_zero (f := f) (f' := f') (x := x))

/-- Forward direction of the residual little-o characterization. -/
theorem HasDerivAt.firstBridgeResidual_isLittleO
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    (fun h : ℝ => firstBridgeResidual f f' x h) =o[𝓝 0] fun h : ℝ => h := by
  exact (hasDerivAt_iff_firstBridgeResidual_isLittleO f f' x).mp hf

/-- Reverse direction of the residual little-o characterization. -/
theorem HasDerivAt.of_firstBridgeResidual_isLittleO
    {f : ℝ → ℝ} {f' x : ℝ}
    (hf :
      (fun h : ℝ => firstBridgeResidual f f' x h) =o[𝓝 0] fun h : ℝ => h) :
    HasDerivAt f f' x := by
  exact (hasDerivAt_iff_firstBridgeResidual_isLittleO f f' x).mpr hf

/-- At nonzero scale, finite slope is the classical shifted slope at basepoint `x`. -/
theorem finiteSlope_eq_shiftedSlope (f : ℝ → ℝ) (h x : ℝ) :
    finiteSlope f h x = slope f x (x + h) := by
  by_cases hh : h = 0
  · simp [finiteSlope, hh]
  · simp [finiteSlope, increment, slope_def_field, hh]

/-- The finite slope converges to the derivative on the punctured neighborhood of `0`. -/
theorem HasDerivAt.tendsto_finiteSlope
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Tendsto (fun h : ℝ => finiteSlope f h x) (𝓝[≠] 0) (𝓝 f') := by
  refine hf.tendsto_slope_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  simp [finiteSlope, increment, hne, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Right-sided finite-slope convergence. -/
theorem HasDerivAt.tendsto_finiteSlope_right
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Tendsto (fun h : ℝ => finiteSlope f h x) (𝓝[>] 0) (𝓝 f') := by
  exact (HasDerivAt.tendsto_finiteSlope hf).mono_left (nhdsGT_le_nhdsNE 0)

/-- Left-sided finite-slope convergence. -/
theorem HasDerivAt.tendsto_finiteSlope_left
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Tendsto (fun h : ℝ => finiteSlope f h x) (𝓝[<] 0) (𝓝 f') := by
  exact (HasDerivAt.tendsto_finiteSlope hf).mono_left (nhdsLT_le_nhdsNE 0)

/-- Normalized first residual equals finite slope minus the candidate derivative off `h = 0`. -/
theorem normalizedFirstBridgeResidual_eq
    (f : ℝ → ℝ) (f' x h : ℝ) :
    normalizedFirstBridgeResidual f f' x h =
      if h = 0 then 0 else finiteSlope f h x - f' := by
  by_cases hh : h = 0
  · simp [normalizedFirstBridgeResidual, hh]
  · simp [normalizedFirstBridgeResidual, firstBridgeResidual, finiteSlope, increment, hh]
    field_simp [hh]

/-- The normalized first residual tends to `0` on the punctured neighborhood. -/
theorem HasDerivAt.tendsto_normalizedFirstBridgeResidual
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Tendsto (fun h : ℝ => normalizedFirstBridgeResidual f f' x h)
      (𝓝[≠] 0) (𝓝 0) := by
  have hs : Tendsto (fun h : ℝ => finiteSlope f h x - f')
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using
      ((HasDerivAt.tendsto_finiteSlope hf).sub
        (show Tendsto (fun _ : ℝ => f') (𝓝[≠] 0) (𝓝 f') from tendsto_const_nhds))
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  simp [normalizedFirstBridgeResidual_eq, hne]

/-- A differentiable point gives the same punctured finite-slope limit via `deriv`. -/
theorem DifferentiableAt.tendsto_finiteSlope_deriv
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => finiteSlope f h x)
      (𝓝[≠] 0) (𝓝 (deriv f x)) := by
  simpa [hf.hasDerivAt.deriv] using HasDerivAt.tendsto_finiteSlope hf.hasDerivAt

end AsymptoticBridge

section SecondOrderAsymptoticBridge

/-- Quadratic bridge model around `x` with candidate second derivative `s`. -/
def quadraticBridgeModel (f : ℝ → ℝ) (x h s : ℝ) : ℝ :=
  f x + h * deriv f x + (h^2 / 2) * s

/-- One-step quadratic remainder, using the second iterated derivative at `x`. -/
def quadraticBridgeRemainder (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f (x + h) - quadraticBridgeModel f x h (iteratedDeriv 2 f x)

/-- Two-step quadratic remainder, using the second iterated derivative at `x`. -/
def quadraticBridgeRemainderTwoStep (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f (x + 2 * h) - quadraticBridgeModel f x (2 * h) (iteratedDeriv 2 f x)

/-- Second residual normalized by `h^2`, with a total definition at `h = 0`. -/
def normalizedSecondBridgeResidual (f : ℝ → ℝ) (s x h : ℝ) : ℝ :=
  if h = 0 then 0 else secondBridgeResidual f s x h / h^2

/-- Direct shifted-error form of the second bridge residual. -/
theorem secondBridgeResidual_eq_shift_error
    (f : ℝ → ℝ) (s x h : ℝ) :
    secondBridgeResidual f s x h =
      f (x + 2 * h) - 2 * f (x + h) + f x - h^2 * s := by
  simp [secondBridgeResidual, secondIncrement]

/-- The quadratic bridge model has exact second increment `h^2 * s`. -/
theorem quadraticBridgeModel_secondIncrement_exact
    (f : ℝ → ℝ) (x h s : ℝ) :
    secondIncrement (fun t => quadraticBridgeModel f x t s) h 0 = h^2 * s := by
  simp [quadraticBridgeModel, secondIncrement]
  ring_nf

/-- Equivalent exact statement at the residual level. -/
theorem secondBridgeResidual_quadraticBridgeModel_zero
    (f : ℝ → ℝ) (x h s : ℝ) :
    secondBridgeResidual (fun t => quadraticBridgeModel f x t s) s 0 h = 0 := by
  simp [secondBridgeResidual_eq_shift_error, quadraticBridgeModel]
  ring_nf

/-- The quadratic bridge model is the degree-2 Taylor polynomial evaluated at `x + h`. -/
theorem quadraticBridgeModel_eq_taylorWithinEval_two_univ
    (f : ℝ → ℝ) (x h : ℝ) :
    quadraticBridgeModel f x h (iteratedDeriv 2 f x) =
      taylorWithinEval f 2 Set.univ x (x + h) := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, taylorWithinEval_succ, taylorWithinEval_succ]
  simp [quadraticBridgeModel, iteratedDerivWithin_univ, iteratedDeriv_one]
  ring_nf
  simp

/-- Same identification at step `2h`. -/
theorem quadraticBridgeModel_two_step_eq_taylorWithinEval_two_univ
    (f : ℝ → ℝ) (x h : ℝ) :
    quadraticBridgeModel f x (2 * h) (iteratedDeriv 2 f x) =
      taylorWithinEval f 2 Set.univ x (x + 2 * h) := by
  simpa using quadraticBridgeModel_eq_taylorWithinEval_two_univ f x (2 * h)

/-- Exact decomposition of the second bridge residual into one-step Taylor remainders. -/
theorem secondBridgeResidual_eq_quadraticRemainder_combo
    (f : ℝ → ℝ) (x h : ℝ) :
    secondBridgeResidual f (iteratedDeriv 2 f x) x h =
      quadraticBridgeRemainderTwoStep f x h - 2 * quadraticBridgeRemainder f x h := by
  simp [quadraticBridgeRemainderTwoStep, quadraticBridgeRemainder,
    secondBridgeResidual_eq_shift_error, quadraticBridgeModel]
  ring_nf

/-- One-step quadratic remainder is little-o of `h^2`. -/
theorem ContDiff.quadraticBridgeRemainder_isLittleO
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    (fun h : ℝ => quadraticBridgeRemainder f x h) =o[𝓝 0] fun h : ℝ => h^2 := by
  have ht :
      (fun y : ℝ => f y - taylorWithinEval f 2 Set.univ x y) =o[𝓝 x] fun y : ℝ => (y - x)^2 :=
    taylor_isLittleO_univ (x₀ := x) (n := 2) hf
  have hk : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 x) := by
    simpa using
      ((show Tendsto (fun _ : ℝ => x) (𝓝 0) (𝓝 x) from tendsto_const_nhds).add tendsto_id)
  have hcomp := ht.comp_tendsto hk
  refine hcomp.congr ?_ ?_
  · intro h
    simp [Function.comp, quadraticBridgeRemainder, quadraticBridgeModel_eq_taylorWithinEval_two_univ]
  · intro h
    simp [Function.comp]

/-- Two-step quadratic remainder is also little-o of `h^2`. -/
theorem ContDiff.quadraticBridgeRemainderTwoStep_isLittleO
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    (fun h : ℝ => quadraticBridgeRemainderTwoStep f x h) =o[𝓝 0] fun h : ℝ => h^2 := by
  have hk : Tendsto (fun h : ℝ => (2 : ℝ) * h) (𝓝 0) (𝓝 0) := by
    simpa using
      ((show Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 0) (𝓝 (2 : ℝ)) from tendsto_const_nhds).mul
        tendsto_id)
  have hquad := (ContDiff.quadraticBridgeRemainder_isLittleO hf (x := x)).comp_tendsto hk
  have hquad' :
      (fun h : ℝ => quadraticBridgeRemainderTwoStep f x h) =o[𝓝 0]
        fun h : ℝ => (4 : ℝ) * h^2 := by
    refine hquad.congr ?_ ?_
    · intro h
      rfl
    · intro h
      simp [Function.comp]
      ring_nf
  exact hquad'.of_const_mul_right

/-- Full second-order bridge residual little-o theorem, in iterated-derivative form. -/
theorem ContDiff.secondBridgeResidual_isLittleO_iteratedDeriv
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    (fun h : ℝ => secondBridgeResidual f (iteratedDeriv 2 f x) x h)
      =o[𝓝 0] fun h : ℝ => h^2 := by
  have h1 := ContDiff.quadraticBridgeRemainder_isLittleO hf (x := x)
  have h2 := ContDiff.quadraticBridgeRemainderTwoStep_isLittleO hf (x := x)
  have hcombo :
      (fun h : ℝ => quadraticBridgeRemainderTwoStep f x h - 2 * quadraticBridgeRemainder f x h)
        =o[𝓝 0] fun h : ℝ => h^2 := by
    exact h2.sub (h1.const_mul_left 2)
  simpa [secondBridgeResidual_eq_quadraticRemainder_combo] using hcombo

/-- Normalized second residual is second slope minus the candidate second coefficient off `0`. -/
theorem normalizedSecondBridgeResidual_eq
    (f : ℝ → ℝ) (s x h : ℝ) :
    normalizedSecondBridgeResidual f s x h =
      if h = 0 then 0 else secondSlope f h x - s := by
  by_cases hh : h = 0
  · simp [normalizedSecondBridgeResidual, hh]
  · simp [normalizedSecondBridgeResidual, secondBridgeResidual_eq_h_sq_mul, hh]

/-- The normalized second residual tends to `0` under `ContDiff ℝ 2`. -/
theorem ContDiff.tendsto_normalizedSecondBridgeResidual
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun h : ℝ =>
        normalizedSecondBridgeResidual f (iteratedDeriv 2 f x) x h)
      (𝓝[≠] 0) (𝓝 0) := by
  have hres := ContDiff.secondBridgeResidual_isLittleO_iteratedDeriv hf (x := x)
  have hquot :
      Tendsto
        (fun h : ℝ => secondBridgeResidual f (iteratedDeriv 2 f x) x h / h^2)
        (𝓝 0) (𝓝 0) := by
    rw [Asymptotics.isLittleO_iff_tendsto] at hres
    · exact hres
    · intro h hh
      have h0 : h = 0 := by
        simpa using (sq_eq_zero_iff.mp hh)
      simp [secondBridgeResidual, secondIncrement, h0]
      ring_nf
  refine (hquot.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  simp [normalizedSecondBridgeResidual, hne]

/-- The second finite-scale slope converges to the second iterated derivative. -/
theorem ContDiff.tendsto_secondSlope_iteratedDeriv
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun h : ℝ => secondSlope f h x) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 f x)) := by
  have hnorm := ContDiff.tendsto_normalizedSecondBridgeResidual hf (x := x)
  have hsub : Tendsto (fun h : ℝ => secondSlope f h x - iteratedDeriv 2 f x)
      (𝓝[≠] 0) (𝓝 0) := by
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
    simp [normalizedSecondBridgeResidual_eq, hne]
  have hconst :
      Tendsto (fun _ : ℝ => iteratedDeriv 2 f x) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 f x)) :=
    tendsto_const_nhds
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hconst.add hsub

/-- Iterated second derivative equals `deriv (deriv f)` pointwise. -/
theorem iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  simpa [iteratedDeriv_one] using (iteratedDeriv_succ' (n := 1) (f := f))

/-- Full second-order bridge residual little-o theorem, classical `deriv (deriv f)` form. -/
theorem ContDiff.secondBridgeResidual_isLittleO_deriv_deriv
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    (fun h : ℝ => secondBridgeResidual f (deriv (deriv f) x) x h)
      =o[𝓝 0] fun h : ℝ => h^2 := by
  simpa [iteratedDeriv_two_eq_deriv_deriv] using
    ContDiff.secondBridgeResidual_isLittleO_iteratedDeriv hf (x := x)

/-- The second finite-scale slope converges to `deriv (deriv f) x`. -/
theorem ContDiff.tendsto_secondSlope_deriv_deriv
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun h : ℝ => secondSlope f h x) (𝓝[≠] 0) (𝓝 (deriv (deriv f) x)) := by
  simpa [iteratedDeriv_two_eq_deriv_deriv] using
    ContDiff.tendsto_secondSlope_iteratedDeriv hf (x := x)

end SecondOrderAsymptoticBridge

section MultivariateDirectionalCore

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Restrict `f` to the affine line through `x` in direction `v`. -/
def curveAlong (f : E → F) (x v : E) : ℝ → F :=
  fun t => f (x + t • v)

/-- Exact line increment. -/
def lineIncrement (g : ℝ → F) (h t : ℝ) : F :=
  g (t + h) - g t

/-- Exact line finite slope, totalized at `h = 0`. -/
def lineFiniteSlope (g : ℝ → F) (h t : ℝ) : F :=
  if h = 0 then 0 else h⁻¹ • lineIncrement g h t

/-- Exact line second increment. -/
def lineSecondIncrement (g : ℝ → F) (h t : ℝ) : F :=
  g (t + 2 * h) - 2 • g (t + h) + g t

/-- Exact line second slope, totalized at `h = 0`. -/
def lineSecondSlope (g : ℝ → F) (h t : ℝ) : F :=
  if h = 0 then 0 else (h^2)⁻¹ • lineSecondIncrement g h t

/-- Exact line second residual with candidate coefficient `s`. -/
def lineSecondBridgeResidual (g : ℝ → F) (s : F) (t h : ℝ) : F :=
  lineSecondIncrement g h t - h^2 • s

/-- Restrict the existing scalar second derivative bridge identity to vector-valued line traces. -/
theorem iteratedDeriv_two_eq_deriv_deriv_vec (g : ℝ → F) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  simpa [iteratedDeriv_one] using (iteratedDeriv_succ' (n := 1) (f := g))

/-- Exact directional increment at step `h` from basepoint `x` along direction `v`. -/
def directionalIncrement (f : E → F) (x v : E) (h : ℝ) : F :=
  f (x + h • v) - f x

/-- Exact directional finite slope, totalized at `h = 0`. -/
def directionalFiniteSlope (f : E → F) (x v : E) (h : ℝ) : F :=
  if h = 0 then 0 else h⁻¹ • directionalIncrement f x v h

/-- Exact directional second increment. -/
def directionalSecondIncrement (f : E → F) (x v : E) (h : ℝ) : F :=
  f (x + (2 * h) • v) - 2 • f (x + h • v) + f x

/-- Exact directional second slope, totalized at `h = 0`. -/
def directionalSecondSlope (f : E → F) (x v : E) (h : ℝ) : F :=
  if h = 0 then 0 else (h^2)⁻¹ • directionalSecondIncrement f x v h

/-- Generic multivariate residual for the Fréchet bridge. -/
def frechetBridgeResidual (f : E → F) (L : E →L[ℝ] F) (x y : E) : F :=
  f y - f x - L (y - x)

/-- Directional residual induced by a candidate Fréchet derivative `L`. -/
def directionalBridgeResidual (f : E → F) (L : E →L[ℝ] F)
    (x v : E) (h : ℝ) : F :=
  directionalIncrement f x v h - h • (L v)

/-- Normalized directional residual, totalized at `h = 0`. -/
def normalizedDirectionalBridgeResidual (f : E → F) (L : E →L[ℝ] F)
    (x v : E) (h : ℝ) : F :=
  if h = 0 then 0 else h⁻¹ • directionalBridgeResidual f L x v h

/-- Directional second residual with candidate coefficient `s`. -/
def directionalSecondBridgeResidual (f : E → F) (s : F) (x v : E) (h : ℝ) : F :=
  directionalSecondIncrement f x v h - h^2 • s

/-- Normalized directional second residual, totalized at `h = 0`. -/
def normalizedDirectionalSecondBridgeResidual (f : E → F) (s : F)
    (x v : E) (h : ℝ) : F :=
  if h = 0 then 0 else (h^2)⁻¹ • directionalSecondBridgeResidual f s x v h

theorem lineIncrement_mul (f g : ℝ → ℝ) (h t : ℝ) :
    lineIncrement (fun y => f y * g y) h t =
      f t * lineIncrement g h t + g t * lineIncrement f h t +
        lineIncrement f h t * lineIncrement g h t := by
  simp [lineIncrement]
  ring_nf

theorem lineFiniteSlope_mul (f g : ℝ → ℝ) (h t : ℝ) :
    lineFiniteSlope (fun y => f y * g y) h t =
      f t * lineFiniteSlope g h t + g t * lineFiniteSlope f h t +
        h * lineFiniteSlope f h t * lineFiniteSlope g h t := by
  by_cases hh : h = 0
  · simp [lineFiniteSlope, hh]
  · simp [lineFiniteSlope, hh, lineIncrement_mul]
    field_simp [hh]

theorem lineReconstruct_one_step (g : ℝ → F) (h t : ℝ) :
    g (t + h) = g t + h • lineFiniteSlope g h t := by
  by_cases hh : h = 0
  · simp [lineFiniteSlope, hh]
  · rw [lineFiniteSlope, if_neg hh, smul_smul, mul_inv_cancel₀ hh, one_smul]
    simp [lineIncrement]

theorem lineReconstruct_two_step (g : ℝ → F) (h t : ℝ) :
    g (t + 2 * h) = 2 • g (t + h) - g t + h^2 • lineSecondSlope g h t := by
  by_cases hh : h = 0
  · simp [lineSecondSlope, hh, two_smul, sub_eq_add_neg, add_assoc]
  · have hsq : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    rw [lineSecondSlope, if_neg hh, smul_smul, mul_inv_cancel₀ hsq, one_smul]
    simp [lineSecondIncrement, sub_eq_add_neg, two_smul, add_assoc, add_left_comm, add_comm]
    abel_nf

theorem lineFiniteSlope_transport_defect (g : ℝ → F) (h t : ℝ) :
    lineFiniteSlope g h (t + h) - lineFiniteSlope g h t =
      h • lineSecondSlope g h t := by
  by_cases hh : h = 0
  · simp [lineFiniteSlope, lineSecondSlope, hh]
  · have hsq : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    have hcoeff : h * (h ^ 2)⁻¹ = h⁻¹ := by
      field_simp [hh]
    rw [lineFiniteSlope, if_neg hh, lineFiniteSlope, if_neg hh, ← smul_sub]
    rw [lineSecondSlope, if_neg hh, smul_smul, hcoeff]
    simp [lineIncrement, lineSecondIncrement, sub_eq_add_neg, two_smul,
      add_assoc, add_left_comm, add_comm]
    have hsum : h + (h + t) = t + 2 * h := by ring
    simp [hsum, add_assoc, add_comm]

omit [NormedSpace ℝ F] in
theorem directionalIncrement_eq_curve_increment
    (f : E → F) (x v : E) (h t : ℝ) :
    directionalIncrement f (x + t • v) v h = lineIncrement (curveAlong f x v) h t := by
  simp [directionalIncrement, lineIncrement, curveAlong, add_assoc, add_smul]

theorem directionalFiniteSlope_eq_curve_finiteSlope
    (f : E → F) (x v : E) (h t : ℝ) :
    directionalFiniteSlope f (x + t • v) v h = lineFiniteSlope (curveAlong f x v) h t := by
  by_cases hh : h = 0
  · simp [directionalFiniteSlope, lineFiniteSlope, hh]
  · simp [directionalFiniteSlope, lineFiniteSlope, hh,
      directionalIncrement_eq_curve_increment]

omit [NormedSpace ℝ F] in
theorem directionalSecondIncrement_eq_curve_secondIncrement
    (f : E → F) (x v : E) (h t : ℝ) :
    directionalSecondIncrement f (x + t • v) v h = lineSecondIncrement (curveAlong f x v) h t := by
  simp [directionalSecondIncrement, lineSecondIncrement, curveAlong, add_assoc, add_smul]

theorem directionalSecondSlope_eq_curve_secondSlope
    (f : E → F) (x v : E) (h t : ℝ) :
    directionalSecondSlope f (x + t • v) v h = lineSecondSlope (curveAlong f x v) h t := by
  by_cases hh : h = 0
  · simp [directionalSecondSlope, lineSecondSlope, hh]
  · simp [directionalSecondSlope, lineSecondSlope, hh,
      directionalSecondIncrement_eq_curve_secondIncrement]

omit [NormedSpace ℝ F] in
theorem directionalIncrement_add
    (f g : E → F) (x v : E) (h : ℝ) :
    directionalIncrement (fun y => f y + g y) x v h =
      directionalIncrement f x v h + directionalIncrement g x v h := by
  simp [directionalIncrement, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

theorem directionalIncrement_smul
    (c : E → ℝ) (f : E → F) (x v : E) (h : ℝ) :
    directionalIncrement (fun y => c y • f y) x v h =
      c x • directionalIncrement f x v h
        + directionalIncrement c x v h • f x
        + directionalIncrement c x v h • directionalIncrement f x v h := by
  have hc : c (x + h • v) = c x + directionalIncrement c x v h := by
    simp [directionalIncrement]
  have hf' : f (x + h • v) = f x + directionalIncrement f x v h := by
    simp [directionalIncrement]
  calc
    directionalIncrement (fun y => c y • f y) x v h
      = c (x + h • v) • f (x + h • v) - c x • f x := by
          simp [directionalIncrement]
    _ = (c x + directionalIncrement c x v h) • (f x + directionalIncrement f x v h) -
          c x • f x := by
          rw [hc, hf']
    _ = c x • directionalIncrement f x v h
          + directionalIncrement c x v h • f x
          + directionalIncrement c x v h • directionalIncrement f x v h := by
          simp [smul_add, add_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

theorem directionalIncrement_mul
    (f g : E → ℝ) (x v : E) (h : ℝ) :
    directionalIncrement (fun y => f y * g y) x v h =
      f x * directionalIncrement g x v h
        + g x * directionalIncrement f x v h
        + directionalIncrement f x v h * directionalIncrement g x v h := by
  simp [directionalIncrement]
  ring_nf

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem directionalIncrement_comp
    (g : F → G) (f : E → F) (x v : E) (h : ℝ) :
    directionalIncrement (g ∘ f) x v h =
      g (f x + directionalIncrement f x v h) - g (f x) := by
  simp [directionalIncrement, Function.comp]

theorem directionalFiniteSlope_add
    (f g : E → F) (x v : E) (h : ℝ) :
    directionalFiniteSlope (fun y => f y + g y) x v h =
      directionalFiniteSlope f x v h + directionalFiniteSlope g x v h := by
  by_cases hh : h = 0
  · simp [directionalFiniteSlope, hh]
  · simp [directionalFiniteSlope, directionalIncrement_add, hh, smul_add]

theorem directionalFiniteSlope_mul
    (f g : E → ℝ) (x v : E) (h : ℝ) :
    directionalFiniteSlope (fun y => f y * g y) x v h =
      f x * directionalFiniteSlope g x v h
        + g x * directionalFiniteSlope f x v h
        + h * directionalFiniteSlope f x v h * directionalFiniteSlope g x v h := by
  have hfg :
      directionalFiniteSlope (fun y => f y * g y) x v h =
        lineFiniteSlope (curveAlong (fun y => f y * g y) x v) h 0 := by
    simpa using
      (directionalFiniteSlope_eq_curve_finiteSlope (f := fun y => f y * g y)
        (x := x) (v := v) (h := h) (t := 0))
  have hf0 :
      directionalFiniteSlope f x v h = lineFiniteSlope (curveAlong f x v) h 0 := by
    simpa using
      (directionalFiniteSlope_eq_curve_finiteSlope (f := f)
        (x := x) (v := v) (h := h) (t := 0))
  have hg0 :
      directionalFiniteSlope g x v h = lineFiniteSlope (curveAlong g x v) h 0 := by
    simpa using
      (directionalFiniteSlope_eq_curve_finiteSlope (f := g)
        (x := x) (v := v) (h := h) (t := 0))
  rw [hfg, hf0, hg0]
  simpa [curveAlong] using lineFiniteSlope_mul (curveAlong f x v) (curveAlong g x v) h 0

theorem directionalReconstruct_one_step
    (f : E → F) (x v : E) (h : ℝ) :
    f (x + h • v) = f x + h • directionalFiniteSlope f x v h := by
  have hs :
      directionalFiniteSlope f x v h = lineFiniteSlope (curveAlong f x v) h 0 := by
    simpa using
      (directionalFiniteSlope_eq_curve_finiteSlope (f := f)
        (x := x) (v := v) (h := h) (t := 0))
  rw [hs]
  simpa [curveAlong] using (lineReconstruct_one_step (curveAlong f x v) h 0)

theorem directionalReconstruct_two_step
    (f : E → F) (x v : E) (h : ℝ) :
    f (x + (2 * h) • v) =
      2 • f (x + h • v) - f x + h^2 • directionalSecondSlope f x v h := by
  have hs :
      directionalSecondSlope f x v h = lineSecondSlope (curveAlong f x v) h 0 := by
    simpa using
      (directionalSecondSlope_eq_curve_secondSlope (f := f)
        (x := x) (v := v) (h := h) (t := 0))
  rw [hs]
  simpa [curveAlong] using (lineReconstruct_two_step (curveAlong f x v) h 0)

theorem directionalSecondSlope_transport_defect
    (f : E → F) (x v : E) (h : ℝ) :
    directionalFiniteSlope f (x + h • v) v h - directionalFiniteSlope f x v h =
      h • directionalSecondSlope f x v h := by
  have hs1 :
      directionalFiniteSlope f (x + h • v) v h = lineFiniteSlope (curveAlong f x v) h h := by
    simpa using
      (directionalFiniteSlope_eq_curve_finiteSlope (f := f)
        (x := x) (v := v) (h := h) (t := h))
  have hs0 :
      directionalFiniteSlope f x v h = lineFiniteSlope (curveAlong f x v) h 0 := by
    simpa using
      (directionalFiniteSlope_eq_curve_finiteSlope (f := f)
        (x := x) (v := v) (h := h) (t := 0))
  have hs2 :
      directionalSecondSlope f x v h = lineSecondSlope (curveAlong f x v) h 0 := by
    simpa using
      (directionalSecondSlope_eq_curve_secondSlope (f := f)
        (x := x) (v := v) (h := h) (t := 0))
  rw [hs1, hs0, hs2]
  simpa [curveAlong] using (lineFiniteSlope_transport_defect (curveAlong f x v) h 0)

end MultivariateDirectionalCore

section MultivariateAsymptoticBridge

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_iff_frechetBridgeResidual_isLittleO
    (f : E → F) (L : E →L[ℝ] F) (x : E) :
    HasFDerivAt f L x ↔
      (fun y : E => frechetBridgeResidual f L x y) =o[𝓝 x] fun y : E => y - x := by
  simpa [frechetBridgeResidual, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (hasFDerivAt_iff_isLittleO (f := f) (f' := L) (x := x))

theorem HasFDerivAt.frechetBridgeResidual_isLittleO
    {f : E → F} {L : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f L x) :
    (fun y : E => frechetBridgeResidual f L x y) =o[𝓝 x] fun y : E => y - x := by
  exact (hasFDerivAt_iff_frechetBridgeResidual_isLittleO f L x).mp hf

theorem HasFDerivAt.of_frechetBridgeResidual_isLittleO
    {f : E → F} {L : E →L[ℝ] F} {x : E}
    (h :
      (fun y : E => frechetBridgeResidual f L x y) =o[𝓝 x] fun y : E => y - x) :
    HasFDerivAt f L x := by
  exact (hasFDerivAt_iff_frechetBridgeResidual_isLittleO f L x).mpr h

theorem directionalBridgeResidual_eq_frechetBridgeResidual
    (f : E → F) (L : E →L[ℝ] F) (x v : E) (h : ℝ) :
    directionalBridgeResidual f L x v h =
      frechetBridgeResidual f L x (x + h • v) := by
  simp [directionalBridgeResidual, directionalIncrement, frechetBridgeResidual, map_smul,
    sub_eq_add_neg, add_assoc]

theorem HasFDerivAt.lineDeriv_eq
    {f : E → F} {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    lineDeriv ℝ f x v = L v := by
  simpa using (HasLineDerivAt.lineDeriv (HasFDerivAt.hasLineDerivAt hf v))

theorem HasFDerivAt.directionalBridgeResidual_isLittleO
    {f : E → F} {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    (fun h : ℝ => directionalBridgeResidual f L x v h) =o[𝓝 0] fun h : ℝ => h := by
  have hline : HasLineDerivAt ℝ f (L v) x v := HasFDerivAt.hasLineDerivAt hf v
  simpa [directionalBridgeResidual, directionalIncrement] using
    (hasLineDerivAt_iff_isLittleO_nhds_zero (f := f) (f' := L v) (x := x) (v := v)).mp hline

theorem HasFDerivAt.tendsto_directionalFiniteSlope
    {f : E → F} {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    Tendsto (fun h : ℝ => directionalFiniteSlope f x v h) (𝓝[≠] 0) (𝓝 (L v)) := by
  have hline : HasLineDerivAt ℝ f (L v) x v := HasFDerivAt.hasLineDerivAt hf v
  have hs :
      Tendsto (fun h : ℝ => h⁻¹ • (f (x + h • v) - f x)) (𝓝[≠] 0) (𝓝 (L v)) := by
    simpa using (HasLineDerivAt.tendsto_slope_zero hline)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  simp [directionalFiniteSlope, directionalIncrement, hne]

theorem HasFDerivAt.tendsto_directionalFiniteSlope_right
    {f : E → F} {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    Tendsto (fun h : ℝ => directionalFiniteSlope f x v h) (𝓝[>] 0) (𝓝 (L v)) := by
  have hline : HasLineDerivAt ℝ f (L v) x v := HasFDerivAt.hasLineDerivAt hf v
  have hs :
      Tendsto (fun h : ℝ => h⁻¹ • (f (x + h • v) - f x)) (𝓝[>] 0) (𝓝 (L v)) := by
    simpa using (HasLineDerivAt.tendsto_slope_zero_right hline)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  have hne : h ≠ 0 := by linarith
  simp [directionalFiniteSlope, directionalIncrement, hne]

theorem HasFDerivAt.tendsto_directionalFiniteSlope_left
    {f : E → F} {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    Tendsto (fun h : ℝ => directionalFiniteSlope f x v h) (𝓝[<] 0) (𝓝 (L v)) := by
  have hline : HasLineDerivAt ℝ f (L v) x v := HasFDerivAt.hasLineDerivAt hf v
  have hs :
      Tendsto (fun h : ℝ => h⁻¹ • (f (x + h • v) - f x)) (𝓝[<] 0) (𝓝 (L v)) := by
    simpa using (HasLineDerivAt.tendsto_slope_zero_left hline)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hneg : h < 0 := hh
  have hne : h ≠ 0 := by linarith
  simp [directionalFiniteSlope, directionalIncrement, hne]

theorem normalizedDirectionalBridgeResidual_eq
    (f : E → F) (L : E →L[ℝ] F) (x v : E) (h : ℝ) :
    normalizedDirectionalBridgeResidual f L x v h =
      if h = 0 then 0 else directionalFiniteSlope f x v h - L v := by
  by_cases hh : h = 0
  · simp [normalizedDirectionalBridgeResidual, hh]
  · simp [normalizedDirectionalBridgeResidual, directionalBridgeResidual, directionalFiniteSlope,
      directionalIncrement, hh, smul_smul, sub_eq_add_neg, add_assoc]

theorem HasFDerivAt.tendsto_normalizedDirectionalBridgeResidual
    {f : E → F} {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    Tendsto (fun h : ℝ => normalizedDirectionalBridgeResidual f L x v h)
      (𝓝[≠] 0) (𝓝 0) := by
  have hs :
      Tendsto (fun h : ℝ => directionalFiniteSlope f x v h - L v) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (HasFDerivAt.tendsto_directionalFiniteSlope hf (v := v)).sub
      (show Tendsto (fun _ : ℝ => L v) (𝓝[≠] 0) (𝓝 (L v)) from tendsto_const_nhds)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  simp [normalizedDirectionalBridgeResidual_eq, hne]

theorem DifferentiableAt.tendsto_directionalFiniteSlope_fderiv
    {f : E → F} {x v : E} (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => directionalFiniteSlope f x v h)
      (𝓝[≠] 0) (𝓝 ((fderiv ℝ f x) v)) := by
  simpa [HasFDerivAt.fderiv hf.hasFDerivAt] using
    (HasFDerivAt.tendsto_directionalFiniteSlope hf.hasFDerivAt (v := v))

end MultivariateAsymptoticBridge

section MultivariateDirectionalSecondOrder

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quadratic bridge model along a vector-valued line trace. -/
def lineQuadraticBridgeModel (g : ℝ → F) (t h : ℝ) (s : F) : F :=
  g t + h • deriv g t + ((h^2) / 2) • s

/-- One-step quadratic remainder with an explicit candidate second coefficient. -/
def lineQuadraticBridgeRemainder' (g : ℝ → F) (t : ℝ) (s : F) (h : ℝ) : F :=
  g (t + h) - lineQuadraticBridgeModel g t h s

/-- One-step quadratic remainder, using the second iterated derivative at `t`. -/
def lineQuadraticBridgeRemainder (g : ℝ → F) (t h : ℝ) : F :=
  lineQuadraticBridgeRemainder' g t (iteratedDeriv 2 g t) h

/-- Two-step quadratic remainder, using the second iterated derivative at `t`. -/
def lineQuadraticBridgeRemainderTwoStep (g : ℝ → F) (t h : ℝ) : F :=
  lineQuadraticBridgeRemainder' g t (iteratedDeriv 2 g t) (2 * h)

theorem directionalSecondBridgeResidual_eq_curve_secondBridgeResidual
    (f : E → F) (s : F) (x v : E) (h : ℝ) :
    directionalSecondBridgeResidual f s x v h =
      lineSecondBridgeResidual (curveAlong f x v) s 0 h := by
  simp [directionalSecondBridgeResidual, lineSecondBridgeResidual, directionalSecondIncrement,
    lineSecondIncrement, curveAlong]

theorem normalizedDirectionalSecondBridgeResidual_eq
    (f : E → F) (s : F) (x v : E) (h : ℝ) :
    normalizedDirectionalSecondBridgeResidual f s x v h =
      if h = 0 then 0 else directionalSecondSlope f x v h - s := by
  by_cases hh : h = 0
  · simp [normalizedDirectionalSecondBridgeResidual, hh]
  · have hsq : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    simp [normalizedDirectionalSecondBridgeResidual, directionalSecondBridgeResidual,
      directionalSecondSlope, hh, hsq, smul_sub, smul_smul]

omit [NormedSpace ℝ F] in
theorem lineSecondIncrement_sub (a b : ℝ → F) (h t : ℝ) :
    lineSecondIncrement (fun u => a u - b u) h t =
      lineSecondIncrement a h t - lineSecondIncrement b h t := by
  simp [lineSecondIncrement, sub_eq_add_neg, two_nsmul, add_assoc, add_left_comm, add_comm]

theorem lineQuadraticBridgeModel_secondIncrement_exact (g : ℝ → F) (t h : ℝ) (s : F) :
    lineSecondIncrement (fun u => lineQuadraticBridgeModel g t u s) h 0 = h^2 • s := by
  simp [lineSecondIncrement, lineQuadraticBridgeModel, sub_eq_add_neg, two_nsmul,
    add_assoc, add_left_comm, add_comm]
  let Z := ((2 * h)^2 / 2) • s + (-((h^2 / 2) • s) + -((h^2 / 2) • s))
  have hderiv : -(h • deriv g t) + (-(h • deriv g t) + (2 * h) • deriv g t) = 0 := by
    calc
      -(h • deriv g t) + (-(h • deriv g t) + (2 * h) • deriv g t)
        = (-h + (-h + 2 * h)) • deriv g t := by simp [add_smul]
      _ = 0 := by
        have hcoef : -h + (-h + 2 * h) = 0 := by ring
        rw [hcoef]
        simp
  have hderiv' :
      -(h • deriv g t) + (-(h • deriv g t) + ((2 * h) • deriv g t + Z)) = Z := by
    have htmp :
        (-(h • deriv g t) + (-(h • deriv g t) + (2 * h) • deriv g t)) + Z = 0 + Z :=
      congrArg (fun y => y + Z) hderiv
    simpa [Z, add_assoc] using htmp
  have hs : Z = h^2 • s := by
    dsimp [Z]
    calc
      ((2 * h)^2 / 2) • s + (-((h^2 / 2) • s) + -((h^2 / 2) • s))
        = (((2 * h)^2 / 2) + (-(h^2 / 2) + -(h^2 / 2))) • s := by simp [add_smul]
      _ = h^2 • s := by
        have hcoef : ((2 * h)^2 / 2) + (-(h^2 / 2) + -(h^2 / 2)) = h^2 := by ring
        rw [hcoef]
  rw [hderiv', hs]

theorem lineQuadraticBridgeModel_eq_taylorWithinEval_two_univ (g : ℝ → F) (t h : ℝ) :
    lineQuadraticBridgeModel g t h (iteratedDeriv 2 g t) =
      taylorWithinEval g 2 Set.univ t (t + h) := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, taylorWithinEval_succ, taylorWithinEval_succ]
  simp [lineQuadraticBridgeModel, iteratedDerivWithin_univ, iteratedDeriv_one]
  congr 1
  ring

theorem residual_as_secondIncrement_remainder (g : ℝ → F) (s : F) (t h : ℝ) :
    lineSecondBridgeResidual g s t h =
      lineSecondIncrement (lineQuadraticBridgeRemainder' g t s) h 0 := by
  have hsub := lineSecondIncrement_sub
    (a := fun u => g (t + u)) (b := fun u => lineQuadraticBridgeModel g t u s) h 0
  have hmodel :
      lineQuadraticBridgeModel g t (2 * h) s - 2 • lineQuadraticBridgeModel g t h s +
        lineQuadraticBridgeModel g t 0 s = h^2 • s := by
    simpa [lineSecondIncrement] using (lineQuadraticBridgeModel_secondIncrement_exact g t h s)
  simp [lineQuadraticBridgeRemainder', lineSecondBridgeResidual, lineSecondIncrement] at hsub ⊢
  rw [hmodel] at hsub
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub.symm

theorem lineSecondBridgeResidual_eq_quadraticRemainder_combo (g : ℝ → F) (t h : ℝ) :
    lineSecondBridgeResidual g (iteratedDeriv 2 g t) t h =
      lineQuadraticBridgeRemainderTwoStep g t h - (2 : ℝ) • lineQuadraticBridgeRemainder g t h := by
  rw [residual_as_secondIncrement_remainder]
  simp [lineSecondIncrement, lineQuadraticBridgeRemainder, lineQuadraticBridgeRemainderTwoStep,
    lineQuadraticBridgeRemainder', lineQuadraticBridgeModel]
  simp [two_smul]

theorem tendsto_lineQuadraticBridgeRemainder_div {g : ℝ → F} {t : ℝ} (hg : ContDiff ℝ 2 g) :
    Tendsto (fun h : ℝ => (h^2)⁻¹ • lineQuadraticBridgeRemainder g t h) (𝓝 0) (𝓝 0) := by
  have ht :
      Tendsto
        (fun y : ℝ => ((y - t)^2)⁻¹ • (g y - taylorWithinEval g 2 Set.univ t y))
        (𝓝 t) (𝓝 0) := by
    simpa using
      (taylor_tendsto (s := Set.univ) (x₀ := t) (n := 2) convex_univ (by simp) hg.contDiffOn)
  have hk : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
    simpa using
      ((show Tendsto (fun _ : ℝ => t) (𝓝 0) (𝓝 t) from tendsto_const_nhds).add tendsto_id)
  refine ht.comp hk |>.congr' ?_
  exact Filter.Eventually.of_forall <| fun h => by
    rw [Function.comp]
    simp only [lineQuadraticBridgeRemainder, lineQuadraticBridgeRemainder']
    rw [lineQuadraticBridgeModel_eq_taylorWithinEval_two_univ (g := g) (t := t) (h := h)]
    simp

theorem tendsto_lineQuadraticBridgeRemainderTwoStep_div
    {g : ℝ → F} {t : ℝ} (hg : ContDiff ℝ 2 g) :
    Tendsto (fun h : ℝ => (h^2)⁻¹ • lineQuadraticBridgeRemainderTwoStep g t h) (𝓝 0) (𝓝 0) := by
  have hk : Tendsto (fun h : ℝ => (2 : ℝ) * h) (𝓝 0) (𝓝 0) := by
    simpa using
      ((show Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 0) (𝓝 (2 : ℝ)) from tendsto_const_nhds).mul
        tendsto_id)
  have hquad :
      Tendsto (fun h : ℝ => ((2 * h)^2)⁻¹ • lineQuadraticBridgeRemainderTwoStep g t h)
        (𝓝 0) (𝓝 0) := by
    simpa [lineQuadraticBridgeRemainderTwoStep, lineQuadraticBridgeRemainder] using
      (tendsto_lineQuadraticBridgeRemainder_div (g := g) (t := t) hg).comp hk
  have h4 :
      Tendsto (fun h : ℝ => (4 : ℝ) • (((2 * h)^2)⁻¹ • lineQuadraticBridgeRemainderTwoStep g t h))
        (𝓝 0) (𝓝 0) := by
    simpa using
      ((show Tendsto (fun _ : ℝ => (4 : ℝ)) (𝓝 0) (𝓝 (4 : ℝ)) from tendsto_const_nhds).smul hquad)
  refine h4.congr' ?_
  exact Filter.Eventually.of_forall <| fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · have hcoeff : (4 : ℝ) * ((2 * h)^2)⁻¹ = (h^2)⁻¹ := by
        field_simp [hh]
        ring
      calc
        (4 : ℝ) • (((2 * h)^2)⁻¹ • lineQuadraticBridgeRemainderTwoStep g t h)
          = ((4 : ℝ) * ((2 * h)^2)⁻¹) • lineQuadraticBridgeRemainderTwoStep g t h := by
              simp [smul_smul]
        _ = (h^2)⁻¹ • lineQuadraticBridgeRemainderTwoStep g t h := by rw [hcoeff]

theorem lineSecondBridgeResidual_div_eq (g : ℝ → F) (s : F) (t h : ℝ) (hh : h ≠ 0) :
    (h^2)⁻¹ • lineSecondBridgeResidual g s t h = lineSecondSlope g h t - s := by
  have hsq : h^2 ≠ 0 := pow_ne_zero 2 hh
  simp [lineSecondBridgeResidual, lineSecondSlope, hh, hsq, smul_sub, smul_smul]

/-- The vector-valued second bridge residual is `o(h^2)` under `C^2` regularity. -/
theorem ContDiff.lineSecondBridgeResidual_isLittleO_deriv_deriv
    {g : ℝ → F} {t : ℝ} (hg : ContDiff ℝ 2 g) :
    (fun h : ℝ => lineSecondBridgeResidual g (deriv (deriv g) t) t h) =o[𝓝 0] fun h : ℝ => h^2 := by
  have h1 := tendsto_lineQuadraticBridgeRemainder_div (g := g) (t := t) hg
  have h2 := tendsto_lineQuadraticBridgeRemainderTwoStep_div (g := g) (t := t) hg
  have hcombo :
      Tendsto
        (fun h : ℝ =>
          (h^2)⁻¹ • lineQuadraticBridgeRemainderTwoStep g t h -
            (2 : ℝ) • ((h^2)⁻¹ • lineQuadraticBridgeRemainder g t h))
        (𝓝 0) (𝓝 0) := by
    simpa using h2.sub
      (((show Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 0) (𝓝 (2 : ℝ)) from tendsto_const_nhds).smul h1))
  have hres :
      Tendsto
        (fun h : ℝ => (h^2)⁻¹ • lineSecondBridgeResidual g (iteratedDeriv 2 g t) t h)
        (𝓝 0) (𝓝 0) := by
    refine hcombo.congr' ?_
    exact Filter.Eventually.of_forall <| fun h => by
      change (h^2)⁻¹ • lineQuadraticBridgeRemainderTwoStep g t h -
          (2 : ℝ) • ((h^2)⁻¹ • lineQuadraticBridgeRemainder g t h) =
        (h^2)⁻¹ • lineSecondBridgeResidual g (iteratedDeriv 2 g t) t h
      rw [lineSecondBridgeResidual_eq_quadraticRemainder_combo (g := g) (t := t) (h := h), smul_sub]
      congr 1
      calc
        (2 : ℝ) • ((h^2)⁻¹ • lineQuadraticBridgeRemainder g t h)
          = (2 * (h^2)⁻¹) • lineQuadraticBridgeRemainder g t h := by
              simp [smul_smul]
        _ = ((h^2)⁻¹ * 2) • lineQuadraticBridgeRemainder g t h := by rw [mul_comm]
        _ = (h^2)⁻¹ • ((2 : ℝ) • lineQuadraticBridgeRemainder g t h) := by
              simp [smul_smul]
  have hnorm :
      Tendsto
        (fun h : ℝ => ‖(h^2)⁻¹ • lineSecondBridgeResidual g (iteratedDeriv 2 g t) t h‖)
        (𝓝 0) (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mp hres
  have hnormLittle :
      (fun h : ℝ => ‖lineSecondBridgeResidual g (deriv (deriv g) t) t h‖) =o[𝓝 0]
        fun h : ℝ => ‖h^2‖ := by
    refine (Asymptotics.isLittleO_iff_tendsto
      (l := 𝓝 0)
      (f := fun h : ℝ => ‖lineSecondBridgeResidual g (deriv (deriv g) t) t h‖)
      (g := fun h : ℝ => ‖h^2‖) ?_).2 ?_
    · intro h hh
      have h0 : h = 0 := by
        apply sq_eq_zero_iff.mp
        exact norm_eq_zero.mp hh
      simp [lineSecondBridgeResidual, lineSecondIncrement, h0, sub_eq_add_neg, two_nsmul]
    · simpa [iteratedDeriv_two_eq_deriv_deriv_vec, div_eq_mul_inv, norm_smul, mul_comm,
        mul_left_comm, mul_assoc] using hnorm
  have hnormLittle' :
      (fun h : ℝ => ‖lineSecondBridgeResidual g (deriv (deriv g) t) t h‖) =o[𝓝 0]
        fun h : ℝ => h^2 := by
    simpa using hnormLittle
  exact isLittleO_norm_left.mp hnormLittle'

/-- The vector-valued second finite slope converges to the second derivative along the line. -/
theorem tendsto_lineSecondSlope (g : ℝ → F) (t : ℝ) (hg : ContDiff ℝ 2 g) :
    Tendsto (fun h : ℝ => lineSecondSlope g h t) (𝓝[≠] 0) (𝓝 (deriv (deriv g) t)) := by
  have hlo :
      (fun h : ℝ => lineSecondBridgeResidual g (deriv (deriv g) t) t h) =o[𝓝 0] fun h : ℝ => h^2 :=
    ContDiff.lineSecondBridgeResidual_isLittleO_deriv_deriv (g := g) (t := t) hg
  have hquot :
      Tendsto
        (fun h : ℝ => (h^2)⁻¹ • lineSecondBridgeResidual g (deriv (deriv g) t) t h)
        (𝓝 0) (𝓝 0) := by
    exact hlo.tendsto_inv_smul_nhds_zero
  have hsub :
      Tendsto (fun h : ℝ => lineSecondSlope g h t - deriv (deriv g) t) (𝓝[≠] 0) (𝓝 0) := by
    refine (hquot.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
    simp [lineSecondBridgeResidual_div_eq, hne]
  have hconst :
      Tendsto (fun _ : ℝ => deriv (deriv g) t) (𝓝[≠] 0) (𝓝 (deriv (deriv g) t)) :=
    tendsto_const_nhds
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hconst.add hsub

/-- Affine line traces of `C^2` maps are again `C^2`. -/
theorem ContDiff.curveAlong_two
    {f : E → F} (hf : ContDiff ℝ 2 f) (x v : E) :
    ContDiff ℝ 2 (curveAlong f x v) := by
  have hline : ContDiff ℝ 2 (fun t : ℝ => x + t • v) := by
    exact contDiff_const.add (contDiff_id.smul_const v)
  simpa [curveAlong, Function.comp] using hf.comp hline

/-- Along any direction, the multivariate second bridge residual is `o(h^2)`. -/
theorem ContDiff.directionalSecondBridgeResidual_isLittleO_curve
    {f : E → F} {x v : E} (hf : ContDiff ℝ 2 f) :
    (fun h : ℝ =>
      directionalSecondBridgeResidual f
        (deriv (deriv (curveAlong f x v)) 0) x v h) =o[𝓝 0] fun h : ℝ => h^2 := by
  have hcurve : ContDiff ℝ 2 (curveAlong f x v) := ContDiff.curveAlong_two hf x v
  simpa [directionalSecondBridgeResidual_eq_curve_secondBridgeResidual] using
    (ContDiff.lineSecondBridgeResidual_isLittleO_deriv_deriv
      (g := curveAlong f x v) (t := 0) hcurve)

/-- Directional second slopes converge to the ordinary second derivative of the line trace. -/
theorem ContDiff.tendsto_directionalSecondSlope_curve
    {f : E → F} {x v : E} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun h : ℝ => directionalSecondSlope f x v h)
      (𝓝[≠] 0) (𝓝 (deriv (deriv (curveAlong f x v)) 0)) := by
  have hcurve : ContDiff ℝ 2 (curveAlong f x v) := ContDiff.curveAlong_two hf x v
  have hs :
      Tendsto (fun h : ℝ => lineSecondSlope (curveAlong f x v) h 0)
        (𝓝[≠] 0) (𝓝 (deriv (deriv (curveAlong f x v)) 0)) := by
    exact tendsto_lineSecondSlope (g := curveAlong f x v) (t := 0) hcurve
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simpa using
    (directionalSecondSlope_eq_curve_secondSlope (f := f) (x := x) (v := v) (h := h) (t := 0)).symm

/-- Hessian-facing diagonal form of the directional second-slope limit. -/
theorem ContDiff.tendsto_directionalSecondSlope_fderiv_fderiv_diag
    {f : E → F} {x v : E} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun h : ℝ => directionalSecondSlope f x v h)
      (𝓝[≠] 0) (𝓝 ((((fderiv ℝ (fderiv ℝ f) x) v) v))) := by
  have hdiag :
      deriv (deriv (curveAlong f x v)) 0 = (((fderiv ℝ (fderiv ℝ f) x) v) v) := by
    have hf2x : ContDiffAt ℝ (1 + 1) f x := by
      simpa using hf.contDiffAt
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) x := by
      exact hf2x.fderiv_right_succ.differentiableAt (by norm_num)
    have hline_t : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := by
      intro t
      simpa [one_smul] using ((hasDerivAt_id t).smul_const v)
    have hcurve_deriv :
        ∀ t : ℝ, deriv (curveAlong f x v) t = (fderiv ℝ f (x + t • v)) v := by
      intro t
      have hfdiff_t : DifferentiableAt ℝ f (x + t • v) :=
        (hf.differentiable (by norm_num)) (x + t • v)
      have hcomp : HasDerivAt (curveAlong f x v) ((fderiv ℝ f (x + t • v)) v) t := by
        simpa [curveAlong, Function.comp] using
          (hfdiff_t.hasFDerivAt.comp_hasDerivAt t (hline_t t))
      exact hcomp.deriv
    have hfderiv_has :
        HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
      simpa using hfderiv_diff.hasFDerivAt
    have hc :
        HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) ((fderiv ℝ (fderiv ℝ f) x) v) 0 := by
      simpa [Function.comp] using
        (hfderiv_has.comp_hasDerivAt 0 (hline_t 0))
    have happ :
        HasDerivAt (fun t : ℝ => (fderiv ℝ f (x + t • v)) v)
          ((((fderiv ℝ (fderiv ℝ f) x) v) v)) 0 := by
      simpa using ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt 0 hc)
    have hEq : deriv (curveAlong f x v) = fun t : ℝ => (fderiv ℝ f (x + t • v)) v := by
      ext t
      exact hcurve_deriv t
    have hsecond :
        HasDerivAt (deriv (curveAlong f x v)) ((((fderiv ℝ (fderiv ℝ f) x) v) v)) 0 := by
      simpa [hEq] using happ
    exact hsecond.deriv
  simpa [hdiag] using
    (ContDiff.tendsto_directionalSecondSlope_curve (f := f) (x := x) (v := v) hf)

end MultivariateDirectionalSecondOrder

section ClassicalBridge

/-- SBC differentiability is just ordinary differentiability over `ℝ`, repackaged. -/
abbrev SBCDifferentiableAt (f : ℝ → ℝ) (x : ℝ) : Prop := DifferentiableAt ℝ f x

/-- SBC derivative is mathlib's `deriv`. -/
abbrev SBCDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x

 theorem sbcDeriv_const (c x : ℝ) : SBCDeriv (fun _ : ℝ => c) x = 0 := by
  simp [SBCDeriv]

 theorem sbcDeriv_id (x : ℝ) : SBCDeriv (fun y : ℝ => y) x = 1 := by
  simp [SBCDeriv]

 theorem sbcHasDerivAt_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (f + g) (f' + g') x := by
  simpa using hf.add hg

 theorem sbcDeriv_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : SBCDifferentiableAt f x) (hg : SBCDifferentiableAt g x) :
    SBCDeriv (f + g) x = SBCDeriv f x + SBCDeriv g x := by
  simpa [SBCDeriv, SBCDifferentiableAt] using deriv_add hf hg

 theorem sbcHasDerivAt_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (f * g) (f' * g x + f x * g') x := by
  simpa using hf.mul hg

 theorem sbcDeriv_mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : SBCDifferentiableAt f x) (hg : SBCDifferentiableAt g x) :
    SBCDeriv (f * g) x = SBCDeriv f x * g x + f x * SBCDeriv g x := by
  simpa [SBCDeriv, SBCDifferentiableAt] using deriv_mul hf hg

 theorem sbcHasDerivAt_comp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (g ∘ f) (g' * f') x := by
  simpa using hg.comp x hf

 theorem sbcDeriv_comp {f g : ℝ → ℝ} {x : ℝ}
    (hg : SBCDifferentiableAt g (f x)) (hf : SBCDifferentiableAt f x) :
    SBCDeriv (g ∘ f) x = SBCDeriv g (f x) * SBCDeriv f x := by
  simpa [SBCDeriv, SBCDifferentiableAt] using deriv_comp x hg hf

 theorem sbcHasDerivAt_inv {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun y => (f y)⁻¹) (-f' / f x ^ 2) x := by
  simpa using hf.fun_inv hx

 theorem sbcDeriv_inv {f : ℝ → ℝ} {x : ℝ}
    (hf : SBCDifferentiableAt f x) (hx : f x ≠ 0) :
    SBCDeriv (fun y => (f y)⁻¹) x = -SBCDeriv f x / f x ^ 2 := by
  simpa [SBCDeriv, SBCDifferentiableAt] using deriv_fun_inv'' hf hx

 theorem sbcHasDerivAt_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun y => f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := by
  simpa using hf.fun_div hg hx

 theorem sbcDeriv_div {f g : ℝ → ℝ} {x : ℝ}
    (hf : SBCDifferentiableAt f x) (hg : SBCDifferentiableAt g x) (hx : g x ≠ 0) :
    SBCDeriv (fun y => f y / g y) x = ((SBCDeriv f x) * g x - f x * SBCDeriv g x) / g x ^ 2 := by
  simpa [SBCDeriv, SBCDifferentiableAt] using deriv_fun_div hf hg hx

 theorem sbcHasDerivAt_pow {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun y => f y ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x := by
  simpa using hf.fun_pow n

 theorem sbcDeriv_pow {f : ℝ → ℝ} {x : ℝ}
    (hf : SBCDifferentiableAt f x) (n : ℕ) :
    SBCDeriv (fun y => f y ^ n) x = (n : ℝ) * f x ^ (n - 1) * SBCDeriv f x := by
  simpa [SBCDeriv, SBCDifferentiableAt] using deriv_fun_pow hf n

end ClassicalBridge

section IntegralBridge

/-- The SBC primitive anchored at `a`. -/
def bridgePrimitive (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun u => ∫ x in a..u, f x

 theorem sbcDeriv_bridgePrimitive (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    SBCDeriv (bridgePrimitive f a) b = f b := by
  simpa [bridgePrimitive, SBCDeriv] using Continuous.deriv_integral f hf a b

 theorem sbcIntegral_deriv_eq_sub {f : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) MeasureTheory.volume a b) :
    ∫ y in a..b, deriv f y = f b - f a := by
  simpa using intervalIntegral.integral_deriv_eq_sub (f := f) (a := a) (b := b) hderiv hint

 theorem sbcIntegral_deriv_named_eq_sub {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : deriv f = f')
    (hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ f x)
    (hcont : ContinuousOn f' (Set.uIcc a b)) :
    ∫ y in a..b, f' y = f b - f a := by
  simpa using intervalIntegral.integral_deriv_eq_sub' (f := f) (f' := f') (a := a) (b := b)
    hderiv hdiff hcont

 theorem sbcIntegrationByParts
    {u v u' v' : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' MeasureTheory.volume a b)
    (hv' : IntervalIntegrable v' MeasureTheory.volume a b) :
    ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
  simpa using intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) (u := u) (v := v) (u' := u') (v' := v') hu hv hu' hv'

 theorem sbcProductFTC
    {u v u' v' : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' MeasureTheory.volume a b)
    (hv' : IntervalIntegrable v' MeasureTheory.volume a b) :
    ∫ x in a..b, u' x * v x + u x * v' x = u b * v b - u a * v a := by
  simpa using intervalIntegral.integral_deriv_mul_eq_sub
    (a := a) (b := b) (u := u) (v := v) (u' := u') (v' := v') hu hv hu' hv'

end IntegralBridge

end SBC
