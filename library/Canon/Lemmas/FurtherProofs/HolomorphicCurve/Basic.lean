/-
Holomorphic curves in open subsets of vector spaces with an almost complex structure.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Holomorphic curves

For a field `J` of endomorphisms of a real vector space `E` the holomorphic curves are the maps `f`
of open subsets of the complex plane to `E` with `∂f/∂x + J ∂f/∂y = 0`.

## Main definitions

* `HolomorphicCurve.IsHolomorphicOn J f U`: `f` is holomorphic on `U`.

## Main results

* `HolomorphicCurve.IsHolomorphicOn.fderiv_mul_I`: the derivative is complex linear.
* `HolomorphicCurve.IsHolomorphicOn.map`: linear maps that respect the structures keep holomorphic
  curves.
-/

open Set
open scoped ContDiff Topology

namespace HolomorphicCurve

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : E → E →L[ℝ] E} {J' : F → F →L[ℝ] F} {f g : ℂ → E} {U V : Set ℂ}

/-- The map `f` is holomorphic on `U` for the almost complex structure `J`. -/
def IsHolomorphicOn (J : E → E →L[ℝ] E) (f : ℂ → E) (U : Set ℂ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, fderiv ℝ f z 1 + J (f z) (fderiv ℝ f z Complex.I) = 0

namespace IsHolomorphicOn

theorem mono (h : IsHolomorphicOn J f U) (hV : V ⊆ U) : IsHolomorphicOn J f V :=
  ⟨h.1.mono hV, fun z hz => h.2 z (hV hz)⟩

/-- Near a point a holomorphic map may be replaced by one with the same values. -/
theorem congr (h : IsHolomorphicOn J f U) (hU : IsOpen U) (hg : EqOn g f U) :
    IsHolomorphicOn J g U :=
  ⟨h.1.congr hg, fun z hz => by
    rw [(hg.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq, hg hz, h.2 z hz]⟩

/-- The derivative of a holomorphic map is complex linear. -/
theorem fderiv_mul_I (h : IsHolomorphicOn J f U) {z : ℂ} (hz : z ∈ U)
    (hJ : ∀ v, J (f z) (J (f z) v) = -v) (ζ : ℂ) :
    fderiv ℝ f z (Complex.I * ζ) = J (f z) (fderiv ℝ f z ζ) := by
  have h1 : fderiv ℝ f z 1 = -J (f z) (fderiv ℝ f z Complex.I) := eq_neg_of_add_eq_zero_left (h.2 z hz)
  have h2 : J (f z) (fderiv ℝ f z 1) = fderiv ℝ f z Complex.I := by
    rw [h1, map_neg, hJ, neg_neg]
  have e1 : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by
    simp [Complex.re_add_im]
  have e2 : Complex.I * ζ = ζ.re • Complex.I - ζ.im • (1 : ℂ) := by
    apply Complex.ext <;> simp
  rw [e2, map_sub, map_smul, map_smul]
  conv_rhs => rw [e1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h2]
  rw [h1, smul_neg, sub_neg_eq_add]

/-- A linear map that respects the structures keeps holomorphic maps. -/
theorem map (h : IsHolomorphicOn J f U) (hU : IsOpen U) (L : E →L[ℝ] F)
    (hL : ∀ z ∈ U, ∀ v, J' (L (f z)) (L v) = L (J (f z) v)) :
    IsHolomorphicOn J' (fun z => L (f z)) U :=
  ⟨h.1.continuousLinearMap_comp L, fun z hz => by
    have hd := (h.1.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have : fderiv ℝ (fun z => L (f z)) z = L.comp (fderiv ℝ f z) :=
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    rw [this, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL z hz, ← map_add,
      h.2 z hz, map_zero]⟩

end IsHolomorphicOn

end HolomorphicCurve
