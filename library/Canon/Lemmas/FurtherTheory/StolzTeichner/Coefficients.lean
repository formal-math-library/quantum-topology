import Canon.FurtherTheory.StolzTeichner.HarmonicSpinor
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneDomain
import Mathlib.Analysis.Complex.Conformal

/-!
# Coefficients of spinors

The coefficients of spinors in a chart can be pulled back and restricted, and those of harmonic
spinors are antiholomorphic.

## Main results

* `FurtherTheory.CSManifold.HasCoefficient.pullback`: the coefficient of a pullback.
* `FurtherTheory.dirac_eq_zero_iff`: the Dirac equation for a coefficient.
-/

open TopologicalSpace Complex
open scoped ComplexConjugate

universe u

namespace FurtherTheory

open CSManifold

namespace CSManifold.HasCoefficient

variable {M N : CSManifold.{u}} {U V : Opens N.space} {a : N.functions U} {θ : N.functions V}

theorem pullback (g : Hom M N) {x : M.space} {c : ℂ} (h : HasCoefficient a θ (g x) c) :
    HasCoefficient (g.pullback U a) (g.pullback V θ) x c := by
  obtain ⟨W, hU, hV, f, hx, hf, e⟩ := h
  refine ⟨Opens.comap g.toContinuousMap W, OrderHomClass.mono (Opens.comap g.toContinuousMap) hU,
    OrderHomClass.mono (Opens.comap g.toContinuousMap) hV, g.pullback W f, hx, hf.pullback g, ?_⟩
  rw [← g.pullback_restrict hU, ← g.pullback_restrict hV, ← map_mul, e]

theorem restrict {x : N.space} {c : ℂ} (h : HasCoefficient a θ x c) {U' : Opens N.space}
    (hU : U' ≤ U) (hx : x ∈ U') : HasCoefficient (N.restrict hU a) θ x c := by
  obtain ⟨W, hW, hV, f, hxW, hf, e⟩ := h
  refine ⟨W ⊓ U', inf_le_right, inf_le_left.trans hV, N.restrict inf_le_left f, ⟨hxW, hx⟩,
    hf.restrict _ ⟨hxW, hx⟩, ?_⟩
  rw [N.restrict_restrict, ← N.restrict_restrict inf_le_left hW, e, map_mul, N.restrict_restrict]

theorem restrict_right {x : N.space} {c : ℂ} (h : HasCoefficient a θ x c) {V' : Opens N.space}
    (hV : V' ≤ V) (hx : x ∈ V') : HasCoefficient a (N.restrict hV θ) x c := by
  obtain ⟨W, hU, hW, f, hxW, hf, e⟩ := h
  refine ⟨W ⊓ V', inf_le_left.trans hU, inf_le_right, N.restrict inf_le_left f, ⟨hxW, hx⟩,
    hf.restrict _ ⟨hxW, hx⟩, ?_⟩
  rw [N.restrict_restrict, ← N.restrict_restrict inf_le_left hU, e, map_mul, N.restrict_restrict]

theorem of_restrict_right {x : N.space} {c : ℂ} {V' : Opens N.space} {hV : V' ≤ V}
    (h : HasCoefficient a (N.restrict hV θ) x c) : HasCoefficient a θ x c := by
  obtain ⟨W, hU, hW, f, hxW, hf, e⟩ := h
  exact ⟨W, hU, hW.trans hV, f, hxW, hf, e.trans (congrArg _ (N.restrict_restrict _ _ _))⟩

theorem onOpen (g : Hom M N) (hU : ∀ x, g x ∈ U) {θ : N.functions ⊤} {x : M.space} {c : ℂ}
    (h : HasCoefficient a θ (g x) c) : HasCoefficient (g.onOpen U hU a) (g.onGlobal θ) x c :=
  ((h.pullback g).restrict (top_le_comap hU) trivial).restrict_right
    (map_top (Opens.comap g.toContinuousMap)).ge trivial

end CSManifold.HasCoefficient

theorem cliffordMul_apply (v : ℂ) (n : ℂ × ℂ) : cliffordMul v n = (-v * n.2, conj v * n.1) :=
  rfl

theorem dirac_eq_zero_iff_apply {L : ℂ →L[ℝ] ℂ} :
    cliffordMul 1 (L 1, 0) + cliffordMul I (L I, 0) = 0 ↔ L 1 - I * L I = 0 := by
  simp [cliffordMul_apply, sub_eq_add_neg]

/-- The Dirac equation says that the coefficient is antiholomorphic. -/
theorem dirac_eq_zero_iff {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ} (h : HasFDerivAt F L w) :
    cliffordMul 1 (L 1, 0) + cliffordMul I (L I, 0) = 0 ↔
      DifferentiableAt ℂ (fun w => conj (F w)) w := by
  have h' : HasFDerivAt (fun w => conj (F w)) ((conjCLE : ℂ →L[ℝ] ℂ).comp L) w :=
    conjCLE.hasFDerivAt.comp w h
  have e : L 1 - I * L I = -I * (L I - -I * L 1) := by
    linear_combination L 1 * I_mul_I
  rw [differentiableAt_complex_iff_differentiableAt_real, h'.fderiv,
    and_iff_right h'.differentiableAt, dirac_eq_zero_iff_apply, e, mul_eq_zero,
    or_iff_right (neg_ne_zero.2 I_ne_zero), sub_eq_zero]
  change _ ↔ conj (L I) = I • conj (L 1)
  rw [← (starRingEnd ℂ).injective.eq_iff, map_mul, map_neg, conj_I, neg_neg, smul_eq_mul]

end FurtherTheory
