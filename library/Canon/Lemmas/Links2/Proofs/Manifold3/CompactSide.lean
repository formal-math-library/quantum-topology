import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Published2.RegularDomain.DefiningFunction

/-!
# Compact sides

A compact side of the proofs is the superlevel set `0 ≤ h` of a function `h`. It is compact, and it
is the official regular sublevel set of `-h` at the level `0`.

## Main results

* `Published2.Links.Manifold3.isCompactSide_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Manifold3

open Published2.RegularDomain

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The derivative of `-h` is onto exactly when the derivative of `h` is not zero. -/
theorem surjective_mfderiv_neg_iff {h : N → ℝ} {x : N} :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-h) x) ↔ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := by
  have hs (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : Function.Surjective D ↔ D ≠ 0 := by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.surjective_iff_ne_zero, Ne, Ne,
      ← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj]
  rw [mfderiv_neg]
  exact (hs _).trans neg_ne_zero

/-- **Compact sides are compact regular domains.** The function `h` has a compact side in the sense
of the proofs exactly when the points with `0 ≤ h` form a compact set that is the official regular
sublevel set of `-h` at the level `0`. -/
theorem isCompactSide_iff {h : N → ℝ} : Canon.Chartwise.IsCompactSide h ↔
    IsRegularSublevelSet (𝓡 3) (-h) 0 {x | 0 ≤ h x} ∧ IsCompact {x | 0 ≤ h x} := by
  refine ⟨fun hh => ⟨⟨hh.contMDiff.neg, fun x hx => ⟨(hh.contMDiff.neg x).mdifferentiableAt (by simp),
    surjective_mfderiv_neg_iff.2 (hh.regular x (neg_eq_zero.1 hx))⟩, ?_⟩, hh.isCompact⟩,
    fun hh => ⟨neg_neg h ▸ hh.1.1.neg, fun x hx =>
      surjective_mfderiv_neg_iff.1 (hh.1.2.1 x (neg_eq_zero.2 hx)).2, hh.2⟩⟩
  ext x
  simp

end Published2.Links.Manifold3
