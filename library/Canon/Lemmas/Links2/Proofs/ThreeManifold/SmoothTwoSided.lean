/-
Two-sided smooth surfaces in the proofs and in the official sense.
-/
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.LevelSurface
import Canon.Other.Proofs.Manifold.ThreeManifold.LevelSurface
import Canon.Published2.TwoSidedSurface

/-!
# Two-sided smooth surfaces

The official `Published2.TwoSidedSurface.IsTwoSidedSurface` speaks of the vectors tangent to the
boundary of the 3-manifold, `Port.IsSmoothTwoSidedSurface` and `Canon.IsSmoothTwoSidedSurface` of
the vectors whose first coordinate vanishes.  These are the same vectors, so the three notions agree
for all subsets of all smooth 3-manifolds with boundary.

## Main results

* `Published2.Links.ThreeManifold.isTwoSidedSurface_iff`
* `Published2.Links.ThreeManifold.isTwoSidedSurface_iff_port`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.ThreeManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

/-- The official two-sided smooth surfaces are those of the proofs. -/
theorem isTwoSidedSurface_iff :
    TwoSidedSurface.IsTwoSidedSurface S ↔ Canon.IsSmoothTwoSidedSurface S := by
  have key : ∀ (h : M → ℝ) (x : M), (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x ≠ 0 ∧
      ((𝓡∂ 3).IsBoundaryPoint x → ∃ v ∈ Manifold.boundaryTangentSpace (𝓡∂ 3) x,
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v ≠ 0)) ↔
      ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v ≠ (0 : ℝ) := by
    intro h x
    constructor
    · rintro ⟨h0, hb⟩
      by_cases hx : (𝓡∂ 3).IsBoundaryPoint x
      · obtain ⟨v, hv, hv0⟩ := hb hx
        exact ⟨v, fun _ => (Manifold.mem_boundaryTangentSpace_iff hx v).1 hv, hv0⟩
      · by_contra! hall
        exact h0 (ContinuousLinearMap.ext fun v => hall v fun hx' => absurd hx' hx)
    · rintro ⟨v, hv, hv0⟩
      exact ⟨fun h0 => hv0 (DFunLike.congr_fun h0 v), fun hx =>
        ⟨v, (Manifold.mem_boundaryTangentSpace_iff hx v).2 (hv hx), hv0⟩⟩
  constructor
  · rintro ⟨hc, U, h, hU, hS, hh, h0, hb⟩
    exact ⟨hc, U, h, hU, hh, hS, fun x hx => (key h x).1 ⟨h0 x hx, hb x hx⟩⟩
  · rintro ⟨hc, U, h, hU, hh, hS, hreg⟩
    exact ⟨hc, U, h, hU, hS, hh, fun x hx => ((key h x).2 (hreg x hx)).1,
      fun x hx => ((key h x).2 (hreg x hx)).2⟩

/-- The official two-sided smooth surfaces are those of the library `Port`. -/
theorem isTwoSidedSurface_iff_port :
    TwoSidedSurface.IsTwoSidedSurface S ↔ Port.IsSmoothTwoSidedSurface S :=
  isTwoSidedSurface_iff

end Published2.Links.ThreeManifold
