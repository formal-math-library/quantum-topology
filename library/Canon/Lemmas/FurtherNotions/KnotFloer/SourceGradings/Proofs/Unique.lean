import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.EveryMarked

/-!
# The hat knot Floer homology of a link is unique

Over every commutative ring an oriented link of the three-sphere has exactly one hat knot Floer
homology, up to isomorphism in every bidegree.

## Main results

* `FurtherNotions.KnotFloer.exists_forall_isLinkHatHomology_iff`: existence and uniqueness.
-/

open scoped Manifold ContDiff
open HeegaardFloer

namespace FurtherNotions.KnotFloer

/-- **The hat knot Floer homology of a link exists and is unique** up to isomorphism in every
bidegree. -/
theorem exists_forall_isLinkHatHomology_iff (R : Type) [CommRing R] {m : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) :
    ∃ H : ℚ → ℤ → ModuleCat.{0} R, ∀ H' : ℚ → ℤ → ModuleCat.{0} R,
      IsLinkHatHomology R L H' ↔ ∀ d i, Nonempty (H' d i ≃ₗ[R] H d i) := by
  obtain ⟨H, hH⟩ := exists_isLinkHatHomology R L
  refine ⟨H, fun H' => ⟨fun h => h.nonempty_linearEquiv hH, fun h => ?_⟩⟩
  obtain ⟨⟨Y, _, _, _, _, o, K, hK, D, z, or, hA, hD, hJ⟩, h₀⟩ := hH
  refine ⟨⟨Y, _, _, _, _, o, K, hK, D, z, or, hA, hD, AnalyticDiagram.holdsForGenericPath_mono hJ
    fun J ⟨hf, M, A, hg, hp⟩ => ⟨hf, M, A, hg, fun e i => ?_⟩⟩, fun d i hd => ?_⟩
  · exact (h _ i).elim fun f => (hp e i).map fun g => f.trans g
  · have := h₀ d i hd
    exact (h d i).elim fun f => f.toEquiv.subsingleton

end FurtherNotions.KnotFloer
