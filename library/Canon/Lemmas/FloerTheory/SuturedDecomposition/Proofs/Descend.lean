/-
Groups of capped systems spread to all diagrams of a sutured manifold.
-/
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.CappedMoves
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.GroupTransfer

/-!
# From a group of capped systems on one diagram to systems on all diagrams

Since moves keep the groups of capped systems, such a group is, for every admissible diagram and
all data, the homology of some system for generic paths.  This is the spread that the surface
decomposition needs on the decomposed manifold.

## Main results

* `FarFloer.Sutured.exists_orientations_of_hasCappedGroup`: a system on every diagram.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A system on every diagram.**  If one admissible diagram has a group of capped systems, then
for every admissible diagram and all data some system has this homology for generic paths. -/
theorem exists_orientations_of_hasCappedGroup (G : Type) [AddCommGroup G] (E : BalancedDiagram γ)
    (hE : E.IsAdmissible) (hG : HasCappedGroup G E) (D : BalancedDiagram γ) [Nonempty D.Surface]
    (hD : D.IsAdmissible) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ or : T.Orientations,
      T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ G) :=
  ((isKeptByOuterMoves_hasCappedGroup G).holds hE hG hD).exists_orientations hD T

end FarFloer.Sutured

end
