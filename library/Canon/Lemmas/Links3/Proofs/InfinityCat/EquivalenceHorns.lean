import Canon.Export.Higher.EquivalenceHornFillers
import Canon.Export.Higher.RlpPathStart.Proofs

/-!
# Horns with an invertible first edge, and invertible paths

`SSet.HasEquivalenceHornFillers` asks for fillers of the horns of index `0` whose first edge has an
inverse up to triangles, and `SSet.invertibleArrows` consists of the simplices of paths that are
such edges at every vertex.

## Main results

* `Published3.Links.EquivalenceHorns.hasEquivalenceHornFillers_iff`: for a quasicategory the first
  is the official condition `Export.HasLeftEquivalenceHornFillers`.
* `Published3.Links.EquivalenceHorns.invertibleArrows_eq`: the second is the official
  `Export.invertiblePaths`, for every simplicial set.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace Published3.Links.EquivalenceHorns

/-- The official condition on any simplicial set gives fillers of the horns whose first edge has an
inverse. -/
theorem hasEquivalenceHornFillers_of_left {S : SSet.{u}}
    (h : Export.HasLeftEquivalenceHornFillers S) : S.HasEquivalenceHornFillers :=
  fun n f ⟨I⟩ => h n f (SSet.isIso_homMk_of_invStruct I)

/-- **Agreement on quasicategories.**  An edge has an inverse exactly if its class in the homotopy
category is an isomorphism, so the two conditions are the same. -/
theorem hasEquivalenceHornFillers_iff (S : SSet.{u}) [SSet.Quasicategory S] :
    S.HasEquivalenceHornFillers ↔ Export.HasLeftEquivalenceHornFillers S :=
  ⟨fun h _ f hf => h f (SSet.nonempty_invStruct_of_isIso_homMk _ hf),
    hasEquivalenceHornFillers_of_left⟩

/-- **Agreement.**  The two simplicial sets of invertible paths are equal. -/
theorem invertibleArrows_eq (S : SSet.{u}) : S.invertibleArrows = Export.invertiblePaths S := by
  refine Subfunctor.ext (funext fun m => Set.ext fun s => ?_)
  rw [Export.mem_invertiblePaths_iff]
  refine SSet.stdSimplex.objEquiv.forall_congr fun c => ?_
  rw [uncurry_eq, SSet.cylinderEdge_whiskerLeft]
  rfl

end Published3.Links.EquivalenceHorns
