/-
The surface without points.
-/
import Canon.FoamCategories.Ball.OrientedSurface

/-!
# The empty surface

The manifold with no points gives an oriented surface with no points in every manifold.

## Main definitions

* `FoamCat.emptySurface`: it.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace FoamCat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (W : Type*) [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The surface with no points. -/
def emptySurface : OrientedSurface I W where
  carrier := ∅
  boundary := ∅
  frames := ∅
  exists_parametrization' := by
    let c : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
    have hM : IsManifold (𝓡∂ 2) ∞ Empty := isManifold_of_contDiffOn _ _ _ fun _ _ he => he.elim
    have h1 : IsManifold (𝓡∂ 2) 1 Empty := IsManifold.of_le (n := ∞) (by simp)
    refine ⟨Empty, inferInstance, inferInstance, inferInstance, c, hM,
      ⟨fun x => x.elim, fun x => x.elim⟩, fun x => x.elim, fun x => x.elim, fun x => x.elim,
      fun x => x.elim, ?_, ?_, ?_⟩
    · exact (range_eq_empty _).symm
    · exact (eq_empty_of_forall_notMem (fun _ h => h.elim fun x _ => x.elim)).symm
    · exact (eq_empty_of_forall_notMem (fun _ h => h.elim fun x _ => x.elim)).symm

end FoamCat

end
