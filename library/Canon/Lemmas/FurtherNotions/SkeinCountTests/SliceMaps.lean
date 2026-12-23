/-
The maps of the homology sequence of a family of branes, read at one time.
-/
import Canon.Lemmas.FurtherNotions.SkeinCountTests.TimeSlices

/-!
# The homology sequence of a family of branes at one time

The relative classes of a family are those of the pair `(X, L_s)` and its boundary group is the
first homology of `L_s`, for every `s`. Under these identifications the maps of the family are those
of the exact sequence of the pair `(X, L_s)`.

## Main results

* `FurtherNotions.SkeinCountTests.absoluteClass_eq_map`: the map from the second homology of `X`.
* `FurtherNotions.SkeinCountTests.boundaryClass_map`: the boundary.
-/

noncomputable section

open Set AlgebraicTopology CategoryTheory SkeinsOnBranes
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : P → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M) (s : P)

/-- **The class of the pair given by a class of `X`** is its image under `H₂(X) → H₂(X, L_s)`, read
among the relative classes of the family. -/
theorem absoluteClass_eq_map
    (x : relativeHomology ℤ (univ : Set X) ∅ (subset_univ ∅) 2) :
    B.absoluteClass s x =
      (relativeHomology.map ℤ (timeSlice X s) (subset_univ (range (B.map s)))
        (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_timeSlice B s) 2).hom
        ((relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅)
          (subset_univ (range (B.map s))) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom x) :=
  congrArg (fun f => f.hom x) (relativeHomology.map_comp ℤ (ContinuousMap.id X) (timeSlice X s)
    (subset_univ ∅) (subset_univ (range (B.map s))) (subset_univ (track B.map))
    (mapsTo_univ _ _) (mapsTo_empty _ _) (mapsTo_univ _ _) (mapsTo_timeSlice B s) 2)

/-- **The boundary of a relative class** of the pair `(X, L_s)`, read among those of the family, is
its boundary in `H₁(L_s)`, read in the boundary group of the family. -/
theorem boundaryClass_map
    (z : relativeHomology ℤ (univ : Set X) (range (B.map s)) (subset_univ _) 2) :
    B.boundaryClass
        ((relativeHomology.map ℤ (timeSlice X s) (subset_univ (range (B.map s)))
          (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_timeSlice B s) 2).hom z) =
      (HomologicalComplex.homologyMap (singularChainMap ℤ
        (restrictPair (timeSlice X s) (mapsTo_timeSlice B s))) 1).hom
          ((relativeHomology.boundary ℤ univ (range (B.map s)) (subset_univ _) 1).hom z) :=
  (congrArg (fun f => f.hom z) (relativeHomology.boundary_naturality ℤ (timeSlice X s)
    (subset_univ (range (B.map s))) (subset_univ (track B.map)) (mapsTo_univ _ _)
    (mapsTo_timeSlice B s) 1)).symm

end FurtherNotions.SkeinCountTests
