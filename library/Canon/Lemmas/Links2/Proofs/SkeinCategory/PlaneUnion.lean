/-
Objects and morphisms of the plane inside disjoint planes of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanes
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PairSpread
import Canon.Published2.SkeinCategory.InducedUnion

/-!
# Planes in a surface

An embedding of a disjoint union of planes in a surface induces a functor of several variables
between their skein categories, `Published2.SkeinCategory.inducedUnion`.  The functors
`RibbonGraphB.SkeinCat.inPlanes` and `RibbonGraphB.SkeinCat.pairJuxtapose` are this functor, for
planes in any surface and for two planes in the plane.

## Main results

* `Published2.Links.SkeinCategory.inPlanes_eq_inducedUnion`
* `Published2.Links.SkeinCategory.pairJuxtapose_eq_inducedUnion`
* `Published2.Links.SkeinCategory.pairJuxtapose_eq_inPlanes`
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

namespace Published2.Links.SkeinCategory

open Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **Planes in a surface.** The functor that puts objects and morphisms of the skein category of
the plane inside disjoint embedded planes of a surface is the functor induced by the embedding of
the disjoint union of the planes. -/
theorem inPlanes_eq_inducedUnion {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N} {r : ℕ}
    {φ : Fin r → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
    (hle : ∀ i, (φ i).range ≤ U) :
    SkeinCat.inPlanes k θ (C := C) hφ hle =
      inducedUnion k θ (fun i => (φ i).toFun) (U := fun _ => ⊤) hle hφ
        (fun i p _ => (φ i).mem_range p) (fun i => (φ i).injective.injOn)
        fun i p _ => (φ i).det_pos p :=
  rfl

/-- What lies in the two planes of a pair, beside each other, is what lies inside two planes of the
surface `ℝ²`. -/
theorem pairJuxtapose_eq_inPlanes :
    SkeinCat.pairJuxtapose k θ (C := C) =
      SkeinCat.inPlanes k θ pairwiseDisjoint_pairPlane fun _ => le_top :=
  rfl

/-- **Two planes in the plane.** The functor that puts the contents of the two planes of a pair
beside each other is the functor induced by the embedding of their disjoint union. -/
theorem pairJuxtapose_eq_inducedUnion :
    SkeinCat.pairJuxtapose k θ (C := C) =
      inducedUnion k θ (fun i => (pairPlane i).toFun) (U := fun _ => ⊤) (fun _ => le_top)
        pairwiseDisjoint_pairPlane (fun i p _ => (pairPlane i).mem_range p)
        (fun i => (pairPlane i).injective.injOn) fun i p _ => (pairPlane i).det_pos p :=
  rfl

end Published2.Links.SkeinCategory
