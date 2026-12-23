import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.InfinityTwo.CoreFibration
import Canon.Lemmas.InfinityTwo.CoreOfShapes
import Canon.Lemmas.InfinityTwo.PowerOfShapes

/-!
# The simplicial space of the cores

For a Reedy fibrant object the simplicial space of the cores of its levels has fibrant restrictions.
For an object that is fibrant in both directions it is a complete Segal space. The same holds for
the cores of the maps from a simplicial set to the levels.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.IsReedyFibrant.hasFibrantRestrictions`
* `AdditionalLemmas.InfinityTwo.IsBifibrant.isCompleteSegalSpace`
* `AdditionalLemmas.InfinityTwo.coreRow`: the cores of the maps from a simplicial set to the levels.
-/

universe u

open CategoryTheory SSet Opposite Simplicial MonoidalCategory HigherFusion FoundationalLemmas.Joyal
open HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open InfinityCat (core coreMap)

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}} {K L : SSet.{u}}

/-- The simplicial space of the cores has fibrant restrictions. -/
theorem IsReedyFibrant.hasFibrantRestrictions (hH : IsReedyFibrant H) :
    HasFibrantRestrictions (coreObject H) := fun c U => by
  have := fibration_coreMap (hH.isIsofibration U.ι)
  rw [fibration_iff] at this ⊢
  exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (hH.coreIso _) (hH.coreIso _)
    (hH.res_coreIso U.ι).symm)).2 this

/-- A trivial fibration of restriction gives one for the simplicial space of the cores. -/
theorem IsReedyFibrant.rlp_res_coreObject (hH : IsReedyFibrant H) (i : K ⟶ L)
    (hi : (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res i H)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res i (coreObject H)) := by
  have := hH.quasicategory_shapeSpace
  exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (hH.coreIso _) (hH.coreIso _)
    (hH.res_coreIso i).symm)).2 (rlp_coreMap hi)

/-- The cores of the levels of an object that is fibrant in both directions form a complete Segal
space. -/
theorem IsBifibrant.isCompleteSegalSpace (hH : IsBifibrant H) :
    IsCompleteSegalSpace (coreObject H) := by
  have hX := hH.hasFibrantRestrictions
  have := SSet.stdSimplex.isTerminalObj₀.mono_from
    (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge.{u})
  have hS : IsSegalSpace (coreObject H) := Checks.FunctorSpace.isSegalSpace_of_rlp hX
    (fun d => have := hH.quasicategory d; InfinityCat.kanComplex_core_of_innerHorns _)
    fun p => hH.rlp_res_coreObject _ (hH.rlp _ (restrictionBijective_of_llp
      fun _ _ q hq => Checks.FunctorSpace.innerAnodyne_splitShape p q hq.2.2.1.mem))
  exact (Checks.FunctorSpace.isCompleteSegalSpace_iff_rlp hX hS).2 (hH.rlp_res_coreObject _
    (hH.rlp _ (restrictionBijective_of_llp llp_isofibrations_end₀)))

/-- The simplicial space of the cores of the maps from `A` to the levels. -/
abbrev coreRow (H : SimplicialObject SSet.{u}) (A : SSet.{u}) : SimplicialObject SSet.{u} :=
  coreObject (H ⋙ ihom A)

/-- Isomorphic simplicial sets have isomorphic cores. -/
def coreIsoOfIso {X Y : SSet.{u}} (e : X ≅ Y) : (core X : SSet.{u}) ≅ (core Y : SSet.{u}) where
  hom := coreMap e.hom
  inv := coreMap e.inv
  hom_inv_id := by rw [← InfinityCat.coreMap_comp, e.hom_inv_id, InfinityCat.coreMap_id]
  inv_hom_id := by rw [← InfinityCat.coreMap_comp, e.inv_hom_id, InfinityCat.coreMap_id]

/-- Restriction for the simplicial space of the cores of the maps from `A` is composition with
restriction on the cores of the maps from `A`. -/
def resCoreRowIso (hH : IsReedyFibrant H) (i : K ⟶ L) (A : SSet.{u}) :
    Arrow.mk (shapeSpace.res i (coreRow H A)) ≅
      Arrow.mk (coreMap ((ihom A).map (shapeSpace.res i H))) :=
  Arrow.isoMk ((hH.power A).coreIso L ≪≫ coreIsoOfIso (powerIso H L A))
    ((hH.power A).coreIso K ≪≫ coreIsoOfIso (powerIso H K A)) rfl

end AdditionalLemmas.InfinityTwo
