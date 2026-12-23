import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityTwo.PointwiseInvertible

/-!
# The maps to the cores

The maps from a simplicial set to the cores of the levels of a Reedy fibrant object are the core of
the maps to the object.

## Main definitions

* `AdditionalLemmas.InfinityTwo.coreObject`: the simplicial space of the cores.
* `AdditionalLemmas.InfinityTwo.IsReedyFibrant.coreIso`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet HigherFusion FoundationalLemmas.Joyal
open InfinityCat (core coreMap)

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}} {K L : SSet.{u}}

/-- The cores of the levels. -/
def coreObject (H : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} where
  obj a := (core (H.obj a) : SSet.{u})
  map θ := coreMap (H.map θ)
  map_id a := by rw [H.map_id, InfinityCat.coreMap_id]
  map_comp θ θ' := by rw [H.map_comp, InfinityCat.coreMap_comp]

variable (hH : IsReedyFibrant H)

include hH

/-- A simplex of the maps out of `K` lies in the core exactly when its values do. -/
theorem IsReedyFibrant.mem_core_iff {q : SimplexCategoryᵒᵖ} (t : (shapeSpace K H).obj q) :
    t ∈ (core (shapeSpace K H)).obj q ↔
      ∀ (a : SimplexCategoryᵒᵖ) (x : K.obj a), shapeSpace.value t x ∈ (core (H.obj a)).obj q := by
  have := hH.quasicategory_shapeSpace K
  have := hH.quasicategory
  refine ⟨fun h a x e => ?_, fun h e => ?_⟩
  · exact (InfinityCat.isInvertibleEdge_iff_edge _).2 ((hH.isInvertibleEdge_shapeSpace_iff _).1
      ((InfinityCat.isInvertibleEdge_iff_edge _).1 (h e)) a x)
  · exact (InfinityCat.isInvertibleEdge_iff_edge _).2 ((hH.isInvertibleEdge_shapeSpace_iff _).2
      fun a x => (InfinityCat.isInvertibleEdge_iff_edge _).1 (h a x e))

/-- The maps to the cores are the core of the maps. -/
def IsReedyFibrant.coreIso (K : SSet.{u}) :
    shapeSpace K (coreObject H) ≅ (core (shapeSpace K H) : SSet.{u}) :=
  NatIso.ofComponents (fun q => Equiv.toIso
    { toFun := fun s => ⟨
        { app := fun a => ↾fun x => (shapeSpace.value s x).1
          naturality := fun a b θ => by
            ext x
            exact congrArg Subtype.val (NatTrans.naturality_apply
              (s : K ⟶ (coreObject H).flip.obj q) θ x) },
        (hH.mem_core_iff _).2 fun a x => (shapeSpace.value s x).2⟩
      invFun := fun t =>
        { app := fun a => ↾fun x => ⟨shapeSpace.value t.1 x, (hH.mem_core_iff t.1).1 t.2 a x⟩
          naturality := fun a b θ => by
            ext x
            exact Subtype.ext (by exact NatTrans.naturality_apply (t.1 : K ⟶ H.flip.obj q) θ x) }
      left_inv := fun s => rfl
      right_inv := fun t => rfl }) fun θ => rfl

/-- Restriction of the maps to the cores is the core of the restriction. -/
theorem IsReedyFibrant.res_coreIso (i : K ⟶ L) :
    shapeSpace.res i (coreObject H) ≫ (hH.coreIso K).hom =
      (hH.coreIso L).hom ≫ coreMap (shapeSpace.res i H) :=
  rfl

end AdditionalLemmas.InfinityTwo
