import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.PowerSheaf

/-!
# The mapping spaces of a coherent nerve as mapping objects

For objects `X` and `T` of a simplicial category whose mapping objects are Kan complexes the map
from the mapping object to the mapping space of the coherent nerve is a weak equivalence.  The
mapping objects and the mapping spaces of the simplicial categories of families are fibrant
sheaves in the parameters, and the map is bijective on vertices for all of them.

See more: Lurie, *Higher topos theory*, Theorem 2.2.0.1.

## Main results

* `FurtherTheory.AnimatedEquivalence.exists_mappingUnit`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat SimplicialCategory CoherentNerve

namespace FurtherTheory.AnimatedEquivalence

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)]
  (X T : C)

/-- The mapping object of a simplicial category with Kan complexes as mapping objects is weakly
equivalent to the mapping space of the coherent nerve. -/
theorem isWeakEquivalence_mappingUnit : HigherCat.IsWeakEquivalence (mappingUnit X T) := by
  have hp := IsFibrantSheaf.isWeakEquivalence_point (Power.unit X T)
    (Power.isFibrantSheaf_homs X T) (Power.isFibrantSheaf_nerveHoms X T)
    (Power.isWeakEquivalence_homs_firstVertex X T)
    (Power.isWeakEquivalence_nerveHoms_firstVertex X T)
    fun n => bijective_mappingUnit_zero (C := Power Δ[n] C) ⟨X⟩ ⟨T⟩
  let G := Power.constant (C := C) (Δ[0] : SSet.{v})
  have hG (X Y : C) : IsIso (G.map X Y) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).2 (Power.bijective_constant_map X Y d)
  have := Power.quasicategory_nerve (C := C) (Δ[0] : SSet.{v})
  refine (isWeakEquivalence_push (mapOfEnriched G) (mapOfEnriched_vertexOf G X)
    (mapOfEnriched_vertexOf G T) (rlp_monomorphisms_mapOfEnriched G (fun X => ⟨X.obj, rfl⟩)
      fun X Y => MorphismProperty.rlp_of_isIso _ _)).of_comp_right ?_
  rw [mappingUnit_push]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp hp

/-- **The mapping object is the mapping space of the coherent nerve**: the map whose family is the
constant family precomposed at the bottom is a weak equivalence. -/
theorem exists_mappingUnit : ∃ ν : liftedHom X T ⟶
    SSet.mapSpace (SimplicialNerve C) (vertexOf X) (vertexOf T),
      MapSpace.family ν = BottomAction.nerveMap (fst (liftedHom X T) Δ[1])
        (isConstantAtZero_const T (snd (liftedHom X T) Δ[1])) ∧ HigherCat.IsWeakEquivalence ν := by
  refine ⟨mappingUnit X T, ?_, isWeakEquivalence_mappingUnit X T⟩
  rw [← Category.id_comp (mappingUnit X T), family_mappingUnit]
  exact BottomAction.nerveMap_congr _ _ _ (Category.comp_id _) rfl rfl

end FurtherTheory.AnimatedEquivalence
