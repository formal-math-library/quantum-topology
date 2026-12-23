import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.StructuredArrows

/-!
# Functors with contractible categories of morphisms from their values

A map of simplicial sets is a weak equivalence if its opposite is one.  So a functor `F` is a weak
equivalence of nerves if the categories of morphisms from values of `F` to any object are
contractible by natural transformations.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_of_op`
* `FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_costructuredArrow`
-/

universe u v

open CategoryTheory Opposite HigherCat

namespace FurtherProofs.MultifusionClassification

variable {X Y W : SSet.{u}}

/-- The opposite of a homotopy class of maps. -/
noncomputable def opClass (X W : SSet.{u}) : HomotopyClass X W → HomotopyClass X.op W.op :=
  Quot.lift (fun g => .mk (SSet.opFunctor.map g)) fun _ _ ⟨H⟩ =>
    (HomotopyClass.mk_eq_of_homotopy (InfinityCat.nonempty_homotopy_op H).some).symm

/-- The homotopy classes of maps are those of the opposite maps. -/
theorem opClass_bijective : Function.Bijective (opClass X W) := by
  refine ⟨fun c c' h => ?_, fun c => ?_⟩
  · have key (c : HomotopyClass X W) : HomotopyClass.postcomp _
        (SSet.opFunctorCompOpFunctorIso.hom.app W) (HomotopyClass.precomp
          (SSet.opFunctorCompOpFunctorIso.inv.app X) _ (opClass _ _ (opClass _ _ c))) = c := by
      obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      refine congrArg HomotopyClass.mk ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (SSet.opFunctorCompOpFunctorIso.hom.naturality g)).trans
          (Iso.inv_hom_id_app_assoc _ _ _))
    rw [← key c, ← key c', h]
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    have : SSet.opFunctor.Full := inferInstanceAs SSet.opEquivalence.functor.Full
    exact ⟨.mk (SSet.opFunctor.preimage g), congrArg _ (SSet.opFunctor.map_preimage g)⟩

/-- A map of simplicial sets is a weak equivalence if its opposite is one. -/
theorem isWeakEquivalence_of_op {f : X ⟶ Y} (hf : IsWeakEquivalence (SSet.opFunctor.map f)) :
    IsWeakEquivalence f := fun W _ => by
  have : SSet.KanComplex W.op := InfinityCat.kanComplex_op
  have h : opClass X W ∘ HomotopyClass.precomp f W =
      HomotopyClass.precomp (SSet.opFunctor.map f) W.op ∘ opClass Y W := by
    funext c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (SSet.opFunctor.map_comp f g)
  refine (Function.Bijective.of_comp_iff' opClass_bijective _).1 ?_
  rw [h]
  exact (hf W.op).comp opClass_bijective

/-- **Theorem A** for large categories, with the morphisms from values of the functor. -/
theorem isWeakEquivalence_nerveMap_of_costructuredArrow {C D : Type (max u v)} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) (h : ∀ Y, Contracts (CostructuredArrow F Y)) :
    IsWeakEquivalence (nerveMap F) := by
  have h₁ : IsWeakEquivalence (nerveMap F.op) :=
    isWeakEquivalence_nerveMap_of_structuredArrow F.op fun Y =>
      (h Y.unop).op.of_equivalence (costructuredArrowOpEquivalence F Y.unop)
  exact isWeakEquivalence_of_op (.of_comp_left (isWeakEquivalence_of_isIso
    (SSet.nerveOppositeIso C).hom) (h₁.comp (isWeakEquivalence_of_isIso
      (SSet.nerveOppositeIso D).hom)))

end FurtherProofs.MultifusionClassification
