import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single

/-!
# Functors that are adjoint on one side only

An exact functor that is left adjoint to another one is not right adjoint to it, if an object with a
nonzero image has no maps to the subobject that comes from this image.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_zero_of_mono_counit`,
  `FurtherNotions.WebsterWilliamson.eq_zero_of_epi_unit`: there are no maps.
* `FurtherNotions.WebsterWilliamson.isEmpty_adjunction_of_eq_zero`,
  `FurtherNotions.WebsterWilliamson.isEmpty_adjunction_of_eq_zero'`: the functors on complexes.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Stalks

variable {A B C ι : Type*} [Category* A] [Category* B] [Category* C] [HasZeroMorphisms B]
  [HasZeroMorphisms C] {G : ι → B ⥤ C} {V : B} (hV : ∀ g : V ⟶ V, (∀ i, (G i).map g = 0) → g = 0)

include hV

/-- An object has no maps to a subobject that functors take to zero, if these functors are together
faithful on the endomorphisms of the object. -/
theorem eq_zero_of_mono_counit {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) [Mono (adj.counit.app V)]
    (h : ∀ i, IsZero ((G i).obj (L.obj (R.obj V)))) (g : V ⟶ L.obj (R.obj V)) : g = 0 :=
  (cancel_mono (adj.counit.app V)).1 ((hV (g ≫ adj.counit.app V) fun i ↦ (Functor.map_comp ..).trans
    ((congrArg (· ≫ _) ((h i).eq_of_tgt _ 0)).trans zero_comp)).trans zero_comp.symm)

/-- An object has no maps from a quotient that functors take to zero, if these functors are together
faithful on the endomorphisms of the object. -/
theorem eq_zero_of_epi_unit {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) [Epi (adj.unit.app V)]
    (h : ∀ i, IsZero ((G i).obj (R.obj (L.obj V)))) (g : R.obj (L.obj V) ⟶ V) : g = 0 :=
  (cancel_epi (adj.unit.app V)).1 ((hV (adj.unit.app V ≫ g) fun i ↦ (Functor.map_comp ..).trans
    ((congrArg (_ ≫ ·) ((h i).eq_of_src _ 0)).trans comp_zero)).trans comp_zero.symm)

end Stalks

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {L : A ⥤ B} {E : B ⥤ A} [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

omit [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
/-- If there are no maps from an object to a value of an exact functor, then there are none between
the complexes in degree zero. -/
theorem subsingleton_hom_single {V : A} {W : B} (h : ∀ g : V ⟶ E.obj W, g = 0) :
    Subsingleton ((Plus.singleFunctor A 0).obj V ⟶
      E.mapDerivedPlus.obj ((Plus.singleFunctor B 0).obj W)) :=
  have := subsingleton_of_forall_eq 0 h
  ((Functor.FullyFaithful.ofFullyFaithful (Plus.singleFunctor A 0)).homEquiv.trans
    ((singlePlusIso E).app W).symm.homToEquiv).symm.subsingleton

variable {V : A} (hV : ¬ IsZero (L.obj V))

include hV

/-- An exact functor is not right adjoint to another one on complexes, if an object with a nonzero
image has no maps to the object that comes from this image. -/
theorem isEmpty_adjunction_of_eq_zero (h : ∀ g : V ⟶ E.obj (L.obj V), g = 0) :
    IsEmpty (L.mapDerivedPlus ⊣ E.mapDerivedPlus) := by
  refine ⟨fun adj ↦ hV ((IsZero.iff_id_eq_zero _).2 ((Plus.singleFunctor B 0).map_injective ?_))⟩
  have := subsingleton_hom_single h
  exact (((singlePlusIso L).app V).symm.homFromEquiv.trans
    (adj.homEquiv _ _)).subsingleton.elim _ _

/-- The unit of an adjunction of functors on complexes is not zero at an object with a nonzero
image. -/
theorem exists_hom_single_ne_zero {R : Plus B ⥤ Plus A} (adj : L.mapDerivedPlus ⊣ R) :
    ∃ f : (Plus.singleFunctor A 0).obj V ⟶ R.obj ((Plus.singleFunctor B 0).obj (L.obj V)),
      f ≠ 0 := by
  by_contra! h
  have := subsingleton_of_forall_eq 0 h
  exact hV ((IsZero.iff_id_eq_zero _).2 ((Plus.singleFunctor B 0).map_injective
    ((((singlePlusIso L).app V).symm.homFromEquiv.trans (adj.homEquiv _ _)).subsingleton.elim _ _)))

/-- An exact functor is not left adjoint to another one on complexes, if an object with a nonzero
image has no maps from the object that comes from this image. -/
theorem isEmpty_adjunction_of_eq_zero' (h : ∀ g : E.obj (L.obj V) ⟶ V, g = 0) :
    IsEmpty (E.mapDerivedPlus ⊣ L.mapDerivedPlus) := by
  refine ⟨fun adj ↦ hV ((IsZero.iff_id_eq_zero _).2 ((Plus.singleFunctor B 0).map_injective ?_))⟩
  have := subsingleton_of_forall_eq 0 h
  have h' : Subsingleton (E.mapDerivedPlus.obj ((Plus.singleFunctor B 0).obj (L.obj V)) ⟶
      (Plus.singleFunctor A 0).obj V) :=
    ((Functor.FullyFaithful.ofFullyFaithful (Plus.singleFunctor A 0)).homEquiv.trans
      ((singlePlusIso E).app (L.obj V)).symm.homFromEquiv).symm.subsingleton
  exact (((singlePlusIso L).app V).symm.homToEquiv.trans
    (adj.homEquiv _ _).symm).subsingleton.elim _ _

end FurtherNotions.WebsterWilliamson
