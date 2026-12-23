import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Push
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.StrictNerve
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Composite

/-!
# Strict functors on the endomorphisms of the units

A strict functor of linear Gray monoids is a monoidal 2-functor whose comparison of the units is an
equality of objects.  So conjugation by this comparison changes nothing, and the two functors that
a strict functor induces on the endomorphisms of the units agree.

## Main definitions

* `HigherFusion.LinearGrayCat.strictHom Φ`: a strict functor, as a monoidal 2-functor.
* `HigherFusion.LinearGrayCat.strictEndIso Φ`: the two functors agree.

## Main results

* `HigherFusion.LinearGrayCat.isMonoidal_strictEndIso`: they agree as monoidal functors.
* `HigherFusion.LinearGrayCat.cell_conjSquare_strictEndIso`: the squares of isomorphisms.
-/

universe w u

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion.LinearGrayCat

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification FurtherNotions.CentralEnd
open AdditionalLemmas.EndUnit LinearTwoCat

variable {k : Type w} [Field k]

section Conj

/-- Two equalities are equal. -/
theorem eq_of_exists_eqToHom {A : Type*} [Category A] {a b : A} {f g : a ⟶ b}
    (hf : ∃ e, f = eqToHom e) (hg : ∃ e, g = eqToHom e) : f = g :=
  hf.choose_spec.trans hg.choose_spec.symm

variable {B : LinearTwoCat.{w, u} k} {a b : B}

/-- The unit of the equivalence of equal objects is an equality. -/
theorem exists_unit_equivalenceOfEq (h : a = b) :
    ∃ e, (equivalenceOfEq h).unit.hom = eqToHom e := by
  subst h
  exact exists_inv_eqToHom (i := λ_ (𝟙 a)) ⟨Strict.id_comp _, by
    rw [Strict.leftUnitor_eqToIso]; rfl⟩

/-- The counit of the equivalence of equal objects is an equality. -/
theorem exists_counit_equivalenceOfEq (h : a = b) :
    ∃ e, (equivalenceOfEq h).counit.hom = eqToHom e := by
  subst h
  exact ⟨Strict.id_comp _, by
    change (λ_ (𝟙 a)).hom = _
    rw [Strict.leftUnitor_eqToIso]; rfl⟩

/-- Conjugation by an equality of objects changes nothing. -/
theorem arr_conj_equivalenceOfEq (h : a = b) (f : b ⟶ b) :
    arr ((equivalenceOfEq h).hom ≫ f ≫ (equivalenceOfEq h).inv) = arr f := by
  subst h
  simp

/-- Conjugation by an equality of objects changes nothing. -/
theorem cell_conj_equivalenceOfEq (h : a = b) {f g : b ⟶ b} (η : f ⟶ g) :
    cell ((equivalenceOfEq h).hom ◁ η ▷ (equivalenceOfEq h).inv) = cell η := by
  subst h
  simp

/-- The square of a conjugate by an equality of objects is an equality. -/
theorem exists_conjCancel_equivalenceOfEq (h : a = b) (f : b ⟶ b) :
    ∃ e, ((equivalenceOfEq h).conjCancel f).hom = eqToHom e :=
  exists_comp_eqToHom (SameCell.associator_hom _ _ _) <| exists_whiskerLeft_eqToHom _ <|
    exists_comp_eqToHom (SameCell.associator_hom _ _ _) <| exists_comp_eqToHom
      (exists_whiskerLeft_eqToHom _ (exists_counit_equivalenceOfEq h))
      ⟨Strict.comp_id f, by rw [Strict.rightUnitor_eqToIso]; rfl⟩

/-- The unit constraint of conjugation by an equality of objects is an equality. -/
theorem exists_unit_conj (h : a = b) : ∃ e, ((equivalenceOfEq h).unit.hom ≫
    (equivalenceOfEq h).hom ◁ (λ_ (equivalenceOfEq h).inv).inv) = eqToHom e :=
  exists_comp_eqToHom (exists_unit_equivalenceOfEq h) <| exists_whiskerLeft_eqToHom _ <|
    exists_inv_eqToHom ⟨Strict.id_comp _, by rw [Strict.leftUnitor_eqToIso]; rfl⟩

/-- The composition constraint of conjugation by an equality of objects is an equality. -/
theorem exists_endFunctorCompIso_equivalenceOfEq (h : a = b) (f g : b ⟶ b) :
    ∃ e, ((equivalenceOfEq h).endFunctorCompIso f g).hom = eqToHom e :=
  exists_comp_eqToHom (SameCell.associator_hom _ _ _) <| exists_whiskerLeft_eqToHom _ <|
    exists_comp_eqToHom (SameCell.associator_hom _ _ _) <| exists_comp_eqToHom
      (exists_whiskerLeft_eqToHom _ <| exists_comp_eqToHom (SameCell.associator_inv _ _ _) <|
        exists_comp_eqToHom (exists_whiskerRight_eqToHom _ (exists_counit_equivalenceOfEq h))
          ⟨Strict.id_comp _, by rw [Strict.leftUnitor_eqToIso]; rfl⟩)
      (SameCell.associator_inv _ _ _)

end Conj

variable {C D : LinearGrayCat.{w, u} k (Fin 1)}

/-- A strict functor, as a monoidal 2-functor. -/
abbrev strictHom (Φ : C ⟶ D) :
    MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0) :=
  (Functor.strictTensorHom 0 Φ).monoidalHomomorphism

/-- The two values of a strict functor at an endomorphism of the unit agree. -/
theorem weakEndMap_obj (Φ : C ⟶ D) (z : C.EndUnit 0) :
    (weakEndMap (strictHom Φ)).obj z = (Functor.endMap Φ 0).obj z :=
  eq_of_arr ((arr_conj_equivalenceOfEq (B := D.hom 0 0) (Functor.obj_unit Φ 0).symm
    (((Functor.fn Φ 0 0).map _ _).obj z)).trans (arr_endMap Φ z).symm)

/-- The two values of a strict functor at a 2-morphism agree. -/
theorem cell_weakEndMap_map (Φ : C ⟶ D) {z z' : C.EndUnit 0} (η : z ⟶ z') :
    cell ((weakEndMap (strictHom Φ)).map η) = cell ((Functor.endMap Φ 0).map η) :=
  (cell_conj_equivalenceOfEq (B := D.hom 0 0) (Functor.obj_unit Φ 0).symm
    (((Functor.fn Φ 0 0).map _ _).map η)).trans (cell_endMap Φ η).symm

/-- The two functors that a strict functor induces on the endomorphisms of the units. -/
def strictEndIso (Φ : C ⟶ D) : weakEndMap (strictHom Φ) ≅ Functor.endMap Φ 0 :=
  NatIso.ofComponents (fun z => eqToIso (weakEndMap_obj Φ z)) fun {z z'} η => eq_of_cell <|
    (cell_comp_eqToHom _ (weakEndMap_obj Φ z')).trans <|
      (cell_weakEndMap_map Φ η).trans (cell_eqToHom_comp (weakEndMap_obj Φ z) _).symm

/-- The components are equalities. -/
theorem strictEndIso_hom_app (Φ : C ⟶ D) (z : C.EndUnit 0) :
    (strictEndIso Φ).hom.app z = eqToHom (weakEndMap_obj Φ z) :=
  rfl

/-- They agree as monoidal functors. -/
theorem isMonoidal_strictEndIso (Φ : C ⟶ D) : NatTrans.IsMonoidal (strictEndIso Φ).hom where
  unit := by
    have h := Functor.obj_unit Φ 0
    refine eq_of_exists_eqToHom (exists_comp_eqToHom (exists_comp_eqToHom
      (exists_unit_conj (B := D.hom 0 0) h.symm) (exists_whiskerLeft_eqToHom _
        (exists_whiskerRight_eqToHom _ (exists_inv_eqToHom
          ((Functor.fn Φ 0 0).exists_mapId_eq _))))) ⟨weakEndMap_obj Φ _, rfl⟩)
      ⟨_, Functor.endMap_ε Φ 0⟩
  tensor z z' := by
    have h := Functor.obj_unit Φ 0
    refine eq_of_exists_eqToHom (exists_comp_eqToHom (exists_comp_eqToHom
      (exists_endFunctorCompIso_equivalenceOfEq (B := D.hom 0 0) h.symm _ _)
      (exists_whiskerLeft_eqToHom _ (exists_whiskerRight_eqToHom _ (exists_inv_eqToHom
          ((Functor.fn Φ 0 0).exists_mapComp_eq _ _))))) ⟨weakEndMap_obj Φ _, rfl⟩)
      (exists_comp_eqToHom ?_ ⟨_, Functor.endMap_μ Φ 0 z z'⟩)
    rw [MonoidalCategory.tensorHom_def]
    exact exists_comp_eqToHom (exists_whiskerRight_eqToHom _ ⟨weakEndMap_obj Φ _, rfl⟩)
      (exists_whiskerLeft_eqToHom _ ⟨weakEndMap_obj Φ _, rfl⟩)

/-- The square of an isomorphism to a value is the isomorphism, up to equalities. -/
theorem cell_conjSquare_strictEndIso (Φ : C ⟶ D) {z : C.EndUnit 0} {z' : D.EndUnit 0}
    (a : (Functor.endMap Φ 0).obj z ≅ z') :
    cell ((strictHom Φ).ι.conjSquare ((strictEndIso Φ).app z ≪≫ a)).inv = cell a.hom := by
  have h := Functor.obj_unit Φ 0
  refine (cell_comp_of_left _ (exists_inv_eqToHom
    (exists_conjCancel_equivalenceOfEq (B := D.hom 0 0) h.symm _))).trans ?_
  refine (cell_whiskerRight_of_id _ ⟨_, arr_eqToHom h.symm⟩).trans ?_
  exact cell_eqToHom_comp (weakEndMap_obj Φ z) a.hom

end HigherFusion.LinearGrayCat
