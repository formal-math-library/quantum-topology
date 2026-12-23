import Canon.Lemmas.LanglandsSatake.ExteriorProduct.Exactness
import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorAdditive
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# The external product is exact in each variable

On smooth schemes over a field of characteristic zero `M ⊠ N` is exact in each of the two modules.
It is the tensor product over the functions of the inverse images of the two modules.

## Main results

* `LanglandsSatake.externalProduct_eq_comp`
* `LanglandsSatake.preservesFiniteLimits_externalProduct_obj`,
  `LanglandsSatake.preservesFiniteColimits_externalProduct_obj`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom]

omit [CharZero k] in
private theorem smooth_prod_obj : Smooth (X ⨯ Y).hom :=
  haveI := isMultiplicative_smooth.{u}
  haveI := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) _ _ ‹Smooth X.hom› ‹Smooth Y.hom›

section Factors

variable {A B A' B' C : Type*} [Category A] [Category B] [Category A'] [Category B'] [Category C]

/-- With the first argument fixed, functors in front of both arguments go one by one. -/
def curryProdObjIso (P : A ⥤ A') (Q : B ⥤ B') (F : A' × B' ⥤ C) (M : A) :
    (Functor.curry.obj (P.prod Q ⋙ F)).obj M ≅ Q ⋙ (Functor.curry.obj F).obj (P.obj M) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp

/-- With the second argument fixed, functors in front of both arguments go one by one. -/
def curryProdFlipObjIso (P : A ⥤ A') (Q : B ⥤ B') (F : A' × B' ⥤ C) (N : B) :
    (Functor.curry.obj (P.prod Q ⋙ F)).flip.obj N ≅
      P ⋙ (Functor.curry.obj F).flip.obj (Q.obj N) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp

/-- A bifunctor with functors in front of both arguments, one by one. -/
theorem curryProd_eq (P : A ⥤ C) (R : B ⥤ C) (F : C × C ⥤ C) :
    Functor.curry.obj (P.prod R ⋙ F) =
      P ⋙ Functor.curry.obj F ⋙ (Functor.whiskeringLeft B C C).obj R := by
  refine CategoryTheory.Functor.ext (fun M => CategoryTheory.Functor.ext (fun N => rfl)
    fun N N' ψ => ?_) fun M M' φ => ?_
  · simp
  · ext N
    simp

end Factors

-- the factors are variables, their types those of the factors of the external product: compared
-- at the tensor product itself the kernel would unfold it
omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
private theorem nonempty_obj_iso_of_eq (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {P Q F G E} (_hP : (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves = P)
    (_hQ : (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves = Q)
    (_hF : tensorModules (X ⨯ Y) = F) (_hG : tensorFunctor (X ⨯ Y) = G)
    (_hE : externalProduct X Y = E) (hG : Functor.curry.obj F = G)
    (hE : E = Functor.curry.obj (P.prod Q ⋙ F)) :
    Nonempty (E.obj M ≅ Q ⋙ G.obj (P.obj M)) := by
  subst hG hE
  exact ⟨curryProdObjIso P Q F M⟩

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
private theorem nonempty_flip_obj_iso_of_eq (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    {P Q F G E} (_hP : (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves = P)
    (_hQ : (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves = Q)
    (_hF : tensorModules (X ⨯ Y) = F) (_hG : tensorFunctor (X ⨯ Y) = G)
    (_hE : externalProduct X Y = E) (hG : Functor.curry.obj F = G)
    (hE : E = Functor.curry.obj (P.prod Q ⋙ F)) :
    Nonempty (E.flip.obj N ≅ P ⋙ G.flip.obj (Q.obj N)) := by
  subst hG hE
  exact ⟨curryProdFlipObjIso P Q F N⟩

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- `M ⊠ (-)` is the inverse image followed by tensoring with `pr^*M`. -/
theorem nonempty_externalProduct_obj_iso (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((externalProduct X Y).obj M ≅
      (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves ⋙
        (tensorFunctor (X ⨯ Y)).obj
          ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.obj M)) :=
  nonempty_obj_iso_of_eq M rfl rfl rfl rfl rfl (G := tensorFunctor (X ⨯ Y)) rfl externalProduct_eq

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- `(-) ⊠ N` is the inverse image followed by tensoring with `pr^*N`. -/
theorem nonempty_externalProduct_flip_obj_iso
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty ((externalProduct X Y).flip.obj N ≅
      (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves ⋙
        (tensorFunctor (X ⨯ Y)).flip.obj
          ((transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj N)) :=
  nonempty_flip_obj_iso_of_eq N rfl rfl rfl rfl rfl (G := tensorFunctor (X ⨯ Y)) rfl externalProduct_eq

instance preservesFiniteLimits_externalProduct_obj
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    PreservesFiniteLimits ((externalProduct X Y).obj M) :=
  haveI := smooth_prod_obj (X := X) (Y := Y)
  haveI := (exact_pullbackTensor_right (isPullback_prod_left X Y) M).1
  (nonempty_externalProduct_obj_iso M).elim fun e => preservesFiniteLimits_of_natIso e.symm

instance preservesFiniteColimits_externalProduct_obj
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    PreservesFiniteColimits ((externalProduct X Y).obj M) :=
  haveI := smooth_prod_obj (X := X) (Y := Y)
  haveI := (exact_pullbackTensor_right (isPullback_prod_left X Y) M).2
  (nonempty_externalProduct_obj_iso M).elim fun e => preservesFiniteColimits_of_natIso e.symm

instance preservesFiniteLimits_externalProduct_flip
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    PreservesFiniteLimits ((externalProduct X Y).flip.obj N) :=
  haveI := smooth_prod_obj (X := X) (Y := Y)
  haveI := (exact_pullbackTensor_left (isPullback_prod_left X Y) N).1
  (nonempty_externalProduct_flip_obj_iso N).elim fun e => preservesFiniteLimits_of_natIso e.symm

instance preservesFiniteColimits_externalProduct_flip
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    PreservesFiniteColimits ((externalProduct X Y).flip.obj N) :=
  haveI := smooth_prod_obj (X := X) (Y := Y)
  haveI := (exact_pullbackTensor_left (isPullback_prod_left X Y) N).2
  (nonempty_externalProduct_flip_obj_iso N).elim fun e => preservesFiniteColimits_of_natIso e.symm

variable (Y) in
omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The external product through the tensor product over the functions. -/
theorem externalProduct_eq_comp :
    externalProduct X Y = (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves ⋙
      tensorFunctor (X ⨯ Y) ⋙ (Functor.whiskeringLeft _ _ _).obj
        (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves :=
  externalProduct_eq.trans (curryProd_eq _ _ _)

end LanglandsSatake

end
