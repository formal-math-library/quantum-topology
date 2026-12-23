import Canon.LanglandsSatake.ExternalProduct.Basic
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Additive

/-!
# The external product is additive in each variable

The tensor product over the functions is additive in each argument, so the external product is.
Each step is proved over an arbitrary functor in place of the concrete one, which keeps the kernel
from unfolding sheafifications.

## Main results

* `LanglandsSatake.additive_externalProduct_obj`: it is additive in the second variable;
* `LanglandsSatake.additive_externalProduct_flip_obj`: it is additive in the first variable.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The external product is the tensor product of the inverse images along the projections. -/
theorem externalProduct_eq :
    externalProduct X Y = Functor.curry.obj
      ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.prod
        (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves ⋙ tensorModules (X ⨯ Y)) :=
  rfl

section Composite

variable {A A' B D E : Type*} [Category A] [Category A'] [Category B] [Category D] [Category E]
  [Preadditive A] [Preadditive A'] [Preadditive D] [Preadditive E] (I : A ⥤ A') [I.Additive]
  (P : A' × A' ⥤ B) (V : B ⥤ D) (S : D ⥤ E) [S.Additive]

/-- A functor of pairs that is additive in the first argument stays so between additive functors. -/
theorem prod_comp_map_add_left {x x' y y' : A} (f f' : x ⟶ x') (g : y ⟶ y')
    (h : ∀ {a a' b b' : A'} (φ φ' : a ⟶ a') (ψ : b ⟶ b'),
      V.map (P.map ((φ + φ', ψ) : (a, b) ⟶ (a', b'))) =
        V.map (P.map ((φ, ψ) : (a, b) ⟶ (a', b'))) + V.map (P.map ((φ', ψ) : (a, b) ⟶ (a', b')))) :
    (I.prod I ⋙ P ⋙ V ⋙ S).map ((f + f', g) : (x, y) ⟶ (x', y')) =
      (I.prod I ⋙ P ⋙ V ⋙ S).map ((f, g) : (x, y) ⟶ (x', y')) +
        (I.prod I ⋙ P ⋙ V ⋙ S).map ((f', g) : (x, y) ⟶ (x', y')) := by
  simp only [Functor.comp_map, Functor.prod_map, I.map_add, h, S.map_add]

/-- A functor of pairs that is additive in the second argument stays so between additive
functors. -/
theorem prod_comp_map_add_right {x x' y y' : A} (f : x ⟶ x') (g g' : y ⟶ y')
    (h : ∀ {a a' b b' : A'} (φ : a ⟶ a') (ψ ψ' : b ⟶ b'),
      V.map (P.map ((φ, ψ + ψ') : (a, b) ⟶ (a', b'))) =
        V.map (P.map ((φ, ψ) : (a, b) ⟶ (a', b'))) + V.map (P.map ((φ, ψ') : (a, b) ⟶ (a', b')))) :
    (I.prod I ⋙ P ⋙ V ⋙ S).map ((f, g + g') : (x, y) ⟶ (x', y')) =
      (I.prod I ⋙ P ⋙ V ⋙ S).map ((f, g) : (x, y) ⟶ (x', y')) +
        (I.prod I ⋙ P ⋙ V ⋙ S).map ((f, g') : (x, y) ⟶ (x', y')) := by
  simp only [Functor.comp_map, Functor.prod_map, I.map_add, h, S.map_add]

end Composite

section Tensor

variable {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
variable
  (E : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ×
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ)
  (S : SheafOfModules.{u} (biOperatorSheaf X) ⥤ SheafOfModules.{u} (differentialOperatorSheaf X))
  [S.Additive]

/-- A tensor product of modules made from one of complexes is additive in the first argument if that
one is so in degree zero. -/
theorem single_prod_comp_map_add_left (f f' : M ⟶ M') (g : N ⟶ N')
    (h : ∀ {K K' L L' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
      (φ φ' : K ⟶ K') (ψ : L ⟶ L'),
      (E.map ((φ + φ', ψ) : (K, L) ⟶ (K', L'))).f 0 =
        (E.map ((φ, ψ) : (K, L) ⟶ (K', L'))).f 0 + (E.map ((φ', ψ) : (K, L) ⟶ (K', L'))).f 0) :
    ((single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ E ⋙
        HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ S).map ((f + f', g) : (M, N) ⟶ (M', N')) =
      ((single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ E ⋙
          HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ S).map ((f, g) : (M, N) ⟶ (M', N')) +
        ((single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ E ⋙
          HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ S).map ((f', g) : (M, N) ⟶ (M', N')) :=
  prod_comp_map_add_left _ E (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0) S f f' g h

/-- A tensor product of modules made from one of complexes is additive in the second argument if
that one is so in degree zero. -/
theorem single_prod_comp_map_add_right (f : M ⟶ M') (g g' : N ⟶ N')
    (h : ∀ {K K' L L' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
      (φ : K ⟶ K') (ψ ψ' : L ⟶ L'),
      (E.map ((φ, ψ + ψ') : (K, L) ⟶ (K', L'))).f 0 =
        (E.map ((φ, ψ) : (K, L) ⟶ (K', L'))).f 0 + (E.map ((φ, ψ') : (K, L) ⟶ (K', L'))).f 0) :
    ((single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ E ⋙
        HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ S).map ((f, g + g') : (M, N) ⟶ (M', N')) =
      ((single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ E ⋙
          HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ S).map ((f, g) : (M, N) ⟶ (M', N')) +
        ((single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ E ⋙
          HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ S).map ((f, g') : (M, N) ⟶ (M', N')) :=
  prod_comp_map_add_right _ E (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0) S f g g' h

/-- The tensor product of modules is made from that of complexes. -/
theorem tensorModules_eq :
    tensorModules X = (single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙
      externalTensor X ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙
        (bidifferentialBimodule X).sheafTensorOnSheaves :=
  rfl

/-- The tensor product over the functions is additive in the first argument. -/
theorem tensorModules_map_add_left (f f' : M ⟶ M') (g : N ⟶ N') :
    (tensorModules X).map ((f + f', g) : (M, N) ⟶ (M', N')) =
      (tensorModules X).map ((f, g) : (M, N) ⟶ (M', N')) +
        (tensorModules X).map ((f', g) : (M, N) ⟶ (M', N')) := by
  rw [tensorModules_eq]
  exact single_prod_comp_map_add_left _ _ f f' g fun φ φ' ψ =>
    externalTensor_map_f_add_left φ φ' ψ 0

/-- The tensor product over the functions is additive in the second argument. -/
theorem tensorModules_map_add_right (f : M ⟶ M') (g g' : N ⟶ N') :
    (tensorModules X).map ((f, g + g') : (M, N) ⟶ (M', N')) =
      (tensorModules X).map ((f, g) : (M, N) ⟶ (M', N')) +
        (tensorModules X).map ((f, g') : (M, N) ⟶ (M', N')) := by
  rw [tensorModules_eq]
  exact single_prod_comp_map_add_right _ _ f g g' fun φ ψ ψ' =>
    externalTensor_map_f_add_right φ ψ ψ' 0

end Tensor

section Generic

variable {A B A' B' D : Type*} [Category A] [Category B] [Category A'] [Category B'] [Category D]
  [Preadditive A] [Preadditive B] [Preadditive A'] [Preadditive B'] [Preadditive D]
  (F : A ⥤ A') (G : B ⥤ B') (T : A' × B' ⥤ D)

omit [Preadditive A] [Preadditive A'] in
/-- A functor in two variables that is additive in the second gives additive functors in the
second variable. -/
theorem additive_curry_obj [G.Additive] (a : A)
    (h : ∀ (x : A') {y y' : B'} (g g' : y ⟶ y'),
      T.map ((𝟙 x, g + g') : (x, y) ⟶ (x, y')) =
        T.map ((𝟙 x, g) : (x, y) ⟶ (x, y')) + T.map ((𝟙 x, g') : (x, y) ⟶ (x, y'))) :
    ((Functor.curry.obj (F.prod G ⋙ T)).obj a).Additive where
  map_add {b b' g g'} := by
    simp only [Functor.curry_obj_obj_map, Functor.comp_map, Functor.prod_map, G.map_add, F.map_id]
    exact h _ _ _

omit [Preadditive B] [Preadditive B'] in
/-- A functor in two variables that is additive in the first gives additive functors in the
first variable. -/
theorem additive_curry_flip_obj [F.Additive] (b : B)
    (h : ∀ (x : B') {y y' : A'} (f f' : y ⟶ y'),
      T.map ((f + f', 𝟙 x) : (y, x) ⟶ (y', x)) =
        T.map ((f, 𝟙 x) : (y, x) ⟶ (y', x)) + T.map ((f', 𝟙 x) : (y, x) ⟶ (y', x))) :
    ((Functor.curry.obj (F.prod G ⋙ T)).flip.obj b).Additive where
  map_add {a a' f f'} := by
    simp only [Functor.flip_obj_map, Functor.curry_obj_map_app, Functor.comp_map, Functor.prod_map,
      F.map_add, G.map_id]
    exact h _ _ _

end Generic

section Product

variable (T : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)) ×
  SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)) ⥤
  SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))

/-- The external product made with a tensor product that is additive in the second argument is
additive in the second variable. -/
theorem additive_obj_of_map_add (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (h : ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))) {B B'} (g g' : B ⟶ B'),
      T.map ((𝟙 A, g + g') : (A, B) ⟶ (A, B')) =
        T.map ((𝟙 A, g) : (A, B) ⟶ (A, B')) + T.map ((𝟙 A, g') : (A, B) ⟶ (A, B'))) :
    ((Functor.curry.obj ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.prod
      (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves ⋙ T)).obj M).Additive :=
  additive_curry_obj (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves
    (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves T M h

/-- The external product made with a tensor product that is additive in the first argument is
additive in the first variable. -/
theorem additive_flip_obj_of_map_add (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (h : ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))) {B B'} (g g' : B ⟶ B'),
      T.map ((g + g', 𝟙 A) : (B, A) ⟶ (B', A)) =
        T.map ((g, 𝟙 A) : (B, A) ⟶ (B', A)) + T.map ((g', 𝟙 A) : (B, A) ⟶ (B', A))) :
    ((Functor.curry.obj ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.prod
      (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves ⋙ T)).flip.obj N).Additive :=
  additive_curry_flip_obj (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves
    (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves T N h

end Product

/-- The external product is additive in the second variable. -/
theorem additive_externalProduct_obj (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((externalProduct X Y).obj M).Additive := by
  rw [externalProduct_eq]
  exact additive_obj_of_map_add _ M fun A {_ _} g g' => tensorModules_map_add_right (𝟙 A) g g'

/-- The external product is additive in the first variable. -/
theorem additive_externalProduct_flip_obj (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).flip.obj N).Additive := by
  rw [externalProduct_eq]
  exact additive_flip_obj_of_map_add _ N fun A {_ _} g g' => tensorModules_map_add_left g g' (𝟙 A)

end LanglandsSatake

end
