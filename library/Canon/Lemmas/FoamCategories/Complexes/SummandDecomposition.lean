/-
Splittings of isomorphic complexes and of composites along a bifunctor.
-/
import Canon.Lemmas.MatrixFactorization.Splitting
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.TotalComplexShift
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Splittings of composites

A splitting of a cochain complex (`MatrixFactorization.Splitting`) passes to isomorphic complexes,
and two of them split the composite along an additive bifunctor into pairs of summands, with the
Koszul sign on the second matrix.

## Main definitions

* `MatrixFactorization.Splitting.ofComplexIso`: the splitting of an isomorphic complex.
* `MatrixFactorization.Splitting.prod`: the splitting of a composite.

## Main results

* `MatrixFactorization.Splitting.mat_prod`: the matrix of a composite.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

universe v u v' u' v'' u''

namespace MatrixFactorization.Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] {K : CochainComplex C ℤ} {S : Type}
  [Fintype S] (A : Splitting K S)

/-- The summands of an isomorphic complex. -/
def ofComplexIso {L : CochainComplex C ℤ} (e : K ≅ L) : Splitting L S where
  obj := A.obj
  deg := A.deg
  ι n s := A.ι n s ≫ e.hom.f n
  π n s := e.inv.f n ≫ A.π n s
  ι_π_self s := by
    rw [Category.assoc, ← Category.assoc (e.hom.f _), ← comp_f, e.hom_inv_id, id_f,
      Category.id_comp, A.ι_π_self]
  ι_π_of_ne n s t h := by
    rw [Category.assoc, ← Category.assoc (e.hom.f _), ← comp_f, e.hom_inv_id, id_f,
      Category.id_comp, A.ι_π_of_ne n s t h]
  ι_eq_zero n s h := by rw [A.ι_eq_zero n s h, zero_comp]
  π_eq_zero n s h := by rw [A.π_eq_zero n s h, comp_zero]
  sum_π_ι n := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [A.sum_π_ι, Category.comp_id, ← comp_f, e.inv_hom_id, id_f]

/-! ### Composites -/

variable {C₁ : Type u} [Category.{v} C₁] [Preadditive C₁] {C₂ : Type u'} [Category.{v'} C₂]
  [Preadditive C₂] {D : Type u''} [Category.{v''} D] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  {K : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ}
  [HasMapBifunctor K L F (ComplexShape.up ℤ)]
  {S T : Type} [Fintype S] [Fintype T]

/-- The composite of two morphisms, one in each variable. -/
def tensorHom {X X' : C₁} {Y Y' : C₂} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.obj X).obj Y ⟶ (F.obj X').obj Y' :=
  (F.map f).app Y ≫ (F.obj X').map g

omit [Preadditive C₁] [Preadditive C₂] [Preadditive D] [F.Additive] [∀ X, (F.obj X).Additive] in
/-- Interchange. -/
theorem tensorHom_comp {X X' X'' : C₁} {Y Y' Y'' : C₂} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorHom F f g ≫ tensorHom F f' g' = tensorHom F (f ≫ f') (g ≫ g') := by
  simp [tensorHom]

omit [Preadditive C₂] [∀ X, (F.obj X).Additive] in
/-- A composite with zero in the first variable. -/
theorem tensorHom_zero_left {X X' : C₁} {Y Y' : C₂} (g : Y ⟶ Y') :
    tensorHom F (0 : X ⟶ X') g = 0 := by
  simp [tensorHom, F.map_zero]

omit [Preadditive C₁] [F.Additive] in
/-- A composite with zero in the second variable. -/
theorem tensorHom_zero_right {X X' : C₁} {Y Y' : C₂} (f : X ⟶ X') :
    tensorHom F f (0 : Y ⟶ Y') = 0 := by
  simp [tensorHom]

variable (A : Splitting K S) (B : Splitting L T)

omit [HasMapBifunctor K L F (ComplexShape.up ℤ)] in
/-- The term of a degree of the first factor and one of the second is made of their pairs. -/
theorem sum_tensorHom (i j : ℤ) :
    ∑ x : S × T, tensorHom F (A.π i x.1) (B.π j x.2) ≫
        tensorHom F (A.ι i x.1) (B.ι j x.2) = 𝟙 ((F.obj (K.X i)).obj (L.X j)) := by
  simp only [tensorHom_comp]
  simp only [tensorHom]
  rw [Fintype.sum_prod_type]
  simp only [← Preadditive.comp_sum, ← Functor.map_sum, B.sum_π_ι, CategoryTheory.Functor.map_id,
    Category.comp_id, ← NatTrans.app_sum, A.sum_π_ι, NatTrans.id_app]

/-- The splitting of a composite into pairs. -/
def prod : Splitting (mapBifunctor K L F (ComplexShape.up ℤ)) (S × T) where
  obj x := (F.obj (A.obj x.1)).obj (B.obj x.2)
  deg x := A.deg x.1 + B.deg x.2
  ι n x := tensorHom F (A.ι (A.deg x.1) x.1) (B.ι (B.deg x.2) x.2) ≫
    ιMapBifunctorOrZero K L F (ComplexShape.up ℤ) (A.deg x.1) (B.deg x.2) n
  π n x := mapBifunctorDesc fun i j _ => tensorHom F (A.π i x.1) (B.π j x.2)
  ι_π_self x := by
    rw [ιMapBifunctorOrZero_eq K L F (ComplexShape.up ℤ) (A.deg x.1) (B.deg x.2)
      (A.deg x.1 + B.deg x.2) rfl, Category.assoc, ι_mapBifunctorDesc,
      tensorHom_comp, A.ι_π_self, B.ι_π_self]
    simp [tensorHom]
  ι_π_of_ne n x y h := by
    by_cases hn : A.deg x.1 + B.deg x.2 = n
    · rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (h := hn), Category.assoc, ι_mapBifunctorDesc,
        tensorHom_comp]
      by_cases h₁ : x.1 = y.1
      · rw [B.ι_π_of_ne _ _ _ fun e => h (Prod.ext h₁ e), tensorHom_zero_right]
      · rw [A.ι_π_of_ne _ _ _ h₁, tensorHom_zero_left]
    · rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ hn, comp_zero, zero_comp]
  ι_eq_zero n x h := by
    rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ (Ne.symm h), comp_zero]
  π_eq_zero n x h := by
    refine mapBifunctor.hom_ext fun i j hij => ?_
    rw [ι_mapBifunctorDesc, comp_zero]
    by_cases h₁ : i = A.deg x.1
    · have h₂ : j ≠ B.deg x.2 := fun e => h (by rw [← hij, h₁, e]; rfl)
      rw [B.π_eq_zero _ _ h₂, tensorHom_zero_right]
    · rw [A.π_eq_zero _ _ h₁, tensorHom_zero_left]
  sum_π_ι n := by
    refine mapBifunctor.hom_ext fun i j hij => ?_
    have key : ∀ x : S × T, tensorHom F (A.π i x.1) (B.π j x.2) ≫
        (tensorHom F (A.ι (A.deg x.1) x.1) (B.ι (B.deg x.2) x.2) ≫
          ιMapBifunctorOrZero K L F (ComplexShape.up ℤ) (A.deg x.1) (B.deg x.2) n) =
        (tensorHom F (A.π i x.1) (B.π j x.2) ≫ tensorHom F (A.ι i x.1) (B.ι j x.2)) ≫
          ιMapBifunctor K L F (ComplexShape.up ℤ) i j n hij := by
      intro x
      by_cases h₁ : i = A.deg x.1
      · by_cases h₂ : j = B.deg x.2
        · subst h₁ h₂
          rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ hij, Category.assoc]
        · rw [B.π_eq_zero _ _ h₂, tensorHom_zero_right, zero_comp, zero_comp, zero_comp]
      · rw [A.π_eq_zero _ _ h₁, tensorHom_zero_left, zero_comp, zero_comp, zero_comp]
    simp only [Preadditive.comp_sum, ι_mapBifunctorDesc_assoc, key, Category.comp_id,
      ← Preadditive.sum_comp, sum_tensorHom, Category.id_comp]

/-- A summand of the inclusion against one projection. -/
theorem orZero_π (x : S × T) (i j n : ℤ) (h : i + j = n) :
    ιMapBifunctorOrZero K L F (ComplexShape.up ℤ) i j n ≫ (A.prod F B).π n x =
      tensorHom F (A.π i x.1) (B.π j x.2) := by
  rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (h := h)]
  exact ι_mapBifunctorDesc (fun i j _ => tensorHom F (A.π i x.1) (B.π j x.2)) i j h

/-- **The matrix of a composite.** -/
theorem mat_prod (x y : S × T) :
    (A.prod F B).mat x y = tensorHom F (A.mat x.1 y.1) (B.delta x.2 y.2) +
      (A.deg x.1).negOnePow • tensorHom F (A.delta x.1 y.1) (B.mat x.2 y.2) := by
  have hd : ιMapBifunctor K L F (ComplexShape.up ℤ) (A.deg x.1) (B.deg x.2)
      (A.deg x.1 + B.deg x.2) rfl ≫
      (mapBifunctor K L F (ComplexShape.up ℤ)).d (A.deg x.1 + B.deg x.2)
        (A.deg x.1 + B.deg x.2 + 1) ≫ (A.prod F B).π (A.deg x.1 + B.deg x.2 + 1) y =
      tensorHom F (K.d (A.deg x.1) (A.deg x.1 + 1) ≫ A.π (A.deg x.1 + 1) y.1)
          (B.π (B.deg x.2) y.2) +
        (A.deg x.1).negOnePow • tensorHom F (A.π (A.deg x.1) y.1)
          (L.d (B.deg x.2) (B.deg x.2 + 1) ≫ B.π (B.deg x.2 + 1) y.2) := by
    rw [mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
      mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc,
      mapBifunctor.d₁_eq' K L F (ComplexShape.up ℤ) (rfl : A.deg x.1 + 1 = A.deg x.1 + 1),
      mapBifunctor.d₂_eq' K L F (ComplexShape.up ℤ) _ (rfl : B.deg x.2 + 1 = B.deg x.2 + 1),
      Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
      orZero_π F A B _ _ _ _ (by omega), orZero_π F A B _ _ _ _ (by omega)]
    congr 1
    · rw [show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (A.deg x.1, B.deg x.2) = 1 from rfl, one_smul]
      simp [tensorHom]
      rfl
    · rw [show ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (A.deg x.1, B.deg x.2) = (A.deg x.1).negOnePow from rfl, tensorHom, tensorHom]
      congr 1
      exact (NatTrans.naturality_assoc (F.map (A.π (A.deg x.1) y.1)) _ _).trans
        (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)
  show (tensorHom F (A.ι _ x.1) (B.ι _ x.2) ≫
    ιMapBifunctorOrZero K L F (ComplexShape.up ℤ) _ _ (A.deg x.1 + B.deg x.2)) ≫ _ = _
  rw [ιMapBifunctorOrZero_eq K L F (ComplexShape.up ℤ) (A.deg x.1) (B.deg x.2)
    (A.deg x.1 + B.deg x.2) rfl]
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hd)).trans ?_
  exact (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ HAdd.hAdd
    (tensorHom_comp F _ _ _ _) ((Linear.comp_units_smul _ _ _).trans
      (congrArg (HSMul.hSMul _) (tensorHom_comp F _ _ _ _))))

end MatrixFactorization.Splitting
