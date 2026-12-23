/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtExternalProduct
import Canon.Lemmas.Homology.TriangulatedSums
import Canon.Lemmas.LanglandsStatement.NaturalDuality
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The Künneth formula as a sum over a basis

Let `B` be an exact bifunctor and `e` a basis of the extensions of `W` by itself. By the Künneth
formula every extension of `B(W, X)` by `B(W, M)` is a sum of composites of basis elements with
extensions of `X` by `M`, in one way. This is put as a bijection on maps in the derived category,
in a form that passes to complexes `M`.

## Main definitions

* `ExtExternal.basisClass`: the maps given by a basis.

## Main results

* `ExtExternal.bijective_sumMap_basisClass`
-/

universe w₁ w₂ w₃ d₂ d₃ t v₁ v₂ v₃ u₁ u₂ u₃ s

open CategoryTheory Limits Abelian Pretriangulated
open DerivedCategory (singleFunctor)
open LanglandsStatement (subsingleton_hom_shift_of_neg)
open scoped DirectSum TensorProduct

noncomputable section

namespace CategoryTheory.ShiftedHom

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] {D : Type u₂} [Category.{v₂} D]
  [HasShift D ℤ] {X M : C} {p q n : ℤ}

/-- A map of degree `q` as a map between shifts. -/
def ofShift (y : ShiftedHom X M q) (h : q + p = n) : X⟦p⟧ ⟶ M⟦n⟧ :=
  ShiftedHom.comp (𝟙 (X⟦p⟧)) y h

/-- All maps between shifts are of this kind. -/
theorem bijective_ofShift (h : q + p = n) :
    Function.Bijective fun y : ShiftedHom X M q => ofShift y h := by
  have h₁ : (fun y : ShiftedHom X M q => ofShift y h) = fun y =>
      y⟦p⟧' ≫ (shiftFunctorAdd' C q p n h).inv.app M := funext fun y => by
    simp [ofShift, ShiftedHom.comp]
  rw [h₁]
  have h₂ : Function.Bijective fun y : X ⟶ M⟦q⟧ => (shiftFunctor C p).map y :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C p)).homEquiv.bijective
  exact (((shiftFunctorAdd' C q p n h).symm.app M).homToEquiv (Z := X⟦p⟧)).bijective.comp h₂

/-- Maps between shifts followed by a map. -/
theorem ofShift_comp {N : C} (y : ShiftedHom X M q) (h : q + p = n) (g : M ⟶ N) :
    ofShift y h ≫ g⟦n⟧' = ofShift (y ≫ g⟦q⟧' ) h := by
  simp only [ofShift, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← (shiftFunctorAdd' C q p n h).inv.naturality]
  rfl

/-- A functor that commutes with shifts on a map between shifts. -/
theorem comp_map_ofShift (F : C ⥤ D) [F.CommShift ℤ] {A : D} (e : ShiftedHom A (F.obj X) p)
    (y : ShiftedHom X M q) (h : q + p = n) :
    (e ≫ (F.commShiftIso p).inv.app X) ≫ F.map (ofShift y h) ≫ (F.commShiftIso n).hom.app M =
      e.comp (y.map F) h := by
  have := map_comp (𝟙 (X⟦p⟧) : ShiftedHom (X⟦p⟧) X p) y h F
  change (e ≫ (F.commShiftIso p).inv.app X) ≫ ShiftedHom.map (ShiftedHom.comp (𝟙 (X⟦p⟧)) y h) F = _
  rw [this]
  simp [ShiftedHom.comp, ShiftedHom.map]

end CategoryTheory.ShiftedHom

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  [HasDerivedCategory.{d₂} C₂] [HasDerivedCategory.{d₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {W : C₁} {X : C₂}

/-- A class `c` of the first factor as a map out of the external product. -/
def firstClass (X : C₂) {p : ℕ} (c : Ext.{w₁} W W p) :
    (singleFunctor D 0).obj ((B.obj W).obj X) ⟶
      (B.obj W).mapDerivedCategory.obj (((singleFunctor C₂ 0).obj X)⟦(p : ℤ)⟧) :=
  ((c.mapExactFunctor (B.flip.obj X)).hom ≫
    ((((B.obj W).mapDerivedCategorySingleFunctor 0).inv.app X)⟦(p : ℤ)⟧' )) ≫
      ((B.obj W).mapDerivedCategory.commShiftIso (p : ℤ)).inv.app _

/-- The composite of a class of the first factor with one of the second is the external product. -/
theorem firstClass_comp {M : C₂} {p q n : ℕ} (h : p + q = n) (c : Ext.{w₁} W W p)
    (a : Ext.{w₂} X M q) :
    firstClass B X c ≫ (B.obj W).mapDerivedCategory.map
        (ShiftedHom.ofShift a.hom (show (q : ℤ) + p = n by omega)) ≫
      ((B.obj W).mapDerivedCategory.commShiftIso (n : ℤ)).hom.app _ ≫
        (((B.obj W).mapDerivedCategorySingleFunctor 0).hom.app M)⟦(n : ℤ)⟧' =
      (pairing (k := k) B h c a).hom := by
  rw [← Category.assoc, ← Category.assoc, Category.assoc (firstClass B X c)]
  have := ShiftedHom.comp_map_ofShift (B.obj W).mapDerivedCategory
    ((c.mapExactFunctor (B.flip.obj X)).hom ≫
    ((((B.obj W).mapDerivedCategorySingleFunctor 0).inv.app X)⟦(p : ℤ)⟧' )) a.hom
    (show (q : ℤ) + p = n by omega)
  rw [firstClass, this, pairing_apply, Ext.comp_hom, Ext.mapExactFunctor_hom (B.obj W) a]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← (shiftFunctorAdd' (DerivedCategory D) (q : ℤ) p n (by omega)).inv.naturality]
  rfl

variable {ι : ℕ → Type s} [∀ p, DecidableEq (ι p)] (e : ∀ p, Module.Basis (ι p) k (Ext.{w₁} W W p))

/-- The maps given by a basis of the classes of the first factor. -/
abbrev basisClass (X : C₂) (b : Σ p, ι p) :
    (singleFunctor D 0).obj ((B.obj W).obj X) ⟶ (B.obj W).mapDerivedCategory.obj
      (((singleFunctor C₂ 0).obj X)⟦(b.1 : ℤ)⟧) :=
  firstClass B X (e b.1 b.2)

/-- A class of the second factor as a map between shifts. -/
def shiftClass (X M : C₂) {p q n : ℕ} (h : p + q = n) : Ext.{w₂} X M q →+
    (((singleFunctor C₂ 0).obj X)⟦(p : ℤ)⟧ ⟶
      ((singleFunctor C₂ 0).obj M)⟦(n : ℤ)⟧) where
  toFun a := ShiftedHom.ofShift a.hom (show (q : ℤ) + p = n by omega)
  map_zero' := by simp [ShiftedHom.ofShift]
  map_add' a b := by simp [ShiftedHom.ofShift]

/-- All maps between these shifts come from classes. -/
theorem bijective_shiftClass (X M : C₂) {p q n : ℕ} (h : p + q = n) :
    Function.Bijective (shiftClass X M h) :=
  (ShiftedHom.bijective_ofShift (show (q : ℤ) + p = n by omega)).comp Ext.homEquiv.bijective

/-- **The Künneth formula as a sum over a basis** of the classes of the first factor. -/
theorem bijective_sumMap_basisClass {M : C₂}
    (hM : ∀ n, Function.Bijective (product (k := k) B W X M W n)) (n : ℤ) :
    Function.Bijective (sumMap (B.obj W).mapDerivedCategory (basisClass B e X)
      (((singleFunctor C₂ 0).obj M)⟦n⟧)) := by
  let I := ((B.obj W).mapDerivedCategory.commShiftIso n).app
    ((singleFunctor C₂ 0).obj M) ≪≫
      (shiftFunctor _ n).mapIso (((B.obj W).mapDerivedCategorySingleFunctor 0).app M)
  rcases lt_or_ge n 0 with hn | hn
  · have h₁ : Subsingleton ((singleFunctor D 0).obj ((B.obj W).obj X) ⟶
        (B.obj W).mapDerivedCategory.obj (((singleFunctor C₂ 0).obj M)⟦n⟧)) := by
      have : Subsingleton ((singleFunctor D 0).obj ((B.obj W).obj X) ⟶
          (shiftFunctor (DerivedCategory D) n).obj
            ((B.obj W ⋙ singleFunctor D 0).obj M)) :=
        subsingleton_hom_shift_of_neg ((B.obj W).obj X) ((B.obj W).obj M) hn
      exact I.homToEquiv.subsingleton
    have h₂ (b : Σ p, ι p) : Subsingleton (((singleFunctor C₂ 0).obj X)⟦(b.1 : ℤ)⟧ ⟶
        ((singleFunctor C₂ 0).obj M)⟦n⟧) := by
      have := subsingleton_hom_shift_of_neg X M (a := n - b.1) (by omega)
      exact (ShiftedHom.bijective_ofShift (sub_add_cancel n (b.1 : ℤ))).2.subsingleton
    exact ⟨fun x y _ => DFinsupp.ext fun b => Subsingleton.elim _ _, fun y =>
      ⟨0, Subsingleton.elim _ _⟩⟩
  lift n to ℕ using hn
  let S := sumMap (B.obj W).mapDerivedCategory (basisClass B e X)
    (((singleFunctor C₂ 0).obj M)⟦(n : ℤ)⟧)
  let T : Total (k := k) W X M W n →+ ⨁ b : Σ p, ι p,
      (((singleFunctor C₂ 0).obj X)⟦(b.1 : ℤ)⟧ ⟶
        ((singleFunctor C₂ 0).obj M)⟦(n : ℤ)⟧) :=
    DirectSum.toAddMonoid fun pq => (Finsupp.liftAddHom fun i =>
      (DirectSum.of (fun b : Σ p, ι p => ((singleFunctor C₂ 0).obj X)⟦(b.1 : ℤ)⟧ ⟶
        ((singleFunctor C₂ 0).obj M)⟦(n : ℤ)⟧) ⟨pq.1.1, i⟩).comp
          (shiftClass X M pq.2)).comp
        (TensorProduct.equivFinsuppOfBasisLeft (e pq.1.1)).toLinearMap.toAddMonoidHom
  have hT (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) (i : ι pq.1.1) (a : Ext.{w₂} X M pq.1.2) :
      T (DirectSum.of _ pq (e pq.1.1 i ⊗ₜ a)) =
        DirectSum.of _ ⟨pq.1.1, i⟩ (shiftClass X M pq.2 a) := by
    have : TensorProduct.equivFinsuppOfBasisLeft (e pq.1.1) (e pq.1.1 i ⊗ₜ a) =
        Finsupp.single i a := by
      simp [Finsupp.mapRange_single]
    rw [DirectSum.toAddMonoid_of]
    exact (congrArg _ this).trans (Finsupp.liftAddHom_apply_single _ _ _)
  have h₁ (t) : S (T t) ≫ I.hom = (product (k := k) B W X M W n t).hom := by
    induction t using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Preadditive.add_comp, hx, hy, Ext.add_hom]
    | of pq z =>
      obtain ⟨f, rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft (e pq.1.1)).symm.surjective z
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, Preadditive.add_comp, hf, hg, Ext.add_hom]
      | single i a =>
        rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_single_index (by simp),
          hT]
        have h := sumMap_lof (B.obj W).mapDerivedCategory (basisClass B e X)
          (M := ((singleFunctor C₂ 0).obj M)⟦(n : ℤ)⟧) ⟨pq.1.1, i⟩
          (shiftClass X M pq.2 a)
        rw [DirectSum.lof_eq_of] at h
        refine (congrArg (· ≫ I.hom) h).trans ?_
        rw [← DirectSum.lof_eq_of k, product_lof]
        exact (Category.assoc _ _ _).trans (firstClass_comp (k := k) B pq.2 (e pq.1.1 i) a)
  have h₂ : Function.Surjective T := fun x => by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | of b m =>
      obtain ⟨p, i⟩ := b
      rcases le_or_gt p n with hp | hp
      · obtain ⟨a, rfl⟩ := (bijective_shiftClass X M (Nat.add_sub_cancel' hp)).2 m
        exact ⟨_, hT ⟨(p, n - p), Nat.add_sub_cancel' hp⟩ i a⟩
      · have := subsingleton_hom_shift_of_neg X M (a := n - p) (by omega)
        have := (ShiftedHom.bijective_ofShift (X := (singleFunctor C₂ 0).obj X)
          (M := (singleFunctor C₂ 0).obj M)
          (sub_add_cancel (n : ℤ) p)).2.subsingleton
        exact ⟨0, (map_zero _).trans ((congrArg _ (Subsingleton.elim m 0)).trans (map_zero _)).symm⟩
  refine ⟨(injective_iff_map_eq_zero S).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨t, rfl⟩ := h₂ x
    have : product (k := k) B W X M W n t = 0 := Ext.ext ((h₁ t).symm.trans (by simp [hx]))
    rw [(injective_iff_map_eq_zero _).1 (hM n).1 t this, map_zero]
  · obtain ⟨c, hc⟩ := Ext.homEquiv.surjective (y ≫ I.hom)
    obtain ⟨t, rfl⟩ := (hM n).2 c
    exact ⟨T t, (cancel_mono I.hom).1 ((h₁ t).trans hc)⟩

end ExtExternal

end
