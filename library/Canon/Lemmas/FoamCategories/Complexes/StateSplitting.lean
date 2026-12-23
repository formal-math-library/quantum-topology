/-
Splittings into terms, of opposite complexes and of complexes of modules.
-/
import Canon.FoamCategories.ComplexComposite
import Canon.CategoryTheory.Bicategory.LocalIdempotentCompletion
import Canon.Lemmas.FoamCategories.Complexes.SummandDecomposition
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Complexes split over states

A complex whose terms vanish outside the degrees of finitely many states, one in each degree, is
split into those terms.  Splittings pass to horizontal composites and to opposite complexes, and
a splitting of a complex of modules identifies a term with the product of its summands.

* `MatrixFactorization.Splitting.ofIsZero`: the splitting into terms.
* `FoamCat.hcompSplitting`: the splitting of a composite.
* `MatrixFactorization.Splitting.op`: the splitting of the opposite complex.
* `MatrixFactorization.Splitting.piEquiv`: a term as a product.
-/

open CategoryTheory Limits

noncomputable section

universe w v u

namespace MatrixFactorization.Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] {K : CochainComplex C ℤ} {T : Type}
  [Fintype T]

/-- A complex that vanishes outside the degrees of states, one state in each of them, is split
into its terms. -/
def ofIsZero (K : CochainComplex C ℤ) (deg : T → ℤ) (hdeg : Function.Injective deg)
    (hK : ∀ p, p ∉ Set.range deg → IsZero (K.X p)) : Splitting K T where
  obj t := K.X (deg t)
  deg := deg
  ι k t := if h : deg t = k then eqToHom (congrArg K.X h) else 0
  π k t := if h : k = deg t then eqToHom (congrArg K.X h) else 0
  ι_π_self t := by simp
  ι_π_of_ne k t t' h := by
    by_cases h₁ : deg t = k
    · rw [dif_neg fun h₂ => h (hdeg (h₁.trans h₂)), comp_zero]
    · rw [dif_neg h₁, zero_comp]
  ι_eq_zero k t h := dif_neg (Ne.symm h)
  π_eq_zero k t h := dif_neg h
  sum_π_ι k := by
    by_cases hk : k ∈ Set.range deg
    · obtain ⟨t, rfl⟩ := hk
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht
        rw [dif_neg fun e => ht (hdeg e).symm, zero_comp]
      · simp
    · exact (hK k hk).eq_of_src _ _

/-- The matrix of the splitting into terms is the differential. -/
theorem mat_ofIsZero (deg : T → ℤ) (hdeg : Function.Injective deg)
    (hK : ∀ p, p ∉ Set.range deg → IsZero (K.X p)) (t t' : T) :
    (ofIsZero K deg hdeg hK).mat t t' = K.d (deg t) (deg t') := by
  have key : ∀ b (h : deg t + 1 = b),
      K.d (deg t) (deg t + 1) ≫ eqToHom (congrArg K.X h) = K.d (deg t) b := by
    rintro b rfl
    simp
  by_cases h : deg t + 1 = deg t'
  · show (if h : deg t = deg t then eqToHom _ else 0) ≫ _ ≫
      (if h : deg t + 1 = deg t' then eqToHom _ else 0) = _
    rw [dif_pos rfl, dif_pos h]
    exact (Category.id_comp _).trans (key _ h)
  · show (if h : deg t = deg t then eqToHom _ else 0) ≫ _ ≫
      (if h : deg t + 1 = deg t' then eqToHom _ else 0) = _
    rw [dif_neg h, comp_zero, comp_zero]
    exact (K.shape (deg t) (deg t') (by simpa using h)).symm

/-- The splitting with isomorphic summands. -/
def ofObjIso (A : Splitting K T) {O : T → C} (e : ∀ t, A.obj t ≅ O t) : Splitting K T where
  obj := O
  deg := A.deg
  ι k t := (e t).inv ≫ A.ι k t
  π k t := A.π k t ≫ (e t).hom
  ι_π_self t := by
    rw [Category.assoc, ← Category.assoc (A.ι _ t), A.ι_π_self, Category.id_comp, Iso.inv_hom_id]
  ι_π_of_ne k t t' h := by
    rw [Category.assoc, ← Category.assoc (A.ι _ t), A.ι_π_of_ne k t t' h, zero_comp, comp_zero]
  ι_eq_zero k t h := by rw [A.ι_eq_zero k t h, comp_zero]
  π_eq_zero k t h := by rw [A.π_eq_zero k t h, zero_comp]
  sum_π_ι k := by simp [A.sum_π_ι]

/-- The matrix with isomorphic summands. -/
theorem mat_ofObjIso (A : Splitting K T) {O : T → C} (e : ∀ t, A.obj t ≅ O t) (t t' : T) :
    (A.ofObjIso e).mat t t' = (e t).inv ≫ A.mat t t' ≫ (e t').hom := by
  simp [mat, ofObjIso]

/-- The splitting of the opposite complex: degrees are negated. -/
def op (A : Splitting K T) :
    Splitting ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K)) T where
  obj t := Opposite.op (A.obj t)
  deg t := -A.deg t
  ι k t := (A.π (-k) t).op
  π k t := (A.ι (-k) t).op
  ι_π_self t := by
    show (A.π _ t).op ≫ (A.ι _ t).op = _
    rw [← op_comp, A.ι_π_self' (neg_neg _), op_id]
  ι_π_of_ne k t t' h := by
    show (A.π _ t).op ≫ (A.ι _ t').op = _
    rw [← op_comp, A.ι_π_of_ne _ _ _ (Ne.symm h), op_zero]
  ι_eq_zero k t h := by
    show (A.π _ t).op = _
    exact (congrArg Quiver.Hom.op (A.π_eq_zero _ _ fun e => h (by omega))).trans (op_zero _ _)
  π_eq_zero k t h := by
    show (A.ι _ t).op = _
    exact (congrArg Quiver.Hom.op (A.ι_eq_zero _ _ fun e => h (by omega))).trans (op_zero _ _)
  sum_π_ι k := by
    show ∑ t, (A.ι (-k) t).op ≫ (A.π (-k) t).op = 𝟙 (Opposite.op (K.X (-k)))
    simp only [← op_comp]
    rw [← op_sum, A.sum_π_ι, op_id]

/-- **The matrix of the opposite complex** is the transpose. -/
theorem mat_op (A : Splitting K T) (t t' : T) : A.op.mat t t' = (A.mat t' t).op := by
  by_cases h : A.deg t = A.deg t' + 1
  · have key : ∀ a b, a = A.deg t' → b = a + 1 →
        A.ι a t' ≫ K.d a b ≫ A.π b t = A.mat t' t := by
      rintro a b rfl rfl
      rfl
    show (A.π _ t).op ≫ (K.d _ _).op ≫ (A.ι _ t').op = _
    rw [← op_comp, ← op_comp, Category.assoc]
    have hdeg : A.op.deg t = -A.deg t := rfl
    exact congrArg Quiver.Hom.op (key _ _ (show -(A.op.deg t + 1) = _ by omega)
      (show -A.op.deg t = -(A.op.deg t + 1) + 1 by omega))
  · rw [A.mat_eq_zero h, op_zero]
    refine A.op.mat_eq_zero fun e => h ?_
    have hdeg : A.op.deg t = -A.deg t := rfl
    have hdeg' : A.op.deg t' = -A.deg t' := rfl
    omega

/-- The matrix after reindexing. -/
theorem mat_reindex (A : Splitting K T) {T' : Type} [Fintype T'] (e : T ≃ T') (t t' : T') :
    (A.reindex e).mat t t' = A.mat (e.symm t) (e.symm t') :=
  rfl

section Composite

variable {C₁ : Type u} [Category.{v} C₁] [Preadditive C₁] {C₂ : Type u} [Category.{v} C₂]
  [Preadditive C₂] (F : C₁ ⥤ C₂ ⥤ C) [F.Additive] [∀ X, (F.obj X).Additive]
  {K₁ : CochainComplex C₁ ℤ} {K₂ : CochainComplex C₂ ℤ}
  [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)] {S : Type} [Fintype S]
  (A : Splitting K₁ S) (B : Splitting K₂ T)

/-- The comparison of two summands of a composite. -/
theorem delta_prod (x y : S × T) :
    (A.prod F B).delta x y = tensorHom F (A.delta x.1 y.1) (B.delta x.2 y.2) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (orZero_π F A B y _ _ _ rfl)).trans ?_)
  exact tensorHom_comp F _ _ _ _

end Composite

section Modules

variable {k : Type u} [Ring k] {M : CochainComplex (ModuleCat.{v} k) ℤ} (A : Splitting M T)
  {W : ℤ → T → Type w} [∀ i t, AddCommGroup (W i t)] [∀ i t, Module k (W i t)]
  (e : ∀ i t, A.deg t = i → (A.obj t ≃ₗ[k] W i t))
  (h₀ : ∀ i t, A.deg t ≠ i → Subsingleton (W i t))

/-- A term of a split complex of modules is the product of spaces that are the summands of its
degree and vanish at the others. -/
def piEquiv (i : ℤ) : M.X i ≃ₗ[k] ∀ t, W i t where
  toFun y t := if h : A.deg t = i then e i t h (A.π i t y) else 0
  map_add' y z := by
    funext t
    by_cases h : A.deg t = i <;> simp [h]
  map_smul' c y := by
    funext t
    by_cases h : A.deg t = i <;> simp [h]
  invFun f := ∑ t, if h : A.deg t = i then A.ι i t ((e i t h).symm (f t)) else 0
  left_inv y := by
    have hy := congrArg (fun φ => φ.hom y) (A.sum_π_ι i)
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at hy
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hy
    by_cases h : A.deg t = i
    · simp [h]
    · simp [h, A.π_eq_zero i t (Ne.symm h)]
  right_inv f := by
    funext t
    by_cases h : A.deg t = i
    · simp only [dif_pos h, map_sum]
      refine (Finset.sum_eq_single t (fun t' _ ht => ?_) (by simp)).trans ?_
      · by_cases h' : A.deg t' = i
        · have hz := congrArg (fun φ => φ.hom ((e i t' h').symm (f t')))
            (A.ι_π_of_ne i t' t ht)
          simp only [dif_pos h']
          exact (congrArg (e i t h) hz).trans (map_zero _)
        · simp [h']
      · have hz := congrArg (fun φ => φ.hom ((e i t h).symm (f t))) (A.ι_π_self' h.symm)
        simp only [dif_pos h]
        exact (congrArg (e i t h) hz).trans ((e i t h).apply_symm_apply _)
    · exact (h₀ i t h).elim _ _

/-- The component of a product at a summand of its degree. -/
theorem piEquiv_apply {i : ℤ} (y : M.X i) {t : T} (h : A.deg t = i) :
    A.piEquiv e h₀ i y t = e i t h (A.π i t y) :=
  dif_pos h

/-- **The differential between the products**, given by maps that are the matrix at summands of
neighbouring degrees. -/
theorem piEquiv_d (S : ∀ i t t', W i t →ₗ[k] W (i + 1) t')
    (hS : ∀ i t t' (h : A.deg t = i) (h' : A.deg t' = i + 1) (v : A.obj t),
      S i t t' (e i t h v) = e (i + 1) t' h' (A.mat t t' v))
    (i : ℤ) (y : M.X i) (t' : T) :
    A.piEquiv e h₀ (i + 1) (M.d i (i + 1) y) t' = ∑ t, S i t t' (A.piEquiv e h₀ i y t) := by
  by_cases h' : A.deg t' = i + 1
  · have hd := congrArg (fun φ => φ.hom y) (A.d_π i t')
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at hd
    rw [piEquiv_apply A e h₀ _ h']
    refine (congrArg (e (i + 1) t' h') hd).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : A.deg t = i
    · rw [piEquiv_apply A e h₀ _ h, hS i t t' h h']
      rfl
    · have := h₀ i t h
      rw [Subsingleton.elim (A.piEquiv e h₀ i y t) 0, map_zero, A.π_eq_zero i t (Ne.symm h)]
      simp
  · exact (h₀ (i + 1) t' h').elim _ _

end Modules

end MatrixFactorization.Splitting

namespace FoamCat

open Bicategory MatrixFactorization

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B}
  {K : BoundedHomComplex a b} {L : BoundedHomComplex b c} {S T : Type} [Fintype S] [Fintype T]

/-- The splitting of a horizontal composite into pairs. -/
def hcompSplitting (A : Splitting K.1 S) (A' : Splitting L.1 T) :
    Splitting (hcompComplex K L).1 (S × T) :=
  haveI := precomposing_additive a b c
  haveI : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  A.prod (precomposing a b c) A'

/-- **The matrix of a horizontal composite.** -/
theorem mat_hcompSplitting (A : Splitting K.1 S) (A' : Splitting L.1 T) (x y : S × T) :
    (hcompSplitting A A').mat x y = hcomp₂ (A.mat x.1 y.1) (A'.delta x.2 y.2) +
      (A.deg x.1).negOnePow • hcomp₂ (A.delta x.1 y.1) (A'.mat x.2 y.2) :=
  haveI := precomposing_additive a b c
  haveI : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  A.mat_prod (precomposing a b c) A' x y

/-- The comparison of two summands of a horizontal composite. -/
theorem delta_hcompSplitting (A : Splitting K.1 S) (A' : Splitting L.1 T) (x y : S × T) :
    (hcompSplitting A A').delta x y = hcomp₂ (A.delta x.1 y.1) (A'.delta x.2 y.2) :=
  haveI := precomposing_additive a b c
  haveI : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  A.delta_prod (precomposing a b c) A' x y

end FoamCat

end
