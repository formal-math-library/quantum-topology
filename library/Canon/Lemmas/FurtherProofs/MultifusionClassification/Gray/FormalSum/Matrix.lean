/-
Formal finite sums of the objects of a preadditive category.
-/
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Canon.CategoryTheory.Bicategory.Linear.Basic

/-!
# Formal finite sums of objects

The formal finite sums of the objects of a preadditive category, with matrices of morphisms, are
its completion by finite biproducts.

## Main definitions

* `FormalSum C`: the formal finite sums;
* `FormalSum.monomial`: matrices with one entry in each row and column.
-/

universe w v u

noncomputable section

open CategoryTheory Limits

namespace FurtherProofs.GrayCategories

/-- A formal finite sum of objects. -/
structure FormalSum (C : Type u) where
  /-- The number of summands. -/
  size : ℕ
  /-- The summands. -/
  term : Fin size → C

namespace FormalSum

variable {C : Type u}

/-- Formal sums are equal if their summands are. -/
theorem ext_term {X Y : FormalSum C} (h : X.size = Y.size)
    (h' : ∀ (i : Fin X.size) (i' : Fin Y.size), (i : ℕ) = i' → X.term i = Y.term i') : X = Y := by
  obtain ⟨m, X⟩ := X
  obtain ⟨n, Y⟩ := Y
  obtain rfl : m = n := h
  exact congrArg (mk m) (funext fun i => h' i i rfl)

variable [Category.{v} C] [Preadditive C]

/-- A formal sum as a tuple of objects. -/
def toMat (X : FormalSum C) : Mat_ C := ⟨Fin X.size, X.term⟩

instance : Category.{v} (FormalSum C) where
  Hom X Y := ∀ i j, X.term i ⟶ Y.term j
  id X := 𝟙 X.toMat
  comp {X Y Z} θ κ := CategoryStruct.comp (X := X.toMat) (Y := Y.toMat) (Z := Z.toMat) θ κ
  id_comp {X Y} θ := Category.id_comp (X := X.toMat) (Y := Y.toMat) θ
  comp_id {X Y} θ := Category.comp_id (X := X.toMat) (Y := Y.toMat) θ
  assoc {X Y Z T} θ κ ρ := Category.assoc (W := X.toMat) (X := Y.toMat) (Y := Z.toMat)
    (Z := T.toMat) θ κ ρ

variable {X Y Z T : FormalSum C}

/-- Matrices are equal if their entries are. -/
theorem hom_ext {θ κ : X ⟶ Y} (h : ∀ i j, θ i j = κ i j) : θ = κ := funext fun i => funext (h i)

/-- The entries of a product of matrices. -/
theorem comp_apply (θ : X ⟶ Y) (κ : Y ⟶ Z) (i : Fin X.size) (l : Fin Z.size) :
    (θ ≫ κ) i l = ∑ j, θ i j ≫ κ j l := rfl

/-- The entries of an identity on the diagonal. -/
theorem id_apply_self (i : Fin X.size) : (𝟙 X : X ⟶ X) i i = 𝟙 (X.term i) :=
  Mat_.id_apply_self X.toMat i

/-- The entries of an identity outside the diagonal. -/
theorem id_apply_of_ne {i j : Fin X.size} (h : i ≠ j) : (𝟙 X : X ⟶ X) i j = 0 :=
  Mat_.id_apply_of_ne X.toMat i j h

instance : Preadditive (FormalSum C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i j, X.term i ⟶ Y.term j))
  add_comp X Y Z θ θ' κ := Preadditive.add_comp X.toMat Y.toMat Z.toMat θ θ' κ
  comp_add X Y Z θ κ κ' := Preadditive.comp_add X.toMat Y.toMat Z.toMat θ κ κ'

section Linear

variable {k : Type w} [Field k] [Linear k C]

instance : Linear k (FormalSum C) where
  homModule X Y := inferInstanceAs (Module k (∀ i j, X.term i ⟶ Y.term j))
  smul_comp _ _ _ c θ κ := hom_ext fun i l => by
    change ∑ j, (c • θ i j) ≫ κ j l = c • ∑ j, θ i j ≫ κ j l
    simp only [Linear.smul_comp, Finset.smul_sum]
  comp_smul _ _ _ θ c κ := hom_ext fun i l => by
    change ∑ j, θ i j ≫ (c • κ j l) = c • ∑ j, θ i j ≫ κ j l
    simp only [Linear.comp_smul, Finset.smul_sum]

/-- The spaces of matrices are finite-dimensional if those of the entries are. -/
theorem homFinite (h : Linear.HomFinite k C) : Linear.HomFinite k (FormalSum C) :=
  ⟨fun X Y => by
    have (i : Fin X.size) (j : Fin Y.size) : FiniteDimensional k (X.term i ⟶ Y.term j) :=
      h.finiteDimensional_hom _ _
    exact inferInstanceAs (FiniteDimensional k (∀ i j, X.term i ⟶ Y.term j))⟩

end Linear

variable (C) in
/-- The formal sums are the tuples of objects. -/
def toMatFunctor : FormalSum C ⥤ Mat_ C where
  obj := toMat
  map θ := θ

open scoped Classical in
/-- Tuples with other names for their indices are isomorphic. -/
def reindexIso (M : Mat_ C) {I : Type} [Fintype I] (e : I ≃ M.ι) :
    (⟨I, fun i => M.X (e i)⟩ : Mat_ C) ≅ M where
  hom i j := if h : e i = j then eqToHom (congrArg M.X h) else 0
  inv j i := if h : j = e i then eqToHom (congrArg M.X h) else 0
  hom_inv_id := by
    ext i i'
    change ∑ j, (if h : e i = j then eqToHom (congrArg M.X h) else 0) ≫
      (if h : j = e i' then eqToHom (congrArg M.X h) else 0) = _
    simp [dite_comp, Mat_.id_apply]
  inv_hom_id := by
    ext j j'
    change ∑ i, (if h : j = e i then eqToHom (congrArg M.X h) else 0) ≫
      (if h : e i = j' then eqToHom (congrArg M.X h) else 0) = _
    rw [Finset.sum_eq_single (e.symm j)]
    · simp [Mat_.id_apply, comp_dite]
    · intro i _ h
      rw [dif_neg fun h' => h (by rw [h', e.symm_apply_apply]), zero_comp]
    · simp

instance : (toMatFunctor C).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun θ => ⟨θ, rfl⟩⟩
  essSurj := ⟨fun M => ⟨⟨Fintype.card M.ι, fun i => M.X ((Fintype.equivFin M.ι).symm i)⟩,
    ⟨reindexIso M (Fintype.equivFin M.ι).symm⟩⟩⟩

instance : HasFiniteBiproducts (FormalSum C) :=
  have : HasFiniteProducts (FormalSum C) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (toMatFunctor C)⟩
  HasFiniteBiproducts.of_hasFiniteProducts

section IsMonomial

/-- The entries of the matrix vanish outside the places `e i` of the rows. -/
def IsMonomial (θ : X ⟶ Y) (e : Fin X.size → Fin Y.size) : Prop := ∀ ⦃i j⦄, e i ≠ j → θ i j = 0

/-- Identities are monomial. -/
theorem isMonomial_id (X : FormalSum C) : IsMonomial (𝟙 X) id := fun _ _ => id_apply_of_ne

variable {θ : X ⟶ Y} {e : Fin X.size → Fin Y.size}

/-- The entries of the composite of a monomial matrix with a matrix. -/
theorem IsMonomial.comp_apply (h : IsMonomial θ e) (κ : Y ⟶ Z) (i : Fin X.size)
    (l : Fin Z.size) : (θ ≫ κ) i l = θ i (e i) ≫ κ (e i) l := by
  rw [FormalSum.comp_apply, Finset.sum_eq_single (e i) (fun j _ h' => by
    rw [h h'.symm, zero_comp]) (by simp)]

/-- Composites of monomial matrices are monomial. -/
theorem IsMonomial.comp (h : IsMonomial θ e) {κ : Y ⟶ Z} {e' : Fin Y.size → Fin Z.size}
    (h' : IsMonomial κ e') : IsMonomial (θ ≫ κ) fun i => e' (e i) := fun i l hl => by
  rw [h.comp_apply, h' hl, comp_zero]

end IsMonomial

section Monomial

variable (e : Fin X.size ≃ Fin Y.size)

open scoped Classical in
/-- A matrix with one entry in each row and column. -/
def monomial (φ : ∀ i, X.term i ⟶ Y.term (e i)) : X ⟶ Y := fun i j =>
  if h : e i = j then φ i ≫ eqToHom (congrArg Y.term h) else 0

/-- The matrix is monomial. -/
theorem isMonomial_monomial (φ : ∀ i, X.term i ⟶ Y.term (e i)) : IsMonomial (monomial e φ) e :=
  fun _ _ h => dif_neg h

/-- The entries of the matrix. -/
theorem monomial_self (φ : ∀ i, X.term i ⟶ Y.term (e i)) (i : Fin X.size) :
    monomial e φ i (e i) = φ i := by
  rw [monomial, dif_pos rfl, eqToHom_refl, Category.comp_id]

/-- The entries of the composite of a matrix with a monomial matrix. -/
theorem comp_monomial_apply (φ : ∀ i, X.term i ⟶ Y.term (e i)) (θ : Z ⟶ X) (l : Fin Z.size)
    (i : Fin X.size) : (θ ≫ monomial e φ) l (e i) = θ l i ≫ φ i := by
  rw [comp_apply, Finset.sum_eq_single i (fun j _ h => by
    rw [isMonomial_monomial e φ (e.injective.ne h), comp_zero]) (by simp), monomial_self]

open scoped Classical in
/-- Formal sums with isomorphic summands are isomorphic. -/
def monomialIso (φ : ∀ i, X.term i ≅ Y.term (e i)) : X ≅ Y where
  hom := monomial e fun i => (φ i).hom
  inv j i := if h : j = e i then eqToHom (congrArg Y.term h) ≫ (φ i).inv else 0
  hom_inv_id := hom_ext fun i i' => by
    rw [(isMonomial_monomial e _).comp_apply, monomial_self]
    by_cases h : i = i'
    · subst h
      rw [dif_pos rfl, eqToHom_refl, Category.id_comp, Iso.hom_inv_id, id_apply_self]
    · rw [dif_neg (e.injective.ne h), comp_zero, id_apply_of_ne h]
  inv_hom_id := hom_ext fun j j' => by
    obtain ⟨i, rfl⟩ := e.surjective j'
    rw [comp_monomial_apply]
    by_cases h : j = e i
    · subst h
      rw [dif_pos rfl, eqToHom_refl, Category.id_comp, Iso.inv_hom_id, id_apply_self]
    · rw [dif_neg h, zero_comp, id_apply_of_ne h]

/-- The isomorphism is given by the monomial matrix. -/
theorem monomialIso_hom (φ : ∀ i, X.term i ≅ Y.term (e i)) :
    (monomialIso e φ).hom = monomial e fun i => (φ i).hom := rfl

end Monomial

end FormalSum

end FurtherProofs.GrayCategories
