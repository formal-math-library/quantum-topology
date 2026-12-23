/-
Free abelian groups of finite rank with a degree label: a preadditive category whose hom groups
are concentrated in one degree and in which any two objects have a direct sum.
-/
import Canon.Lemmas.CategoryTheory.GradedLine
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Free abelian groups with a degree label

An object of `ShiftedLattice P` is a finite type `ι` with an integer `n`; it stands for the free
abelian group `ℤ^ι` placed in degree `n`. A morphism is an integer matrix, composition is the
product of matrices, and every morphism from `(ι, n)` to `(κ, m)` has degree `m - n`. The
proposition `P` is a switch: when it holds, only nonempty `ι` are allowed, so that there is no
zero object.

* `ShiftedLattice.isInternal_deg`, `ShiftedLattice.id_mem_deg`, `ShiftedLattice.comp_mem_deg`: the
  degrees form a grading of the hom groups, compatible with identities and composition.
* `ShiftedLattice.exists_bicone`: any two objects have a direct sum, with any label.
* `ShiftedLattice.hasZeroObject`, `ShiftedLattice.not_hasZeroObject`: there is a zero object
  exactly when the empty type is allowed.
* `ShiftedLattice.not_exists_bicone_deg_zero`: the groups of rank one with labels `0` and `1` have
  no direct sum whose two injections both have degree `0`.
-/

open CategoryTheory Limits

/-- A finite type `ι` with a label `n`, standing for the free abelian group `ℤ^ι` placed in
degree `n`; if `P` holds, `ι` is nonempty. -/
structure ShiftedLattice (P : Prop) : Type 1 where
  /-- The index type. -/
  ι : Type
  /-- The index type is finite. -/
  [fintype : Fintype ι]
  /-- Equality of indices is decidable. -/
  [decidableEq : DecidableEq ι]
  /-- The label. -/
  n : ℤ
  /-- If `P` holds, there is an index. -/
  nonempty : P → Nonempty ι

namespace ShiftedLattice

variable {P : Prop}

/-- The index type of an object is finite. -/
instance (X : ShiftedLattice P) : Fintype X.ι := X.fintype

/-- Equality of the indices of an object is decidable. -/
instance (X : ShiftedLattice P) : DecidableEq X.ι := X.decidableEq

/-- A morphism is an integer matrix; composition is the product of matrices. -/
instance : Category.{0} (ShiftedLattice P) where
  Hom X Y := Matrix Y.ι X.ι ℤ
  id _ := 1
  comp f g := g * f
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

/-- Morphisms are added entrywise. -/
instance : Preadditive (ShiftedLattice P) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix Y.ι X.ι ℤ))
  add_comp _ _ _ f f' g := Matrix.mul_add g f f'
  comp_add _ _ _ f g g' := Matrix.add_mul g g' f

/-- The morphisms of degree `s` from `X` to `Y`: all of them if `s` is the difference of the
labels, only zero otherwise. -/
def deg (X Y : ShiftedLattice P) (s : ℤ) : AddSubgroup (X ⟶ Y) :=
  if s = Y.n - X.n then ⊤ else ⊥

/-- A morphism has degree `s` exactly when `s` is the difference of the labels or it is zero. -/
theorem mem_deg_iff {X Y : ShiftedLattice P} {s : ℤ} {f : X ⟶ Y} :
    f ∈ deg X Y s ↔ s = Y.n - X.n ∨ f = 0 := by
  unfold deg
  by_cases h : s = Y.n - X.n
  · simp [h]
  · simp [h]

/-- Every morphism is homogeneous, of degree the difference of the labels. -/
theorem mem_deg {X Y : ShiftedLattice P} (f : X ⟶ Y) : f ∈ deg X Y (Y.n - X.n) :=
  mem_deg_iff.2 (Or.inl rfl)

/-- Every hom group is the internal direct sum of its degrees. -/
theorem isInternal_deg (X Y : ShiftedLattice P) : DirectSum.IsInternal (deg X Y) :=
  CategoryTheory.isInternal_ite_top_bot _ _

/-- The identity has degree `0`. -/
theorem id_mem_deg (X : ShiftedLattice P) : 𝟙 X ∈ deg X X 0 :=
  mem_deg_iff.2 (Or.inl (sub_self _).symm)

/-- Degrees add under composition. -/
theorem comp_mem_deg {X Y Z : ShiftedLattice P} {s t : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ∈ deg X Y s) (hg : g ∈ deg Y Z t) : f ≫ g ∈ deg X Z (s + t) := by
  rw [mem_deg_iff] at hf hg ⊢
  rcases hf with hf | hf
  · rcases hg with hg | hg
    · left
      rw [hf, hg]
      ring
    · right
      rw [hg, Limits.comp_zero]
  · right
    rw [hf, Limits.zero_comp]

/-- If the empty type is allowed, it is a zero object. -/
theorem hasZeroObject : HasZeroObject (ShiftedLattice False) := by
  refine ⟨⟨⟨PEmpty, 0, fun h => h.elim⟩, ?_⟩⟩
  rw [IsZero.iff_id_eq_zero]
  exact Matrix.ext fun i => i.elim

/-- The identity of an object with an index is not zero. -/
theorem id_ne_zero (X : ShiftedLattice P) (i : X.ι) : 𝟙 X ≠ 0 := by
  intro h
  have h1 : (1 : Matrix X.ι X.ι ℤ) i i = (0 : Matrix X.ι X.ι ℤ) i i := congrFun (congrFun h i) i
  rw [Matrix.one_apply_eq, Matrix.zero_apply] at h1
  exact one_ne_zero h1

/-- If only nonempty index types are allowed, there is no zero object. -/
theorem not_hasZeroObject : ¬ HasZeroObject (ShiftedLattice True) := by
  rintro ⟨⟨Z, hZ⟩⟩
  obtain ⟨i⟩ := Z.nonempty trivial
  exact id_ne_zero Z i ((IsZero.iff_id_eq_zero Z).1 hZ)

/-- Any two objects have a direct sum with any given label: the disjoint union of the index
types. -/
theorem exists_bicone (X Y : ShiftedLattice P) (p : ℤ) :
    ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧ b.pt.n = p := by
  let b : BinaryBicone X Y :=
    { pt := ⟨X.ι ⊕ Y.ι, p, fun h => (X.nonempty h).map Sum.inl⟩
      fst := (Matrix.fromCols 1 0 : Matrix X.ι (X.ι ⊕ Y.ι) ℤ)
      snd := (Matrix.fromCols 0 1 : Matrix Y.ι (X.ι ⊕ Y.ι) ℤ)
      inl := (Matrix.fromRows 1 0 : Matrix (X.ι ⊕ Y.ι) X.ι ℤ)
      inr := (Matrix.fromRows 0 1 : Matrix (X.ι ⊕ Y.ι) Y.ι ℤ)
      inl_fst := show Matrix.fromCols 1 0 * Matrix.fromRows 1 0 = (1 : Matrix X.ι X.ι ℤ) by
        simp [Matrix.fromCols_mul_fromRows]
      inl_snd := show Matrix.fromCols 0 1 * Matrix.fromRows 1 0 = (0 : Matrix Y.ι X.ι ℤ) by
        simp [Matrix.fromCols_mul_fromRows]
      inr_fst := show Matrix.fromCols 1 0 * Matrix.fromRows 0 1 = (0 : Matrix X.ι Y.ι ℤ) by
        simp [Matrix.fromCols_mul_fromRows]
      inr_snd := show Matrix.fromCols 0 1 * Matrix.fromRows 0 1 = (1 : Matrix Y.ι Y.ι ℤ) by
        simp [Matrix.fromCols_mul_fromRows] }
  refine ⟨b, ⟨isBinaryBilimitOfTotal b ?_⟩, rfl⟩
  change Matrix.fromRows 1 0 * Matrix.fromCols 1 0 + Matrix.fromRows 0 1 * Matrix.fromCols 0 1 =
    (1 : Matrix (X.ι ⊕ Y.ι) (X.ι ⊕ Y.ι) ℤ)
  rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
  simp [Matrix.fromBlocks_one]

/-- The free abelian group of rank one with label `n`. -/
def line (P : Prop) (n : ℤ) : ShiftedLattice P := ⟨PUnit, n, fun _ => ⟨PUnit.unit⟩⟩

/-- The groups of rank one with labels `0` and `1` have no direct sum whose two injections both
have degree `0`: a nonzero morphism has only the difference of the labels as its degree, and the
label of the sum cannot be both `0` and `1`. -/
theorem not_exists_bicone_deg_zero :
    ¬ ∃ b : BinaryBicone (line P 0) (line P 1),
      b.inl ∈ deg (line P 0) b.pt 0 ∧ b.inr ∈ deg (line P 1) b.pt 0 := by
  rintro ⟨b, h1, h2⟩
  rw [mem_deg_iff] at h1 h2
  have hl : b.inl ≠ 0 := fun h0 =>
    id_ne_zero (line P 0) PUnit.unit (by rw [← b.inl_fst, h0, Limits.zero_comp])
  have hr : b.inr ≠ 0 := fun h0 =>
    id_ne_zero (line P 1) PUnit.unit (by rw [← b.inr_snd, h0, Limits.zero_comp])
  have h3 : (0 : ℤ) = b.pt.n - 0 := h1.resolve_right hl
  have h4 : (0 : ℤ) = b.pt.n - 1 := h2.resolve_right hr
  omega

end ShiftedLattice
