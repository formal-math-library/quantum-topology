import Canon.Published2.Sector.Product

/-!
# Isomorphisms of amplified endomorphisms with matrices of different sizes

An amplified endomorphism whose matrices vanish outside some rows and columns is isomorphic to the
one with these rows and columns alone. The intertwiners are parts of its value at the unit.

For idempotents with the sum one, the entries of an element between them make up an amplified
endomorphism that is isomorphic to the identity. The intertwiners are the column and the row of the
idempotents.

## Main definitions

* `Published2.AmplifiedEnd.IsSelection`: some rows and columns of the matrices.
* `Published2.AmplifiedEnd.IsCornerMatrix`: the entries between idempotents.
-/

universe w u

namespace Published2.AmplifiedEnd

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {ρ σ : AmplifiedEnd k A}
  {f : σ.index → ρ.index}

/-- The matrices of `σ` are those of `ρ` with the rows and columns that are zero left out. -/
structure IsSelection (f : σ.index → ρ.index) : Prop where
  injective : Function.Injective f
  apply_eq : ∀ a i j, σ a i j = ρ a (f i) (f j)
  row : ∀ a p q, p ∉ Set.range f → ρ a p q = 0
  col : ∀ a p q, q ∉ Set.range f → ρ a p q = 0

namespace IsSelection

variable (h : IsSelection (ρ := ρ) (σ := σ) f)
include h

/-- A sum over all indices is a sum over those that are kept. -/
private theorem sum_eq (a b : A) (p q : ρ.index) :
    ∑ i, ρ a p (f i) * ρ b (f i) q = ρ (a * b) p q := by
  classical
  rw [map_mul, Matrix.mul_apply, ← Finset.sum_image (s := Finset.univ) (g := f)
    (f := fun m => ρ a p m * ρ b m q) fun i _ j _ hij => h.injective hij]
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
  rw [h.row b m q fun ⟨i, hi⟩ => hm (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩), mul_zero]

theorem select_mem : (ρ 1).submatrix f id ∈ ρ.intertwiners σ := by
  refine ⟨fun a => ?_, ?_⟩
  · ext i q
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, h.apply_eq]
    rw [h.sum_eq, ← Matrix.mul_apply, ← map_mul, one_mul, mul_one]
  · ext i q
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, h.apply_eq]
    rw [h.sum_eq, one_mul]

theorem unselect_mem : (ρ 1).submatrix id f ∈ σ.intertwiners ρ := by
  refine ⟨fun a => ?_, ?_⟩
  · ext p j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, h.apply_eq]
    rw [h.sum_eq, ← Matrix.mul_apply, ← map_mul, one_mul, mul_one]
  · ext p j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [← Matrix.mul_apply, ← map_mul, one_mul]

theorem unselect_mul_select : (ρ 1).submatrix id f * (ρ 1).submatrix f id = ρ 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [h.sum_eq, one_mul]

theorem select_mul_unselect : (ρ 1).submatrix f id * (ρ 1).submatrix id f = σ 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, h.apply_eq]
  rw [← Matrix.mul_apply, ← map_mul, one_mul]

end IsSelection

/-- The entries of the matrices of `σ` are the parts of an element of the algebra between
idempotents with the sum one. -/
structure IsCornerMatrix (σ : AmplifiedEnd k A) (P : σ.index → A) : Prop where
  apply_eq : ∀ a i j, σ a i j = P i * a * P j
  idem : ∀ i, P i * P i = P i
  sum_eq : ∑ i, P i = 1

private theorem sum_id (f : (AmplifiedEnd.id k A).index → A) : ∑ u, f u = f () :=
  Fintype.sum_unique (ι := Unit) f

namespace IsCornerMatrix

variable {P : σ.index → A} (h : IsCornerMatrix σ P)
include h

theorem column_mem : (Matrix.of fun i _ => P i) ∈ (AmplifiedEnd.id k A).intertwiners σ := by
  have h1 (a : A) (i : σ.index) : ∑ j, σ a i j * P j = P i * a := by
    simp only [h.apply_eq, mul_assoc, h.idem]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h.sum_eq, mul_one]
  refine ⟨fun a => ?_, ?_⟩
  · ext i u
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (sum_id _).trans (h1 a i).symm
  · ext i u
    rw [Matrix.mul_apply]
    exact (h1 1 i).trans (mul_one _)

theorem row_mem : (Matrix.of fun _ i => P i) ∈ σ.intertwiners (AmplifiedEnd.id k A) := by
  refine ⟨fun a => ?_, ?_⟩
  · ext u j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (sum_id _).symm
    change ∑ i, P i * σ a i j = a * P j
    simp only [h.apply_eq, ← mul_assoc, h.idem]
    rw [← Finset.sum_mul, ← Finset.sum_mul, h.sum_eq, one_mul]
  · ext u j
    rw [Matrix.mul_apply]
    exact (sum_id _).trans (one_mul _)

theorem row_mul_column : (Matrix.of fun _ i => P i) * (Matrix.of fun i _ => P i) =
    AmplifiedEnd.id k A 1 := by
  ext u v
  rw [Matrix.mul_apply]
  exact (Finset.sum_congr rfl fun i _ => h.idem i).trans h.sum_eq

theorem column_mul_row :
    (Matrix.of fun i (_ : Unit) => P i) * (Matrix.of fun _ i => P i) = σ 1 := by
  ext i j
  rw [Matrix.mul_apply, h.apply_eq, mul_one]
  exact Fintype.sum_unique _

end IsCornerMatrix

end Published2.AmplifiedEnd
