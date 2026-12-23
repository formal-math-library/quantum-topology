/-
Matrices of symmetric polynomials that respect degrees.
-/
import Canon.LinkPoly.FoamEvaluation.PolynomialValue
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Find

/-!
# Matrices that respect degrees

A square matrix of symmetric polynomials whose entries have the differences of weights of rows
and columns as degrees has a determinant of degree the difference of the sums of the weights, and
its adjugate respects the weights backwards.  A matrix over a field factors through an invertible
minor of greatest size.

* `GlFoam.IsSymDegree`: all monomials of a symmetric polynomial have one degree.
* `GlFoam.isSymDegree_det`, `GlFoam.isSymDegree_adjugate`: determinant and adjugate.
* `GlFoam.exists_inverse_of_isSymDegree`: over a field of coefficients such a matrix of non-zero
  determinant has an inverse that respects the weights.
* `GlFoam.exists_minor_factor`: a matrix through an invertible minor of greatest size.
* `GlFoam.sum_T_eq_of_det_mul`: the weights in the middle of a product of full rank.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} [CommRing k]

/-- Every monomial of the polynomial has degree `m`, the variables having degree two. -/
def IsSymDegree (x : SymPoly N k) (m : ℤ) : Prop :=
  ∀ s ∈ x.1.support, 2 * (s.degree : ℤ) = m

namespace IsSymDegree

variable {x y : SymPoly N k} {m l : ℤ}

/-- Zero has every degree. -/
theorem zero (m : ℤ) : IsSymDegree (0 : SymPoly N k) m := fun s hs => by simp at hs

/-- A homogeneous polynomial has twice its degree. -/
theorem of_isHomogeneous {n : ℕ} (h : x.1.IsHomogeneous n) : IsSymDegree x (2 * n) := by
  intro s hs
  have := h (MvPolynomial.mem_support_iff.1 hs)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [← this]
  rfl

/-- One has degree zero. -/
theorem one : IsSymDegree (1 : SymPoly N k) 0 := by
  simpa using of_isHomogeneous (x := (1 : SymPoly N k)) (MvPolynomial.isHomogeneous_one _ _)

/-- A degree is kept by sums. -/
theorem add (hx : IsSymDegree x m) (hy : IsSymDegree y m) : IsSymDegree (x + y) m := by
  classical
  intro s hs
  rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with h | h
  exacts [hx s h, hy s h]

/-- A degree is kept by sums over finite sets. -/
theorem sum {ι : Type*} (t : Finset ι) (f : ι → SymPoly N k)
    (h : ∀ i ∈ t, IsSymDegree (f i) m) : IsSymDegree (∑ i ∈ t, f i) m :=
  Finset.sum_induction f (fun z => IsSymDegree z m) (fun _ _ => add) (zero m) h

/-- A degree is kept by negation. -/
theorem neg (hx : IsSymDegree x m) : IsSymDegree (-x) m := fun s hs => hx s (by simpa using hs)

/-- Degrees add up under multiplication. -/
theorem mul (hx : IsSymDegree x m) (hy : IsSymDegree y l) : IsSymDegree (x * y) (m + l) := by
  classical
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x.1 y.1 hs)
  rw [map_add, Nat.cast_add, mul_add, hx a ha, hy b hb]

/-- Degrees add up under finite products. -/
theorem prod {ι : Type*} (t : Finset ι) (f : ι → SymPoly N k) (e : ι → ℤ)
    (h : ∀ i ∈ t, IsSymDegree (f i) (e i)) : IsSymDegree (∏ i ∈ t, f i) (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A polynomial of degree zero is a constant. -/
theorem eq_algebraMap (hx : IsSymDegree x 0) :
    x = algebraMap k (SymPoly N k) (MvPolynomial.constantCoeff x.1) := by
  refine Subtype.ext (MvPolynomial.ext _ _ fun s => ?_)
  by_cases hs : s = 0
  · subst hs
    simp [MvPolynomial.constantCoeff_eq]
  · rw [Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C,
      if_neg (Ne.symm hs)]
    by_contra h
    have := hx s (MvPolynomial.mem_support_iff.2 h)
    exact hs (s.degree_eq_zero_iff.1 (by omega))

/-- The constant coefficient vanishes outside degree zero. -/
theorem constantCoeff_eq_zero (hx : IsSymDegree x m) (hm : m ≠ 0) :
    MvPolynomial.constantCoeff x.1 = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  by_contra h
  exact hm (by simpa using (hx 0 (MvPolynomial.mem_support_iff.2 h)).symm)

end IsSymDegree

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix that respects weights. -/
theorem isSymDegree_det (A : Matrix ι ι (SymPoly N k)) (r c : ι → ℤ)
    (h : ∀ a b, IsSymDegree (A a b) (r a - c b)) :
    IsSymDegree A.det (∑ a, r a - ∑ b, c b) := by
  rw [Matrix.det_apply]
  refine IsSymDegree.sum _ _ fun σ _ => ?_
  have hσ : IsSymDegree (∏ i, A (σ i) i) (∑ a, r a - ∑ b, c b) := by
    rw [← Equiv.sum_comp σ r, ← Finset.sum_sub_distrib]
    exact IsSymDegree.prod _ _ _ fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hσ.neg

/-- The adjugate of a matrix that respects weights respects them as well. -/
theorem isSymDegree_adjugate (A : Matrix ι ι (SymPoly N k)) (d : ι → ℤ)
    (h : ∀ a b, IsSymDegree (A a b) (d a - d b)) (i j : ι) :
    IsSymDegree (A.adjugate i j) (d i - d j) := by
  rw [Matrix.adjugate_apply]
  have key := isSymDegree_det (A.updateRow j (Pi.single i 1)) (Function.update d j (d i)) d
    fun a b => by
      by_cases ha : a = j
      · subst ha
        rw [Matrix.updateRow_self, Function.update_self]
        by_cases hb : b = i
        · subst hb
          rw [Pi.single_eq_same, sub_self]
          exact IsSymDegree.one
        · rw [Pi.single_eq_of_ne hb]
          exact IsSymDegree.zero _
      · rw [Matrix.updateRow_ne ha, Function.update_of_ne ha]
        exact h a b
  rw [Finset.sum_update_of_mem (Finset.mem_univ j)] at key
  rw [← Finset.add_sum_erase _ d (Finset.mem_univ j)] at key
  rw [Finset.sdiff_singleton_eq_erase] at key
  rwa [add_sub_add_right_eq_sub] at key

/-- Over a field of coefficients a matrix that respects weights and has a non-zero determinant
has an inverse that respects them. -/
theorem exists_inverse_of_isSymDegree {F : Type} [Field F] (A : Matrix ι ι (SymPoly N F))
    (d : ι → ℤ) (h : ∀ a b, IsSymDegree (A a b) (d a - d b)) (hA : A.det ≠ 0) :
    ∃ B : Matrix ι ι (SymPoly N F), A * B = 1 ∧ ∀ a b, IsSymDegree (B a b) (d a - d b) := by
  have hd : IsSymDegree A.det 0 := by simpa using isSymDegree_det A d d h
  set c := MvPolynomial.constantCoeff A.det.1
  have hc : A.det = algebraMap F (SymPoly N F) c := hd.eq_algebraMap
  have hc0 : c ≠ 0 := fun h0 => hA (by rw [hc, h0, map_zero])
  refine ⟨algebraMap F (SymPoly N F) c⁻¹ • A.adjugate, ?_, fun a b => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, hc, smul_smul, ← map_mul, inv_mul_cancel₀ hc0,
      map_one, one_smul]
  · have h₁ : IsSymDegree (algebraMap F (SymPoly N F) c⁻¹) ((2 : ℤ) * (0 : ℕ)) :=
      IsSymDegree.of_isHomogeneous (MvPolynomial.isHomogeneous_C _ _)
    have := h₁.mul (isSymDegree_adjugate A d h a b)
    rw [Nat.cast_zero, mul_zero, zero_add] at this
    rw [Matrix.smul_apply, smul_eq_mul]
    exact this

/-- A non-zero determinant has a diagonal of non-zero entries up to a permutation. -/
theorem exists_perm_of_det_ne_zero {R : Type*} [CommRing R] (A : Matrix ι ι R) (h : A.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) i ≠ 0 := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i hi => hσ ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ i) hi, smul_zero]

/-- If the product of two matrices has a non-zero determinant, its size is at most the size in
the middle. -/
theorem card_le_of_det_mul_ne_zero {F : Type*} [Field F] {μ : Type*} [Fintype μ]
    (X : Matrix ι μ F) (Y : Matrix μ ι F) (h : (X * Y).det ≠ 0) :
    Fintype.card ι ≤ Fintype.card μ := by
  rw [← Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)]
  exact (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)

/-- In a product of full rank of two matrices that respect weights, with no more terms in the
middle than there are rows, the weights in the middle are those of the rows. -/
theorem sum_T_eq_of_det_mul {F : Type*} [Field F] {μ : Type*} [Fintype μ]
    (X : Matrix ι μ F) (Y : Matrix μ ι F) (d : ι → ℤ) (D : μ → ℤ)
    (hX : ∀ a u, X a u ≠ 0 → d a = D u) (h : (X * Y).det ≠ 0)
    (hcard : Fintype.card μ ≤ Fintype.card ι) :
    (∑ u, LaurentPolynomial.T (D u) : LaurentPolynomial ℤ) =
      ∑ a, LaurentPolynomial.T (d a) := by
  obtain e := Fintype.equivOfCardEq ((card_le_of_det_mul_ne_zero X Y h).antisymm hcard)
  have hdet : (X.submatrix id e).det ≠ 0 := by
    intro h0
    refine h ?_
    rw [show X * Y = X.submatrix id e * Y.submatrix e id from
      (Matrix.submatrix_mul_equiv X Y id e id).symm, Matrix.det_mul, h0, zero_mul]
  obtain ⟨σ, hσ⟩ := exists_perm_of_det_ne_zero _ hdet
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp σ fun a => LaurentPolynomial.T (d a)]
  exact Finset.sum_congr rfl fun i _ => by rw [hX (σ i) (e i) (hσ i)]

end Matrices

/-- **A greatest minor.**  Over a field every matrix factors through one of its invertible
minors. -/
theorem exists_minor_factor {F : Type*} [Field F] {α β : Type*} [Fintype α]
    (Z : Matrix α β F) :
    ∃ (r : ℕ) (f : Fin r → α) (g : Fin r → β), (Z.submatrix f g).det ≠ 0 ∧
      Z = Z.submatrix id g * (Z.submatrix f g)⁻¹ * Z.submatrix f id := by
  classical
  let P : ℕ → Prop := fun r => ∃ (f : Fin r → α) (g : Fin r → β), (Z.submatrix f g).det ≠ 0
  have hle : ∀ r, P r → r ≤ Fintype.card α := by
    rintro r ⟨f, g, h⟩
    have hf : Function.Injective f := fun i j hij => by
      by_contra hne
      exact h (Matrix.det_zero_of_row_eq hne (by ext k; simp [hij]))
    simpa using Fintype.card_le_of_injective f hf
  have h0 : P 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  obtain ⟨f, g, hS⟩ : P (Nat.findGreatest P (Fintype.card α)) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨_, f, g, hS, ?_⟩
  have : Invertible (Z.submatrix f g) := Matrix.invertibleOfIsUnitDet _ hS.isUnit
  ext a b
  by_contra hne
  have hdet : (Matrix.fromBlocks (Z.submatrix f g) (Z.submatrix f fun _ : Fin 1 => b)
      (Z.submatrix (fun _ : Fin 1 => a) g) (Z.submatrix (fun _ => a) fun _ => b)).det ≠ 0 := by
    rw [Matrix.det_fromBlocks₁₁, mul_ne_zero_iff]
    refine ⟨hS, ?_⟩
    rw [Matrix.det_fin_one, Matrix.sub_apply, sub_ne_zero]
    simp only [Matrix.submatrix_apply, Matrix.invOf_eq_nonsing_inv, Matrix.mul_apply] at hne ⊢
    exact hne
  have hP : P (Nat.findGreatest P (Fintype.card α) + 1) := by
    refine ⟨Sum.elim f (fun _ => a) ∘ finSumFinEquiv.symm,
      Sum.elim g (fun _ => b) ∘ finSumFinEquiv.symm, ?_⟩
    rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]
    convert hdet using 2
    ext (i | i) (j | j) <;> rfl
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (hle _ hP) hP)

end GlFoam
