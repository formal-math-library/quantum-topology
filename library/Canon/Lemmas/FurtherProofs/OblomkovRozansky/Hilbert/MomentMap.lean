/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeHilbertDerivation
import Canon.Lemmas.FurtherProofs.OblomkovRozansky.Hilbert.SmoothEquations
import Mathlib.Tactic.NoncommRing

/-!
# The moment map of pairs of matrices with a vector and a covector

The entries of `[X, Z] + v w` are the equations of the Hilbert scheme of points of the plane: where
`v` generates the space under `X` and `Z` their differentials are independent, and at their zeros
`w` vanishes and `X` and `Z` commute. So, on the open set where given words in `X` and `Z` carry `v`
to a basis, their Koszul complex is a resolution of the functions of the commuting pairs.

## Main definitions

* `OblomkovRozansky.momentMatrix Z v w`: the matrix `[Z 0, Z 1] + v w`.
* `OblomkovRozansky.momentEquation`: its entries as polynomials.
* `OblomkovRozansky.wordDet u`: the determinant of the vectors that words `u` make from `v`.

## Main results

* `OblomkovRozansky.exists_contraction_momentEquation_eq`.
* `OblomkovRozansky.exists_pow_mul_mem_span_momentEquation`.
* `OblomkovRozansky.eq_zero_of_momentMatrix_eq_zero`.
-/

open Matrix MvPolynomial MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ} {R K : Type*} [CommRing R]

/-- The matrix `[Z 0, Z 1] + v w` of two matrices, a column and a row. -/
def momentMatrix (Z : Fin 2 → Matrix (Fin n) (Fin n) R) (v w : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Z 0 * Z 1 - Z 1 * Z 0 + vecMulVec v w

/-- The coordinates of two matrices, a column and a row. -/
abbrev FramedPairVar (n : ℕ) : Type :=
  (Fin 2 × Fin n × Fin n) ⊕ Fin n ⊕ Fin n

/-- The two matrices with given coordinates. -/
def pairOf (q : FramedPairVar n → R) (a : Fin 2) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => q (Sum.inl (a, i, j))

/-- The column with given coordinates. -/
def columnOf (q : FramedPairVar n → R) (i : Fin n) : R :=
  q (Sum.inr (Sum.inl i))

/-- The row with given coordinates. -/
def rowOf (q : FramedPairVar n → R) (i : Fin n) : R :=
  q (Sum.inr (Sum.inr i))

variable [Field K]

/-- The entries of `[X, Z] + v w` as polynomials. -/
noncomputable def momentEquation (p : Fin n × Fin n) : MvPolynomial (FramedPairVar n) K :=
  momentMatrix (pairOf X) (columnOf X) (rowOf X) p.1 p.2

/-- The determinant of the vectors that words in the two matrices make from the column. -/
noncomputable def wordDet (u : Fin n → List (Fin 2)) : MvPolynomial (FramedPairVar n) K :=
  (wordMatrix (pairOf X) (columnOf X) u).det

variable (q : FramedPairVar n → K)

theorem eval_momentEquation (p : Fin n × Fin n) :
    eval q (momentEquation p) = momentMatrix (pairOf q) (columnOf q) (rowOf q) p.1 p.2 := by
  simp [momentEquation, momentMatrix, Matrix.mul_apply, pairOf, columnOf, rowOf, vecMulVec_apply]

theorem eval_wordDet (u : Fin n → List (Fin 2)) :
    eval q (wordDet u) = (wordMatrix (pairOf q) (columnOf q) u).det := by
  rw [wordDet, RingHom.map_det, RingHom.mapMatrix_apply, ← wordMatrix_map]
  congr 2
  · funext a
    ext i j
    simp [pairOf]
  · funext i
    simp [columnOf]

variable {q}

/-- The Leibniz rule for the moment map. -/
theorem derivation_momentMatrix {k : Type*} [CommRing k] [Algebra k R] (D : Derivation k R R)
    (Z : Fin 2 → Matrix (Fin n) (Fin n) R) (v w : Fin n → R) :
    (momentMatrix Z v w).map D = (Z 0).map D * Z 1 + Z 0 * (Z 1).map D -
      ((Z 1).map D * Z 0 + Z 1 * (Z 0).map D) +
        (vecMulVec (D ∘ v) w + vecMulVec v (D ∘ w)) := by
  rw [← derivation_map_mul, ← derivation_map_mul]
  ext i j
  simp [momentMatrix, vecMulVec_apply, D.leibniz, mul_comm, add_comm]

/-- The differentials of the equations are independent where the column is cyclic. -/
theorem eq_zero_of_sum_pderiv_momentEquation (hq : IsCyclic (pairOf q) (columnOf q))
    {ξ : Fin n × Fin n → K}
    (h : ∀ s, ∑ p, eval q (pderiv s (momentEquation p)) * ξ p = 0) : ξ = 0 := by
  let Ξ : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => ξ (j, i)
  have hZ : ∀ a, (pairOf (X : FramedPairVar n → MvPolynomial (FramedPairVar n) K) a).map (eval q) =
      pairOf q a := fun a => by
    ext i j
    simp [pairOf]
  have htr : ∀ s, (((momentMatrix (pairOf X) (columnOf X) (rowOf X)).map (pderiv s)).map (eval q) *
      Ξ).trace = 0 := fun s => by
    rw [← h s, Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply, Ξ, momentEquation]
  have hP : ∀ c d a b, ((pairOf (X : FramedPairVar n → MvPolynomial (FramedPairVar n) K) c).map
      (pderiv (Sum.inl (d, a, b)))).map (eval q) =
        if c = d then Matrix.single a b 1 else 0 := fun c d a b => by
    ext i j
    split_ifs with hcd
    · subst hcd
      simp [pairOf, pderiv_X, Pi.single_apply, Matrix.single_apply, eq_comm]
    · simp [pairOf, pderiv_X, hcd]
  have hc : ∀ t, pderiv (Sum.inl t) ∘
      columnOf (X : FramedPairVar n → MvPolynomial (FramedPairVar n) K) = 0 := fun t => by
    funext i
    simp [columnOf, pderiv_X]
  have hr : ∀ t, pderiv (Sum.inl t) ∘
      rowOf (X : FramedPairVar n → MvPolynomial (FramedPairVar n) K) = 0 := fun t => by
    funext i
    simp [rowOf, pderiv_X]
  have hcomm : ∀ (A : Matrix (Fin n) (Fin n) K) (a b : Fin n),
      ((Matrix.single a b 1 * A - A * Matrix.single a b 1) * Ξ).trace = (A * Ξ - Ξ * A) b a :=
    fun A a b => by
      rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.trace_single_mul, Matrix.mul_assoc,
        Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_single_mul]
      simp
  have h0 : pairOf q 1 * Ξ - Ξ * pairOf q 1 = 0 := by
    ext b a
    have := htr (Sum.inl (0, a, b))
    rw [derivation_momentMatrix, hc, hr] at this
    simpa [Matrix.map_add, Matrix.map_sub, hP, hZ, hcomm] using this
  have h1 : pairOf q 0 * Ξ - Ξ * pairOf q 0 = 0 := by
    ext b a
    have := htr (Sum.inl (1, a, b))
    rw [derivation_momentMatrix, hc, hr] at this
    rw [← hcomm]
    refine neg_eq_zero.1 ?_
    rw [← Matrix.trace_neg, ← neg_mul, neg_sub]
    simpa [Matrix.map_add, Matrix.map_sub, hP, hZ] using this
  have h2 : Ξ *ᵥ columnOf q = 0 := by
    funext b
    have hZ0 : ∀ a, (pairOf (X : FramedPairVar n → MvPolynomial (FramedPairVar n) K) a).map
        (pderiv (Sum.inr (Sum.inr b))) = 0 := fun a => by
      ext i j
      simp [pairOf, pderiv_X]
    have hc0 : pderiv (Sum.inr (Sum.inr b)) ∘
        columnOf (X : FramedPairVar n → MvPolynomial (FramedPairVar n) K) = 0 := by
      funext i
      simp [columnOf, pderiv_X]
    have := htr (Sum.inr (Sum.inr b))
    rw [derivation_momentMatrix, hZ0, hZ0, hc0] at this
    refine Eq.trans ?_ this
    have hr0 : pderiv (Sum.inr (Sum.inr b)) ∘
        rowOf (X : FramedPairVar n → MvPolynomial (FramedPairVar n) K) = Pi.single b 1 := by
      funext i
      simp [rowOf, pderiv_X, Pi.single_apply, eq_comm]
    rw [hr0]
    simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, columnOf, Pi.single_apply, mulVec,
      dotProduct, apply_ite (eval q), mul_comm]
  have h3 : 1 + Ξ = 1 := hq.eq_one (fun a => by
    rw [add_mul, mul_add, one_mul, mul_one, add_right_inj, eq_comm, ← sub_eq_zero]
    fin_cases a
    exacts [h1, h0]) (by rw [add_mulVec, h2, one_mulVec, add_zero])
  funext p
  exact congrFun (congrFun (add_eq_left.1 h3) p.2) p.1

section Words

variable {Z : Fin 2 → Matrix (Fin n) (Fin n) R} {v w : Fin n → R}

/-- The vector of a word is the product of its letters, applied to `v`. -/
theorem wordVec_eq_prod_mulVec (l : List (Fin 2)) :
    wordVec Z v l = (l.map Z).prod *ᵥ v := by
  induction l with
  | nil => simp [wordVec]
  | cons a l ih => rw [wordVec, ih, List.map_cons, List.prod_cons, mulVec_mulVec]

variable (h : momentMatrix Z v w = 0)
include h

/-- Exchanging two letters of a word changes its trace by a matrix coefficient. -/
theorem trace_prod_swap (p s : List (Fin 2)) :
    ((p ++ 1 :: 0 :: s).map Z).prod.trace - ((p ++ 0 :: 1 :: s).map Z).prod.trace =
      w ⬝ᵥ wordVec Z v (s ++ p) := by
  have hc : Z 1 * Z 0 - Z 0 * Z 1 = vecMulVec v w := by
    rw [momentMatrix] at h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  have e : ((p ++ 1 :: 0 :: s).map Z).prod - ((p ++ 0 :: 1 :: s).map Z).prod =
      (p.map Z).prod * vecMulVec v w * (s.map Z).prod := by
    rw [← hc]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    noncomm_ring
  rw [← Matrix.trace_sub, e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_vecMulVec,
    trace_vecMulVec, wordVec_eq_prod_mulVec, List.map_append, List.prod_append, dotProduct_comm]

/-- Exchanging two letters of a word changes its coefficient by a product of two coefficients of
shorter words. -/
theorem dotProduct_wordVec_swap (p s : List (Fin 2)) :
    w ⬝ᵥ wordVec Z v (p ++ 1 :: 0 :: s) - w ⬝ᵥ wordVec Z v (p ++ 0 :: 1 :: s) =
      (w ⬝ᵥ wordVec Z v p) * (w ⬝ᵥ wordVec Z v s) := by
  have hc : Z 1 * Z 0 - Z 0 * Z 1 = vecMulVec v w := by
    rw [momentMatrix] at h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  have e : ((p ++ 1 :: 0 :: s).map Z).prod - ((p ++ 0 :: 1 :: s).map Z).prod =
      (p.map Z).prod * vecMulVec v w * (s.map Z).prod := by
    rw [← hc]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    noncomm_ring
  simp only [wordVec_eq_prod_mulVec]
  rw [← dotProduct_sub, ← sub_mulVec, e, ← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec,
    mulVec_smul, dotProduct_smul]
  simp

/-- If the coefficients of shorter words vanish, that of a word does not depend on the order of the
letters. -/
theorem dotProduct_wordVec_perm {N : ℕ} (ih : ∀ l : List (Fin 2), l.length < N →
    w ⬝ᵥ wordVec Z v l = 0) {l l' : List (Fin 2)} (hl : l.Perm l') (p : List (Fin 2))
    (hN : (p ++ l).length ≤ N) : w ⬝ᵥ wordVec Z v (p ++ l) = w ⬝ᵥ wordVec Z v (p ++ l') := by
  induction hl generalizing p with
  | nil => rfl
  | cons x _ ih' =>
    have := ih' (p ++ [x]) (by simpa using hN)
    simpa using this
  | swap x y l =>
    have h0 : (w ⬝ᵥ wordVec Z v p) * (w ⬝ᵥ wordVec Z v l) = 0 := by
      rw [ih l (by simp at hN; omega), mul_zero]
    have := dotProduct_wordVec_swap h p l
    rw [h0, sub_eq_zero] at this
    fin_cases x <;> fin_cases y <;> first | rfl | exact this | exact this.symm
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ p hN).trans (ih₂ p (by simpa [h₁.length_eq] using hN))

variable [Algebra ℚ R]

/-- The coefficients of all words vanish. -/
theorem dotProduct_wordVec_eq_zero (l : List (Fin 2)) : w ⬝ᵥ wordVec Z v l = 0 := by
  induction hN : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
  replace ih : ∀ l : List (Fin 2), l.length < N → w ⬝ᵥ wordVec Z v l = 0 :=
    fun l hl => ih _ hl l rfl
  obtain ⟨a, b, hab⟩ : ∃ a b, l.Perm (List.replicate a 0 ++ List.replicate b 1) :=
    ⟨l.count 0, l.count 1, by
      rw [List.perm_iff_count]
      intro x
      fin_cases x <;> simp [List.count_replicate]⟩
  have hlen : a + b = N := by simpa [hN] using hab.length_eq.symm
  have hperm : ∀ l' : List (Fin 2), l'.Perm (List.replicate a 0 ++ List.replicate b 1) →
      w ⬝ᵥ wordVec Z v l' = w ⬝ᵥ wordVec Z v l := fun l' hl' =>
    dotProduct_wordVec_perm h ih (hl'.trans hab.symm) [] (by
      simp [hl'.length_eq, hlen])
  let t : ℕ → R := fun k =>
    ((List.replicate a (0 : Fin 2) ++ List.replicate (b - k) 1 ++
      0 :: List.replicate (k + 1) 1).map Z).prod.trace
  have ht : ∀ k < b, t k - t (k + 1) = w ⬝ᵥ wordVec Z v l := fun k hk => by
    have e₁ : List.replicate a (0 : Fin 2) ++ List.replicate (b - k) 1 ++
        0 :: List.replicate (k + 1) 1 =
        (List.replicate a (0 : Fin 2) ++ List.replicate (b - (k + 1)) 1) ++
          1 :: 0 :: List.replicate (k + 1) 1 := by
      rw [show b - k = b - (k + 1) + 1 by omega, List.replicate_succ']
      simp
    have e₂ : List.replicate a (0 : Fin 2) ++ List.replicate (b - (k + 1)) 1 ++
        0 :: List.replicate (k + 1 + 1) 1 =
        (List.replicate a (0 : Fin 2) ++ List.replicate (b - (k + 1)) 1) ++
          0 :: 1 :: List.replicate (k + 1) 1 := by
      rw [List.replicate_succ (n := k + 1)]
    simp only [t]
    rw [e₁, e₂, trace_prod_swap h]
    refine hperm _ ?_
    rw [List.perm_iff_count]
    intro x
    fin_cases x <;> simp [List.count_replicate]
    omega
  have hsum : t 0 - t b = b * (w ⬝ᵥ wordVec Z v l) := by
    rw [← Finset.sum_range_sub' t b, Finset.sum_congr rfl fun k hk => ht k (Finset.mem_range.1 hk)]
    simp
  have hcyc : t b - t 0 = w ⬝ᵥ wordVec Z v l := by
    have := trace_prod_swap h (List.replicate a 0 ++ List.replicate b 1) []
    rw [List.nil_append, hperm _ (List.Perm.refl _)] at this
    rw [← this]
    have e : ∀ s : List (Fin 2), List.replicate a 0 ++ 0 :: s = 0 :: (List.replicate a 0 ++ s) :=
      fun s => by
        rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]
        rfl
    congr 1
    simp only [t]
    rw [Nat.sub_self, List.replicate_zero, List.append_nil, e, List.map_cons, List.prod_cons,
      Matrix.trace_mul_comm, List.replicate_succ']
    simp [Matrix.mul_assoc]
  obtain ⟨r, hr⟩ := (isUnit_natCast_succ (R := R) b).exists_left_inv
  have h0 : ((b + 1 : ℕ) : R) * (w ⬝ᵥ wordVec Z v l) = 0 := by
    push_cast
    linear_combination -hsum - hcyc
  rw [← one_mul (w ⬝ᵥ wordVec Z v l), ← hr, mul_assoc, h0, mul_zero]

/-- Where the column is cyclic, the row vanishes at the zeros of the moment map. -/
theorem eq_zero_of_momentMatrix_eq_zero (hv : IsCyclic Z v) : w = 0 := by
  let W : Submodule R (Fin n → R) :=
    Submodule.span R (Set.range (wordVec Z v))
  have hW : W = ⊤ := hv W (Submodule.subset_span ⟨[], rfl⟩) fun a x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact Submodule.subset_span ⟨a :: l, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mulVec_smul]; exact W.smul_mem r hx
  have h0 : ∀ x ∈ W, w ⬝ᵥ x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact dotProduct_wordVec_eq_zero h l
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul r x _ hx => rw [dotProduct_smul, hx, smul_zero]
  funext i
  simpa using h0 (Pi.single i 1) (hW ▸ Submodule.mem_top)

end Words

section Equations

variable {ι : Type*} [Fintype ι] {e : ι → Fin n × Fin n} (he : Function.Injective e)
  (u : Fin n → List (Fin 2))
include he

/-- The differentials of some of the equations are independent where the words `u` make a basis. -/
theorem eq_zero_of_sum_pderiv_momentEquation_comp {q : FramedPairVar n → K}
    (hq : eval q (wordDet u) ≠ 0) (ξ : ι → K)
    (h : ∀ s, ∑ i, eval q (pderiv s (momentEquation (e i))) * ξ i = 0) : ξ = 0 := by
  rw [eval_wordDet] at hq
  have h0 := eq_zero_of_sum_pderiv_momentEquation
    (isCyclic_of_isUnit_det (isUnit_iff_ne_zero.2 hq)) (ξ := Function.extend e ξ 0) fun s => by
      rw [← h s]
      refine (Fintype.sum_of_injective e he _ _ (fun p hp => ?_) fun i => ?_).symm
      · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hp ⟨i, hi⟩, Pi.zero_apply, mul_zero]
      · rw [he.extend_apply]
  funext i
  rw [← he.extend_apply ξ 0 i, h0]
  rfl

variable [IsAlgClosed K] [CharZero K]

/-- Where the words `u` make a basis, the Koszul complex of the equations is exact in positive
degrees. -/
theorem exists_contraction_momentEquation_eq [LinearOrder ι] {j : ℕ} (hj : j ≠ 0)
    {c : Finset ι → MvPolynomial (FramedPairVar n) K} (hc : ∀ A, A.card ≠ j → c A = 0)
    (hdc : KoszulForms.contraction (fun i => momentEquation (K := K) (e i)) Finset.univ c = 0) :
    ∃ (N : ℕ) (y : Finset ι → MvPolynomial (FramedPairVar n) K),
      (∀ A, A.card ≠ j + 1 → y A = 0) ∧
        KoszulForms.contraction (fun i => momentEquation (K := K) (e i)) Finset.univ y =
          wordDet (K := K) u ^ N • c :=
  exists_contraction_eq_pow_smul
    (fun _ hq ξ => eq_zero_of_sum_pderiv_momentEquation_comp he u hq ξ) hj hc hdc

end Equations

/-- A polynomial that vanishes at the commuting pairs for which the words `u` make a basis from the
column lies in the ideal of the equations, up to a power of the determinant. -/
theorem exists_pow_mul_mem_span_momentEquation [IsAlgClosed K] [CharZero K]
    (u : Fin n → List (Fin 2)) {p : MvPolynomial (FramedPairVar n) K}
    (hp : ∀ q : FramedPairVar n → K, IsUnit (wordMatrix (pairOf q) (columnOf q) u).det →
      pairOf q 0 * pairOf q 1 = pairOf q 1 * pairOf q 0 → rowOf q = 0 → eval q p = 0) :
    ∃ N : ℕ, wordDet u ^ N * p ∈ Ideal.span (Set.range momentEquation) := by
  refine exists_pow_mul_mem_span (fun _ hq ξ =>
    eq_zero_of_sum_pderiv_momentEquation_comp Function.injective_id u hq ξ) fun q hq hμ => ?_
  rw [eval_wordDet] at hq
  have hq' := isUnit_iff_ne_zero.2 hq
  have h0 : momentMatrix (pairOf q) (columnOf q) (rowOf q) = 0 := by
    ext i j
    exact (eval_momentEquation q (i, j)).symm.trans (hμ (i, j))
  have hrow := eq_zero_of_momentMatrix_eq_zero h0 (isCyclic_of_isUnit_det hq')
  refine hp q hq' ?_ hrow
  rw [momentMatrix, hrow, vecMulVec_zero, add_zero, sub_eq_zero] at h0
  exact h0

end OblomkovRozansky
