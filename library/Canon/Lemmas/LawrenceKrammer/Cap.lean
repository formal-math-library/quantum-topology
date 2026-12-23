import Canon.Lemmas.LawrenceKrammer.Relations

/-!
# The cup–cap operators on the Lawrence–Krammer module

Each Lawrence–Krammer generator `σ = LawrenceKrammer.act q t i` satisfies the cubic relation
`(σ - 1)(σ + q)(σ + t q²) = 0`, and the product `(σ - 1)(σ + q)` is divisible by `q`: the
quotient `LawrenceKrammer.cap q t i` is an operator of rank one, which sends every basis vector
to a multiple of `v_{i,i+1}`. Up to a scalar it is the action of the cup–cap generator `e i` of
the Birman–Murakami–Wenzl algebra on the Lawrence–Krammer module.

This file defines `cap`, gives its values on basis vectors in a form suited to rewriting, and
proves the relations between the operators `act` and `cap` which turn into the defining
relations of the Birman–Murakami–Wenzl algebra: the quadratic relation
`σ² = (1 - q) σ + q + q cap`, the eigenvalue `-t q²` of `σ` on the image of `cap`, and the
tangle relations between neighbours. Everything holds over an arbitrary commutative ring, with
no condition on `q` and `t`. The last section transfers the relations to the matrices
`genMatrix` and `capMatrix` on the pairs `(j, k)` with `j < k < n`.
-/

namespace LawrenceKrammer

open Finsupp

open scoped Matrix

variable {R : Type*} [CommRing R] (q t : R)

/-- The coefficient of `v_{i,i+1}` in the image of the basis vector `v_{j,k}` (for `j < k`)
under the cup–cap operator with index `i`. The cases are, in this order: `(j, k) = (i, i + 1)`;
`j = i`; `j = i + 1`; `k = i`; `k = i + 1`; and the pairs that do not meet `{i, i + 1}`. -/
def capCoeff (i j k : ℕ) : R :=
  if i = j ∧ i + 1 = k then (t * q ^ 2 + 1) * (t * q - 1)
  else if i = j then q - 1
  else if i + 1 = j then -((q - 1) * q ^ 2 * t)
  else if i = k then -((q - 1) * t)
  else if i + 1 = k then (q - 1) * t ^ 2 * q ^ 2
  else 0

/-- The cup–cap operator with index `i` on the free module on `ℕ × ℕ`: the basis vector
`(j, k)` with `j < k` goes to `capCoeff q t i j k` times the basis vector `(i, i + 1)`, and the
other basis vectors go to `0`. -/
noncomputable def cap (i : ℕ) : (ℕ × ℕ →₀ R) →ₗ[R] (ℕ × ℕ →₀ R) :=
  Finsupp.linearCombination R fun p =>
    if p.1 < p.2 then single (i, i + 1) (capCoeff q t i p.1 p.2) else 0

/-- The cup–cap operator on a basis vector. -/
theorem cap_single (i j k : ℕ) :
    cap q t i (single (j, k) 1) =
      if j < k then single (i, i + 1) (capCoeff q t i j k) else 0 := by
  simp [cap, linearCombination_single]

/-- A basis vector `(j, k)` with `k ≤ j` is killed. -/
theorem cap_of_not_lt {i j k : ℕ} (h : ¬ j < k) : cap q t i (single (j, k) 1) = 0 := by
  rw [cap_single, if_neg h]

/-- The pair does not meet `{i, i + 1}`: the basis vector is killed. -/
theorem cap_fix {i j k : ℕ} (h : i + 1 < j ∨ k < i ∨ (j < i ∧ i + 1 < k)) :
    cap q t i (single (j, k) 1) = 0 := by
  rw [cap_single]
  split_ifs with hjk
  · unfold capCoeff
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), single_zero]
  · rfl

/-- The case `i = j - 1`. -/
theorem cap_two {i j k : ℕ} (h : i + 1 = j) (hjk : j < k) :
    cap q t i (single (j, k) 1) = (-((q - 1) * q ^ 2 * t)) • single (i, i + 1) 1 := by
  subst h
  rw [cap_single, if_pos hjk]
  unfold capCoeff
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  simp only [smul_single, smul_eq_mul, mul_one]

/-- The case `i = j ≠ k - 1`. -/
theorem cap_three {i j k : ℕ} (h : i = j) (hk : i + 1 < k) :
    cap q t i (single (j, k) 1) = (q - 1) • single (i, i + 1) 1 := by
  subst h
  rw [cap_single, if_pos (by omega)]
  unfold capCoeff
  rw [if_neg (by omega), if_pos rfl]
  simp only [smul_single, smul_eq_mul, mul_one]

/-- The case `i = k - 1 ≠ j`. -/
theorem cap_four {i j k : ℕ} (h : i + 1 = k) (hj : j < i) :
    cap q t i (single (j, k) 1) = ((q - 1) * t ^ 2 * q ^ 2) • single (i, i + 1) 1 := by
  subst h
  rw [cap_single, if_pos (by omega)]
  unfold capCoeff
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  simp only [smul_single, smul_eq_mul, mul_one]

/-- The case `i = k`. -/
theorem cap_five {i j k : ℕ} (h : i = k) (hjk : j < k) :
    cap q t i (single (j, k) 1) = (-((q - 1) * t)) • single (i, i + 1) 1 := by
  subst h
  rw [cap_single, if_pos hjk]
  unfold capCoeff
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  simp only [smul_single, smul_eq_mul, mul_one]

/-- The case `i = j = k - 1`. -/
theorem cap_six {i j k : ℕ} (h : i = j) (hk : i + 1 = k) :
    cap q t i (single (j, k) 1) = ((t * q ^ 2 + 1) * (t * q - 1)) • single (i, i + 1) 1 := by
  subst h hk
  rw [cap_single, if_pos (by omega)]
  unfold capCoeff
  rw [if_pos ⟨rfl, rfl⟩]
  simp only [smul_single, smul_eq_mul, mul_one]

/-! ### Relations for one index -/

/-- The quadratic relation `σ² = (1 - q) σ + q + q cap`, that is `q cap = (σ - 1)(σ + q)`. -/
theorem act_sq (i : ℕ) :
    act q t i ∘ₗ act q t i = (1 - q) • act q t i + q • LinearMap.id + q • cap q t i := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ i + 1 < k := by omega
    rcases hj with hj | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_apply, map_add, map_sub, map_smul, smul_zero, act_fix,
          act_two, act_three, act_four, act_five, act_six, cap_fix, cap_two, cap_three, cap_four,
          cap_five, cap_six]
         module)
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      act_of_not_lt q t hjk, cap_of_not_lt q t hjk]
    module

/-- The generator `σ` acts on the image of `cap` by the scalar `-t q²`. -/
theorem act_comp_cap (i : ℕ) : act q t i ∘ₗ cap q t i = (-(t * q ^ 2)) • cap q t i := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ i + 1 < k := by omega
    rcases hj with hj | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_zero,
          smul_zero, act_six, cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, cap_of_not_lt q t hjk, map_zero,
      smul_zero]

/-- The operator `cap` absorbs `σ` on the right, with the scalar `-t q²`. -/
theorem cap_comp_act (i : ℕ) : cap q t i ∘ₗ act q t i = (-(t * q ^ 2)) • cap q t i := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ i + 1 < k := by omega
    rcases hj with hj | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_sub,
          map_smul, smul_zero, act_fix, act_two, act_three, act_four, act_five, act_six, cap_fix,
          cap_two, cap_three, cap_four, cap_five, cap_six] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, act_of_not_lt q t hjk,
      cap_of_not_lt q t hjk, smul_zero]

/-! ### Relations between neighbours -/

/-- The untwisting relation between neighbours: `cap i ∘ σ (i + 1) ∘ cap i = (q - 1) cap i`. -/
theorem cap_act_cap (i : ℕ) :
    cap q t i ∘ₗ act q t (i + 1) ∘ₗ cap q t i = (q - 1) • cap q t i := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_zero,
          smul_zero, act_five, cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six,
          Nat.add_assoc, Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, cap_of_not_lt q t hjk, map_zero,
      smul_zero]

/-- The untwisting relation between neighbours:
`cap (i + 1) ∘ σ i ∘ cap (i + 1) = (q - 1) cap (i + 1)`. -/
theorem cap_succ_act_cap_succ (i : ℕ) :
    cap q t (i + 1) ∘ₗ act q t i ∘ₗ cap q t (i + 1) = (q - 1) • cap q t (i + 1) := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_smul,
          map_zero, smul_zero, act_two, cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six,
          Nat.add_assoc, Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, cap_of_not_lt q t hjk, map_zero,
      smul_zero]

/-- The first tangle relation: `cap i ∘ cap (i + 1) ∘ cap i = (q t (q - 1))² cap i`. -/
theorem cap_cap_cap (i : ℕ) :
    cap q t i ∘ₗ cap q t (i + 1) ∘ₗ cap q t i = ((q * t * (q - 1)) ^ 2) • cap q t i := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_zero,
          smul_zero, cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six, Nat.add_assoc,
          Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, cap_of_not_lt q t hjk, map_zero,
      smul_zero]

/-- The first tangle relation:
`cap (i + 1) ∘ cap i ∘ cap (i + 1) = (q t (q - 1))² cap (i + 1)`. -/
theorem cap_succ_cap_cap_succ (i : ℕ) :
    cap q t (i + 1) ∘ₗ cap q t i ∘ₗ cap q t (i + 1) =
      ((q * t * (q - 1)) ^ 2) • cap q t (i + 1) := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_zero,
          smul_zero, cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six, Nat.add_assoc,
          Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, cap_of_not_lt q t hjk, map_zero,
      smul_zero]

/-- The second tangle relation:
`cap (i + 1) ∘ cap i = -t (q - 1) σ i ∘ σ (i + 1) ∘ cap i`. -/
theorem cap_succ_comp_cap (i : ℕ) :
    cap q t (i + 1) ∘ₗ cap q t i =
      (-(t * (q - 1))) • (act q t i ∘ₗ act q t (i + 1) ∘ₗ cap q t i) := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_zero,
          smul_zero, act_three, act_five, cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six,
          Nat.add_assoc, Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, cap_of_not_lt q t hjk, map_zero,
      smul_zero]

/-- The second tangle relation:
`cap i ∘ cap (i + 1) = -t (q - 1) σ (i + 1) ∘ σ i ∘ cap (i + 1)`. -/
theorem cap_comp_cap_succ (i : ℕ) :
    cap q t i ∘ₗ cap q t (i + 1) =
      (-(t * (q - 1))) • (act q t (i + 1) ∘ₗ act q t i ∘ₗ cap q t (i + 1)) := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_smul,
          map_zero, smul_zero, act_two, act_four, act_five, act_six, cap_fix, cap_two, cap_three,
          cap_four, cap_five, cap_six, Nat.add_assoc, Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, cap_of_not_lt q t hjk, map_zero,
      smul_zero]

/-- The third tangle relation:
`cap i ∘ cap (i + 1) = -t (q - 1) cap i ∘ σ (i + 1) ∘ σ i`. -/
theorem cap_comp_cap_succ' (i : ℕ) :
    cap q t i ∘ₗ cap q t (i + 1) =
      (-(t * (q - 1))) • (cap q t i ∘ₗ act q t (i + 1) ∘ₗ act q t i) := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_sub,
          map_smul, map_zero, smul_zero, act_fix, act_two, act_three, act_four, act_five, act_six,
          cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six, Nat.add_assoc,
          Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, act_of_not_lt q t hjk,
      cap_of_not_lt q t hjk, map_zero, smul_zero]

/-- The third tangle relation:
`cap (i + 1) ∘ cap i = -t (q - 1) cap (i + 1) ∘ σ i ∘ σ (i + 1)`. -/
theorem cap_succ_comp_cap' (i : ℕ) :
    cap q t (i + 1) ∘ₗ cap q t i =
      (-(t * (q - 1))) • (cap q t (i + 1) ∘ₗ act q t i ∘ₗ act q t (i + 1)) := by
  refine lhom_ext_one fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_sub,
          map_smul, map_zero, smul_zero, act_fix, act_two, act_three, act_four, act_five, act_six,
          cap_fix, cap_two, cap_three, cap_four, cap_five, cap_six, Nat.add_assoc,
          Nat.reduceAdd] <;> module)
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, act_of_not_lt q t hjk,
      cap_of_not_lt q t hjk, map_zero, smul_zero]

/-! ### The matrices of the cup–cap operators -/

/-- The matrix of the cup–cap operator with index `i` on the pairs `(j, k)` with `j < k < n`:
the row of the pair `(i, i + 1)` holds the coefficients `capCoeff q t i j k`, and the other rows
are zero. -/
def capMatrix (n : ℕ) (i : Fin (n - 1)) : Matrix (Pair n) (Pair n) R :=
  Matrix.of fun a b =>
    if ((i : ℕ), (i : ℕ) + 1) = ((a.1.1 : ℕ), (a.1.2 : ℕ)) then capCoeff q t i b.1.1 b.1.2
    else 0

/-- The matrix `capMatrix` is the restriction of the operator `cap` on the free module on
`ℕ × ℕ`. -/
theorem cap_emb (n : ℕ) (i : Fin (n - 1)) (c : Pair n → R) :
    cap q t i (emb n c) = emb n (capMatrix q t n i *ᵥ c) := by
  have hcol : ∀ γ : Pair n, cap q t i (single ((γ.1.1 : ℕ), (γ.1.2 : ℕ)) 1) =
      emb n fun β => capMatrix q t n i β γ := by
    intro γ
    have hγ : (γ.1.1 : ℕ) < (γ.1.2 : ℕ) := γ.2
    rw [cap_single, if_pos hγ]
    have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
    have h := eq_emb_of_support (n := n)
      (single ((i : ℕ), (i : ℕ) + 1) (capCoeff q t i γ.1.1 γ.1.2)) (by
        intro p hp
        rw [single_apply] at hp
        split_ifs at hp with h1
        · subst h1
          exact ⟨Nat.lt_succ_self _, hi⟩
        · exact absurd rfl hp)
    simp only [single_apply] at h
    exact h
  rw [emb_apply, map_sum]
  simp only [map_smul, hcol]
  simp only [emb_apply, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [mul_comm]

/-- The quadratic relation `σ² = (1 - q) σ + q + q cap` for the matrices. -/
theorem genMatrix_sq {n : ℕ} (i : Fin (n - 1)) :
    genMatrix q t n i * genMatrix q t n i =
      (1 - q) • genMatrix q t n i + q • 1 + q • capMatrix q t n i := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_add, map_smul,
    ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  exact LinearMap.congr_fun (act_sq q t i) (emb n c)

/-- The matrix of a generator acts on the image of the cup–cap matrix by `-t q²`. -/
theorem genMatrix_mul_capMatrix {n : ℕ} (i : Fin (n - 1)) :
    genMatrix q t n i * capMatrix q t n i = (-(t * q ^ 2)) • capMatrix q t n i := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  exact LinearMap.congr_fun (act_comp_cap q t i) (emb n c)

/-- The cup–cap matrix absorbs the matrix of the generator on the right, with the scalar
`-t q²`. -/
theorem capMatrix_mul_genMatrix {n : ℕ} (i : Fin (n - 1)) :
    capMatrix q t n i * genMatrix q t n i = (-(t * q ^ 2)) • capMatrix q t n i := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  exact LinearMap.congr_fun (cap_comp_act q t i) (emb n c)

/-- The untwisting relation between neighbours, for the matrices. -/
theorem capMatrix_genMatrix_capMatrix {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n i * genMatrix q t n j * capMatrix q t n i = (q - 1) • capMatrix q t n i := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_act_cap q t i) (emb n c)

/-- The untwisting relation between neighbours, for the matrices, with the larger index
outside. -/
theorem capMatrix_genMatrix_capMatrix' {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n j * genMatrix q t n i * capMatrix q t n j = (q - 1) • capMatrix q t n j := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_succ_act_cap_succ q t i) (emb n c)

/-- The first tangle relation for the matrices. -/
theorem capMatrix_capMatrix_capMatrix {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n i * capMatrix q t n j * capMatrix q t n i =
      ((q * t * (q - 1)) ^ 2) • capMatrix q t n i := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_cap_cap q t i) (emb n c)

/-- The first tangle relation for the matrices, with the larger index outside. -/
theorem capMatrix_capMatrix_capMatrix' {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n j * capMatrix q t n i * capMatrix q t n j =
      ((q * t * (q - 1)) ^ 2) • capMatrix q t n j := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_succ_cap_cap_succ q t i) (emb n c)

/-- The second tangle relation for the matrices. -/
theorem capMatrix_succ_mul_capMatrix {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n j * capMatrix q t n i =
      (-(t * (q - 1))) • (genMatrix q t n i * genMatrix q t n j * capMatrix q t n i) := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_succ_comp_cap q t i) (emb n c)

/-- The second tangle relation for the matrices, with the indices exchanged. -/
theorem capMatrix_mul_capMatrix_succ {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n i * capMatrix q t n j =
      (-(t * (q - 1))) • (genMatrix q t n j * genMatrix q t n i * capMatrix q t n j) := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_comp_cap_succ q t i) (emb n c)

/-- The third tangle relation for the matrices. -/
theorem capMatrix_mul_capMatrix_succ' {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n i * capMatrix q t n j =
      (-(t * (q - 1))) • (capMatrix q t n i * genMatrix q t n j * genMatrix q t n i) := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_comp_cap_succ' q t i) (emb n c)

/-- The third tangle relation for the matrices, with the indices exchanged. -/
theorem capMatrix_succ_mul_capMatrix' {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    capMatrix q t n j * capMatrix q t n i =
      (-(t * (q - 1))) • (capMatrix q t n j * genMatrix q t n i * genMatrix q t n j) := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← act_emb, ← cap_emb]
  rw [← h]
  exact LinearMap.congr_fun (cap_succ_comp_cap' q t i) (emb n c)

end LawrenceKrammer
