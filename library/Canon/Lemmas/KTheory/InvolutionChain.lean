import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Composition

/-!
# Chains of involutions

For two involutions `T` and `a` of the range of a projection, `a` is the sum of a part that commutes
with `T` and one that anticommutes with it. A chain has such a pair at every site, with the
anticommuting parts on the diagonal and the commuting ones between neighbouring sites. If the
involutions `T` alternate in sign and the involutions `a` change slowly, the operator of the chain
anticommutes with the involutions `T` and is injective.

## Main definitions

* `RefinedNotions.InvolutionChain.IsRangeInvolution`: involutions of the range of a projection.
* `RefinedNotions.InvolutionChain.turn`, `RefinedNotions.InvolutionChain.link`: the two parts.
* `RefinedNotions.InvolutionChain.chainMatrix`: the operator of a chain.

## Main results

* `RefinedNotions.InvolutionChain.eq_zero_of_isNeighbour`: the operator of a chain is injective.
* `RefinedNotions.InvolutionChain.diagonal_mul_chainMatrix`: it anticommutes with the involutions `T`.
-/

noncomputable section

open Matrix

namespace RefinedNotions.InvolutionChain

section Estimate

variable {R : Type*} [NormedRing R] {P T a b : R}

/-- An involution of norm at most one on the range of `P`. -/
structure IsRangeInvolution (P T : R) : Prop where
  /-- It squares to `P`. -/
  sq : T * T = P
  /-- It is supported on the range from the left. -/
  left : P * T = T
  /-- It is supported on the range from the right. -/
  right : T * P = T
  /-- Its norm is at most one. -/
  norm_le : ‖T‖ ≤ 1

/-- Four times the part of `a` that anticommutes with the involution `T`. -/
def turn (T a : R) : R := a - T * a * T + (a - T * a * T)

/-- Twice the sum of `T` and the part of `a` that commutes with it. -/
def link (T a : R) : R := T + T + (a + T * a * T)

/-- The opposite involution has the same anticommuting part. -/
theorem turn_neg (T a : R) : turn (-T) a = turn T a := by
  simp only [turn, neg_mul, mul_neg, neg_neg]

namespace IsRangeInvolution

/-- The opposite of an involution. -/
theorem neg (h : IsRangeInvolution P T) : IsRangeInvolution P (-T) where
  sq := by rw [neg_mul_neg, h.sq]
  left := by rw [mul_neg, h.left]
  right := by rw [neg_mul, h.right]
  norm_le := by rw [norm_neg]; exact h.norm_le

/-- Conjugation by an involution does not increase the norm. -/
theorem norm_conj_le (h : IsRangeInvolution P T) (b : R) : ‖T * b * T‖ ≤ ‖b‖ := by
  have h₁ := norm_mul_le (T * b) T
  have h₂ := norm_mul_le T b
  nlinarith [mul_le_mul_of_nonneg_right h.norm_le (norm_nonneg b),
    mul_le_mul_of_nonneg_left h.norm_le (norm_nonneg (T * b))]

variable (h : IsRangeInvolution P T) (ha : IsRangeInvolution P a) (hb : IsRangeInvolution P b)
include h

/-- The anticommuting part changes little with `a`. -/
theorem norm_turn_sub_le (a b : R) : ‖turn T a - turn T b‖ ≤ 4 * ‖a - b‖ := by
  have e : turn T a - turn T b = a - b - T * (a - b) * T + (a - b - T * (a - b) * T) := by
    simp only [turn, mul_sub, sub_mul]
    abel
  rw [e]
  linarith [norm_add_le (a - b - T * (a - b) * T) (a - b - T * (a - b) * T),
    norm_sub_le (a - b) (T * (a - b) * T), h.norm_conj_le (a - b)]

include ha

/-- A bound for the commuting part. -/
theorem norm_link_le : ‖link T a‖ ≤ 4 := by
  rw [link]
  linarith [norm_add_le (T + T) (a + T * a * T), norm_add_le T T, norm_add_le a (T * a * T),
    h.norm_conj_le a, h.norm_le, ha.norm_le]

/-- The two parts anticommute. -/
theorem turn_mul_link : turn T a * link T a = -(link T a * turn T a) := by
  have e₁ : ∀ x, T * (T * x) = P * x := fun x => by rw [← mul_assoc, h.sq]
  have e₂ : ∀ x, a * (a * x) = P * x := fun x => by rw [← mul_assoc, ha.sq]
  have e₃ : ∀ x, P * (a * x) = a * x := fun x => by rw [← mul_assoc, ha.left]
  simp only [link, turn, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e₁, e₂, e₃, h.sq, ha.sq,
    h.left, ha.right]
  abel

/-- The two parts almost anticommute for close involutions. -/
theorem norm_turn_link_le (b : R) :
    ‖turn T a * link T a + link T a * turn (-T) b‖ ≤ 16 * ‖b - a‖ := by
  rw [turn_neg, h.turn_mul_link ha, neg_add_eq_sub, ← mul_sub]
  nlinarith [norm_mul_le (link T a) (turn T b - turn T a), h.norm_link_le ha,
    mul_le_mul_of_nonneg_left (h.norm_turn_sub_le b a) (norm_nonneg (link T a)),
    norm_nonneg (b - a)]

/-- The two parts almost anticommute for close involutions. -/
theorem norm_link_turn_le (b : R) :
    ‖link T a * turn T a + turn (-T) b * link T a‖ ≤ 16 * ‖b - a‖ := by
  rw [turn_neg, ← neg_neg (link T a * turn T a), ← h.turn_mul_link ha, neg_add_eq_sub, ← sub_mul]
  nlinarith [norm_mul_le (turn T b - turn T a) (link T a), h.norm_link_le ha,
    mul_le_mul_of_nonneg_left (h.norm_turn_sub_le b a) (norm_nonneg (link T a)),
    norm_nonneg (b - a)]

include hb

/-- The commuting parts for opposite involutions. -/
theorem norm_link_mul_link_le : ‖link T a * link (-T) b‖ ≤ 4 + 8 * ‖b - a‖ := by
  have e₁ : ∀ x, T * (T * x) = P * x := fun x => by rw [← mul_assoc, h.sq]
  have e₂ : ∀ x, a * (a * x) = P * x := fun x => by rw [← mul_assoc, ha.sq]
  have e₃ : ∀ x, P * (a * x) = a * x := fun x => by rw [← mul_assoc, ha.left]
  have e₄ : ∀ x, P * (b * x) = b * x := fun x => by rw [← mul_assoc, hb.left]
  have e : link T a * link (-T) b =
      link T a * (b - a + T * (b - a) * T) - (a - T * a * T) * (a - T * a * T) := by
    simp only [link, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc, e₁,
      e₂, e₃, e₄, h.sq, ha.sq, h.left, ha.right]
    abel
  have h₁ : ‖a - T * a * T‖ ≤ 2 := by
    linarith [norm_sub_le a (T * a * T), h.norm_conj_le a, ha.norm_le]
  have h₂ : ‖b - a + T * (b - a) * T‖ ≤ 2 * ‖b - a‖ := by
    linarith [norm_add_le (b - a) (T * (b - a) * T), h.norm_conj_le (b - a)]
  rw [e]
  nlinarith [norm_sub_le (link T a * (b - a + T * (b - a) * T))
      ((a - T * a * T) * (a - T * a * T)), norm_mul_le (a - T * a * T) (a - T * a * T),
    norm_mul_le (link T a) (b - a + T * (b - a) * T),
    mul_le_mul h₁ h₁ (norm_nonneg _) zero_le_two,
    mul_le_mul (h.norm_link_le ha) h₂ (norm_nonneg _) (by norm_num)]

/-- The squares of the parts add up to a positive element. -/
theorem norm_site_le : ‖turn T a * turn T a + link T a * link T a + link (-T) b * link (-T) b -
    24 • P‖ ≤ 8 + 16 * ‖b - a‖ := by
  have e₁ : ∀ x, T * (T * x) = P * x := fun x => by rw [← mul_assoc, h.sq]
  have e₂ : ∀ x, a * (a * x) = P * x := fun x => by rw [← mul_assoc, ha.sq]
  have e₃ : ∀ x, b * (b * x) = P * x := fun x => by rw [← mul_assoc, hb.sq]
  have e₄ : ∀ x, P * (a * x) = a * x := fun x => by rw [← mul_assoc, ha.left]
  have e₅ : ∀ x, P * (b * x) = b * x := fun x => by rw [← mul_assoc, hb.left]
  set C := a + T * a * T with hC
  set D := b + T * b * T with hD
  set E := b - a + T * (b - a) * T with hE
  have e : turn T a * turn T a + link T a * link T a + link (-T) b * link (-T) b - 24 • P =
      C * E + E * D - (C * C + C * C) - (T * E + T * E + (T * E + T * E)) := by
    simp only [hC, hD, hE, link, turn, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
      neg_neg, mul_assoc, e₁, e₂, e₃, e₄, e₅, h.sq, ha.sq, hb.sq, h.left, ha.right, hb.right]
    abel
  have h₁ : ‖C‖ ≤ 2 := by
    linarith [norm_add_le a (T * a * T), h.norm_conj_le a, ha.norm_le]
  have h₂ : ‖D‖ ≤ 2 := by
    linarith [norm_add_le b (T * b * T), h.norm_conj_le b, hb.norm_le]
  have h₃ : ‖E‖ ≤ 2 * ‖b - a‖ := by
    linarith [norm_add_le (b - a) (T * (b - a) * T), h.norm_conj_le (b - a)]
  rw [e]
  have k₁ := mul_le_mul h₁ h₃ (norm_nonneg _) zero_le_two
  have k₂ := mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity)
  have k₃ := mul_le_mul h₁ h₁ (norm_nonneg _) zero_le_two
  have k₄ := mul_le_mul h.norm_le h₃ (norm_nonneg _) zero_le_one
  linarith [norm_sub_le (C * E + E * D - (C * C + C * C)) (T * E + T * E + (T * E + T * E)),
    norm_sub_le (C * E + E * D) (C * C + C * C), norm_add_le (C * E) (E * D),
    norm_add_le (C * C) (C * C), norm_add_le (T * E + T * E) (T * E + T * E),
    norm_add_le (T * E) (T * E), norm_mul_le C E, norm_mul_le E D, norm_mul_le C C,
    norm_mul_le T E]

end IsRangeInvolution

end Estimate

section Chain

open scoped Matrix.Norms.L2Operator

/-- A chain of matrices with strong links has trivial kernel. -/
theorem eq_zero_of_chain {n κ : Type*} [Fintype n] [DecidableEq n] [Finite κ] (σ : Equiv.Perm κ)
    {P : Matrix n n ℂ} {t l : κ → Matrix n n ℂ}
    (h₀ : ∀ j, ‖t (σ j) * t (σ j) + l (σ j) * l (σ j) + l j * l j - 24 • P‖ ≤ 9)
    (h₁ : ∀ j, ‖t j * l j + l j * t (σ j)‖ ≤ 1) (h₂ : ∀ j, ‖l j * t j + t (σ j) * l j‖ ≤ 1)
    (h₃ : ∀ j, ‖l j * l (σ j)‖ ≤ 9 / 2) (h₄ : ∀ j, ‖l (σ j) * l j‖ ≤ 9 / 2) {v : κ → n → ℂ}
    (hP : ∀ j, P *ᵥ v j = v j)
    (hv : ∀ j, t (σ j) *ᵥ v (σ j) + l (σ j) *ᵥ v (σ (σ j)) + l j *ᵥ v j = 0) (j : κ) :
    v j = 0 := by
  have : Nonempty κ := ⟨j⟩
  let N : (n → ℂ) → ℝ := fun u => ‖WithLp.toLp 2 u‖
  have hadd : ∀ u w, N (u + w) ≤ N u + N w := fun u w => norm_add_le (WithLp.toLp 2 u) _
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => N (v i)
  suffices h : N (v k) ≤ 0 from
    (WithLp.toLp_eq_zero 2).1 (norm_le_zero_iff.1 ((hk j).trans h))
  obtain ⟨i, rfl⟩ := σ.surjective k
  obtain ⟨i, rfl⟩ := σ.surjective i
  have e₀ := congrArg (l (σ i) *ᵥ ·) (hv i)
  have e₁ := congrArg (t (σ (σ i)) *ᵥ ·) (hv (σ i))
  have e₂ := congrArg (l (σ (σ i)) *ᵥ ·) (hv (σ (σ i)))
  simp only [mulVec_add, mulVec_zero, mulVec_mulVec] at e₀ e₁ e₂
  set S₀ := t (σ (σ i)) * t (σ (σ i)) + l (σ (σ i)) * l (σ (σ i)) + l (σ i) * l (σ i) - 24 • P
    with hS₀
  set S₁ := t (σ (σ i)) * l (σ (σ i)) + l (σ (σ i)) * t (σ (σ (σ i))) with hS₁
  set S₂ := l (σ i) * t (σ i) + t (σ (σ i)) * l (σ i) with hS₂
  have e : (24 : ℂ) • v (σ (σ i)) = -(S₀ *ᵥ v (σ (σ i)) + S₁ *ᵥ v (σ (σ (σ i))) +
      S₂ *ᵥ v (σ i) + (l (σ (σ i)) * l (σ (σ (σ i)))) *ᵥ v (σ (σ (σ (σ i)))) +
      (l (σ i) * l i) *ᵥ v i) := by
    have e₃ : (24 • P) *ᵥ v (σ (σ i)) = (24 : ℂ) • v (σ (σ i)) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_mulVec, hP, Nat.cast_ofNat]
    simp only [hS₀, hS₁, hS₂, sub_mulVec, add_mulVec, e₃]
    linear_combination (norm := module) e₀ + e₁ + e₂
  have hb : ∀ {S : Matrix n n ℂ} {c : ℝ} (_ : ‖S‖ ≤ c) (m : κ),
      N (S *ᵥ v m) ≤ c * N (v (σ (σ i))) := fun {S} _ hS m =>
    (l2_opNorm_mulVec S (WithLp.toLp 2 (v m))).trans
      (mul_le_mul hS (hk m) (norm_nonneg _) ((norm_nonneg _).trans hS))
  have e' : 24 * N (v (σ (σ i))) = N (S₀ *ᵥ v (σ (σ i)) + S₁ *ᵥ v (σ (σ (σ i))) +
      S₂ *ᵥ v (σ i) + (l (σ (σ i)) * l (σ (σ (σ i)))) *ᵥ v (σ (σ (σ (σ i)))) +
      (l (σ i) * l i) *ᵥ v i) := by
    simpa [N, norm_smul, -neg_add_rev] using congrArg N e
  linarith [hb (h₀ (σ i)) (σ (σ i)), hb (h₁ (σ (σ i))) (σ (σ (σ i))), hb (h₂ (σ i)) (σ i),
    hb (h₃ (σ (σ i))) (σ (σ (σ (σ i)))), hb (h₄ i) i,
    hadd (S₀ *ᵥ v (σ (σ i)) + S₁ *ᵥ v (σ (σ (σ i))) + S₂ *ᵥ v (σ i) +
      (l (σ (σ i)) * l (σ (σ (σ i)))) *ᵥ v (σ (σ (σ (σ i))))) ((l (σ i) * l i) *ᵥ v i),
    hadd (S₀ *ᵥ v (σ (σ i)) + S₁ *ᵥ v (σ (σ (σ i))) + S₂ *ᵥ v (σ i))
      ((l (σ (σ i)) * l (σ (σ (σ i)))) *ᵥ v (σ (σ (σ (σ i))))),
    hadd (S₀ *ᵥ v (σ (σ i)) + S₁ *ᵥ v (σ (σ (σ i)))) (S₂ *ᵥ v (σ i)),
    hadd (S₀ *ᵥ v (σ (σ i))) (S₁ *ᵥ v (σ (σ (σ i))))]

variable {n κ : Type*} [Fintype n] [DecidableEq n] {P T : Matrix n n ℂ}

/-- The commuting part of the opposite of an involution. -/
theorem link_neg_self (h : IsRangeInvolution P T) : link T (-T) = 0 := by
  rw [link, mul_neg, neg_mul, h.sq, h.left]
  abel

/-- An involution has no part that anticommutes with it. -/
theorem turn_self (h : IsRangeInvolution P T) : turn T T = 0 := by
  rw [turn, h.sq, h.left, sub_self, add_zero]

/-- Two neighbouring sites of a chain: either the involutions `T` are opposite and the involutions
`a` close, or the chain ends here. -/
def IsNeighbour (T T' a a' : Matrix n n ℂ) : Prop :=
  T' = -T ∧ ‖a' - a‖ ≤ 1 / 16 ∨ T' = T ∧ a' = T ∧ a = -T

/-- **A chain of involutions has trivial kernel.** -/
theorem eq_zero_of_isNeighbour [Finite κ] (σ : Equiv.Perm κ) {T a : κ → Matrix n n ℂ}
    (hT : ∀ j, IsRangeInvolution P (T j)) (ha : ∀ j, IsRangeInvolution P (a j))
    (h : ∀ j, IsNeighbour (T j) (T (σ j)) (a j) (a (σ j))) {v : κ → n → ℂ}
    (hP : ∀ j, P *ᵥ v j = v j)
    (hv : ∀ j, turn (T (σ j)) (a (σ j)) *ᵥ v (σ j) + link (T (σ j)) (a (σ j)) *ᵥ v (σ (σ j)) +
      link (T j) (a j) *ᵥ v j = 0) (j : κ) : v j = 0 := by
  refine eq_zero_of_chain σ (P := P) (t := fun j => turn (T j) (a j))
    (l := fun j => link (T j) (a j)) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
    (fun j => ?_) hP hv j <;> rcases h j with ⟨e, he⟩ | ⟨e, e', e''⟩
  · have e' : T j = -T (σ j) := by rw [e, neg_neg]
    have := (hT (σ j)).norm_site_le (ha (σ j)) (ha j)
    rw [← e', norm_sub_rev (a j)] at this
    linarith
  · have h₁ : link (T j) (T j) * link (T j) (T j) - 24 • P = -(8 • P) := by
      simp only [link, (hT j).sq, (hT j).left, Matrix.mul_add, Matrix.add_mul]
      abel
    have h₂ : ‖P‖ ≤ 1 := (hT j).sq ▸ (norm_mul_le (T j) (T j)).trans
      (mul_le_one₀ (hT j).norm_le (norm_nonneg _) (hT j).norm_le)
    simp only [e, e', e'', turn_self (hT j), link_neg_self (hT j), Matrix.mul_zero, zero_add,
      add_zero, h₁, norm_neg]
    refine norm_nsmul_le.trans ?_
    rw [Nat.cast_ofNat]
    linarith
  · have := (hT j).norm_turn_link_le (ha j) (a (σ j))
    rw [← e] at this
    linarith
  · simp [e'', link_neg_self (hT j)]
  · have := (hT j).norm_link_turn_le (ha j) (a (σ j))
    rw [← e] at this
    linarith
  · simp [e'', link_neg_self (hT j)]
  · have := (hT j).norm_link_mul_link_le (ha j) (ha (σ j))
    rw [← e] at this
    linarith
  · norm_num [e'', link_neg_self (hT j)]
  · have e' : T j = -T (σ j) := by rw [e, neg_neg]
    have := (hT (σ j)).norm_link_mul_link_le (ha (σ j)) (ha j)
    rw [← e', norm_sub_rev (a j)] at this
    linarith
  · norm_num [e'', link_neg_self (hT j)]

end Chain

section Operator

open scoped Matrix.Norms.L2Operator

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The operator of a chain: the anticommuting parts at the sites and the commuting parts between
neighbouring ones. -/
def chainMatrix (σ : Equiv.Perm κ) (T a : κ → Matrix n n ℂ) : Matrix κ κ (Matrix n n ℂ) :=
  of fun i j => (if i = j then turn (T i) (a i) else 0) +
    (if σ i = j then link (T i) (a i) else 0) + if σ j = i then link (T j) (a j) else 0

omit [DecidableEq n] [DecidableEq κ] in
/-- The rows of a matrix of matrices. -/
theorem comp_mulVec (X : Matrix κ κ (Matrix n n ℂ)) (v : κ × n → ℂ) (j : κ) :
    (fun i => (comp κ κ n n ℂ X *ᵥ v) (j, i)) = ∑ k, X j k *ᵥ fun i => v (k, i) := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_prod_type]

/-- The rows of the operator of a chain. -/
theorem chainMatrix_mulVec (σ : Equiv.Perm κ) (T a : κ → Matrix n n ℂ) (v : κ × n → ℂ) (j : κ) :
    (fun i => (comp κ κ n n ℂ (chainMatrix σ T a) *ᵥ v) (σ j, i)) =
      turn (T (σ j)) (a (σ j)) *ᵥ (fun i => v (σ j, i)) +
        link (T (σ j)) (a (σ j)) *ᵥ (fun i => v (σ (σ j), i)) +
          link (T j) (a j) *ᵥ fun i => v (j, i) := by
  have e : ∀ (c : Prop) [Decidable c] (M : Matrix n n ℂ) (w : n → ℂ),
      (if c then M else 0) *ᵥ w = if c then M *ᵥ w else 0 := fun c _ M w => by
    split_ifs <;> simp
  simp only [comp_mulVec, chainMatrix, of_apply, add_mulVec, e, Finset.sum_add_distrib,
    σ.apply_eq_iff_eq, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The anticommuting part anticommutes. -/
theorem mul_turn {P T a : Matrix n n ℂ} (h : IsRangeInvolution P T) (ha : IsRangeInvolution P a) :
    T * turn T a = -(turn T a * T) := by
  have e : ∀ X, T * (T * X) = P * X := fun X => by rw [← Matrix.mul_assoc, h.sq]
  have e' : ∀ X, P * (a * X) = a * X := fun X => by rw [← Matrix.mul_assoc, ha.left]
  simp only [turn, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc,
    e, e', h.sq, ha.right]
  abel

/-- The commuting part commutes. -/
theorem mul_link {P T a : Matrix n n ℂ} (h : IsRangeInvolution P T) (ha : IsRangeInvolution P a) :
    T * link T a = link T a * T := by
  have e : ∀ X, T * (T * X) = P * X := fun X => by rw [← Matrix.mul_assoc, h.sq]
  have e' : ∀ X, P * (a * X) = a * X := fun X => by rw [← Matrix.mul_assoc, ha.left]
  simp only [link, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, e, e', h.sq, ha.right]
  abel

/-- The operator of a chain anticommutes with the gradation by the involutions `T`. -/
theorem diagonal_mul_chainMatrix (σ : Equiv.Perm κ) {P : Matrix n n ℂ} {T a : κ → Matrix n n ℂ}
    (hT : ∀ j, IsRangeInvolution P (T j)) (ha : ∀ j, IsRangeInvolution P (a j))
    (h : ∀ j, IsNeighbour (T j) (T (σ j)) (a j) (a (σ j))) :
    diagonal T * chainMatrix σ T a = -(chainMatrix σ T a * diagonal T) := by
  have h₁ : ∀ j, T j * link (T j) (a j) = -(link (T j) (a j) * T (σ j)) := fun j => by
    rcases h j with ⟨e, -⟩ | ⟨-, -, e⟩
    · rw [e, mul_link (hT j) (ha j), Matrix.mul_neg, neg_neg]
    · rw [e, link_neg_self (hT j), Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have h₂ : ∀ j, T (σ j) * link (T j) (a j) = -(link (T j) (a j) * T j) := fun j => by
    rcases h j with ⟨e, -⟩ | ⟨-, -, e⟩
    · rw [e, ← mul_link (hT j) (ha j), Matrix.neg_mul]
    · rw [e, link_neg_self (hT j), Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  ext1 i j
  rw [diagonal_mul, Matrix.neg_apply, mul_diagonal, chainMatrix, of_apply, Matrix.mul_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, neg_add, neg_add]
  congr 1
  · congr 1
    · split_ifs with hij
      · rw [← hij, mul_turn (hT i) (ha i)]
      · rw [Matrix.mul_zero, Matrix.zero_mul, neg_zero]
    · split_ifs with hij
      · rw [← hij, h₁]
      · rw [Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  · split_ifs with hij
    · rw [← hij, h₂]
    · rw [Matrix.mul_zero, Matrix.zero_mul, neg_zero]

end Operator

end RefinedNotions.InvolutionChain

end
