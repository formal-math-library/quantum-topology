/-
The entries of the matrices of the vector representation and the weights they join.
-/
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.Weights
import Canon.Lemmas.Hopf.FRT.VectorRep.Classical

/-!
# The nonzero entries of the vector representation

* `FurtherTheory.ClassicalRMatrix.vectorWeight_injective`: the weights are distinct.
* `FurtherTheory.ClassicalRMatrix.vectorE_shift`: a nonzero entry of `E i` raises the index and
  the weight by the simple root, and the opposite entry of `F i` is nonzero.
* `FurtherTheory.ClassicalRMatrix.exists_vectorE_ne_zero`: only the last vector is killed by
  every `E i`.
* `FurtherTheory.ClassicalRMatrix.coordinate_injective`: the coordinates are distinct.
-/

open Matrix

namespace FurtherTheory.ClassicalRMatrix

open ClassicalSeries (A B C D)

variable {S : ClassicalSeries} {n : ℕ}

/-- The coordinates of a weight of the vector representation have absolute value at most `1`. -/
theorem vectorWeight_bound (a : Fin (S.dim n)) (l : Fin n) :
    -1 ≤ S.vectorWeight n a l ∧ S.vectorWeight n a l ≤ 1 := by
  simp only [ClassicalSeries.vectorWeight]
  split_ifs <;> omega

/-- A simple root is not zero. -/
theorem simpleRoot_ne_zero (hn : S.minParam ≤ n) (i : Fin (S.rank n)) :
    S.simpleRoot n i ≠ 0 := by
  intro h
  have := simpleRoot_independent hn (c := Pi.single i 1) fun l => by
    simp [Pi.single_apply, ite_mul, congrFun h l]
  simpa using congrFun this i

/-- The weights of the vector representation are distinct. -/
theorem vectorWeight_injective (hn : S.minParam ≤ n) {a b : Fin (S.dim n)}
    (h : ∀ l, S.vectorWeight n a l = S.vectorWeight n b l) : a = b := by
  suffices key : ∀ x y : Fin (S.dim n), (∀ l, S.vectorWeight n x l = S.vectorWeight n y l) →
      (x.rev : ℕ) < n ∨ S ≠ A ∧ (x : ℕ) < n → x = y by
    by_cases ha : (a.rev : ℕ) < n ∨ S ≠ A ∧ (a : ℕ) < n
    · exact key a b h ha
    by_cases hb : (b.rev : ℕ) < n ∨ S ≠ A ∧ (b : ℕ) < n
    · exact (key b a (fun l => (h l).symm) hb).symm
    simp only [Fin.val_rev] at ha hb
    have := a.isLt
    have := b.isLt
    refine Fin.ext ?_
    rcases eq_or_ne S A with rfl | hS
    · have hN : A.dim n = n := rfl
      exact absurd (Or.inl (show A.dim n - ((a : ℕ) + 1) < n by omega)) ha
    · rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
        simp only [ClassicalSeries.dim] at * <;> simp_all <;> omega
  intro x y hxy hx
  have := x.isLt
  have := y.isLt
  rcases hx with hx | ⟨hS, hx⟩
  · have e := hxy ⟨x.rev, hx⟩
    simp only [ClassicalSeries.vectorWeight, if_true, Fin.val_rev] at e hx ⊢
    refine Fin.ext ?_
    rcases eq_or_ne S A with rfl | hS
    · simp only [ne_eq, not_true, false_and, if_false, sub_zero] at e
      split_ifs at e <;> omega
    · have := ClassicalSeries.two_mul_le_dim (n := n) hS
      simp only [hS, ne_eq, not_false_eq_true, true_and] at e
      split_ifs at e <;> omega
  · have e := hxy ⟨x, hx⟩
    have := ClassicalSeries.two_mul_le_dim (n := n) hS
    simp only [ClassicalSeries.vectorWeight, hS, ne_eq, not_false_eq_true, true_and, if_true,
      Fin.val_rev] at e ⊢
    refine Fin.ext ?_
    split_ifs at e <;> omega

variable {k : Type*} [Field k] {t : kˣ}

/-- The positions of the nonzero entries of `E i`. -/
theorem vectorE_position (hn : S.minParam ≤ n) {i : Fin (S.rank n)} {r a : Fin (S.dim n)}
    (h : S.vectorE n t i r a ≠ 0) :
    ((i : ℕ) + 1 < n ∧ ((r : ℕ) + i + 1 = S.dim n ∧ (a : ℕ) + i + 2 = S.dim n ∨
        S ≠ A ∧ (r : ℕ) = i + 1 ∧ (a : ℕ) = i)) ∨
      (i : ℕ) + 1 = n ∧
        (S = B ∧ ((r : ℕ) = n ∧ (a : ℕ) + 1 = n ∨ (r : ℕ) = n + 1 ∧ (a : ℕ) = n) ∨
          S = C ∧ (r : ℕ) = n ∧ (a : ℕ) + 1 = n ∨
          S = D ∧ ((r : ℕ) = n ∧ (a : ℕ) + 2 = n ∨ (r : ℕ) = n + 1 ∧ (a : ℕ) + 1 = n)) := by
  have hi := i.isLt
  have hr := r.isLt
  have ha := a.isLt
  rcases eq_or_ne S A with rfl | hS
  · have := lt_of_rankIndex_A i
    simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt, if_pos this, if_true,
      Matrix.of_apply] at h
    have hN : A.dim n = n := rfl
    refine Or.inl ⟨this, Or.inl ?_⟩
    by_contra hc
    exact h (if_neg fun e => hc (by omega))
  · have hN := ClassicalSeries.two_mul_le_dim (n := n) hS
    have := ClassicalSeries.lt_of_rankIndex hS i
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt this) with he | hlt
    · refine Or.inr ⟨he, ?_⟩
      rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
        simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt, ClassicalSeries.minParam,
          if_neg (show ¬(i : ℕ) + 1 < n by omega), Matrix.sub_apply, Matrix.smul_apply,
          Matrix.of_apply] at h hn ⊢ <;>
        split_ifs at h <;> simp at h ⊢ <;> omega
    · refine Or.inl ⟨hlt, ?_⟩
      simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt, if_pos hlt, if_neg hS,
        Matrix.sub_apply, Matrix.of_apply] at h
      split_ifs at h <;> simp [hS] at h ⊢ <;> omega

/-- A nonzero entry of `E i` raises the index and adds the simple root to the weight. -/
theorem vectorE_shift (hn : S.minParam ≤ n) {i : Fin (S.rank n)} {r a : Fin (S.dim n)}
    (h : S.vectorE n t i r a ≠ 0) :
    a < r ∧ ∀ l, S.vectorWeight n r l = S.vectorWeight n a l + S.simpleRoot n i l := by
  have := i.isLt
  have := r.isLt
  have := a.isLt
  rcases vectorE_position hn h with
    ⟨hi, hp⟩ | ⟨hi, ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩⟩
  · refine ⟨Fin.lt_def.2 (by rcases hp with hp | hp <;> omega), fun l => ?_⟩
    have := l.isLt
    simp only [ClassicalSeries.vectorWeight, ClassicalSeries.simpleRoot_of_lt hi, Fin.val_rev]
    rcases eq_or_ne S A with rfl | hS
    · simp only [ne_eq, not_true, false_and, if_false, or_false] at hp ⊢
      split_ifs <;> omega
    · have := ClassicalSeries.two_mul_le_dim (n := n) hS
      simp only [hS, ne_eq, not_false_eq_true, true_and] at hp ⊢
      rcases hp with hp | hp <;> split_ifs <;> omega
  all_goals
    refine ⟨Fin.lt_def.2 (by omega), fun l => ?_⟩
    have := l.isLt
    simp only [ClassicalSeries.vectorWeight, ClassicalSeries.simpleRoot, Fin.val_rev,
      if_neg (show ¬(i : ℕ) + 1 < n by omega), ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    simp only [ClassicalSeries.dim, ClassicalSeries.rank, ClassicalSeries.minParam] at *
    split_ifs <;> omega

/-- The entry of `F i` opposite to a nonzero entry of `E i` is nonzero, and conversely. -/
theorem vectorF_ne_zero_iff (ht : t ^ 4 ≠ 1) (i : Fin (S.rank n)) (a r : Fin (S.dim n)) :
    S.vectorF n t i a r ≠ 0 ↔ S.vectorE n t i r a ≠ 0 := by
  rw [ClassicalSeries.vectorF]
  split_ifs with h
  · obtain ⟨rfl, hi⟩ := h
    have ht2 : (t : k) + ↑t⁻¹ ≠ 0 := fun e => ht (Units.ext (by
      have h1 : (t : k) * t + 1 = 0 := by linear_combination (t : k) * e - t.mul_inv
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      linear_combination ((t : k) ^ 2 - 1) * h1))
    simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt,
      if_neg (show ¬(i : ℕ) + 1 < n by omega), Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      smul_eq_mul, mul_ne_zero_iff, ht2, ne_eq, not_false_eq_true, true_and]
    have := a.isLt
    have := r.isLt
    split_ifs <;> simp <;> omega
  · rw [Matrix.transpose_apply]

/-- Only the last vector is killed by every `E i`. -/
theorem exists_vectorE_ne_zero (hn : S.minParam ≤ n) (t : kˣ) {a : Fin (S.dim n)}
    (ha : (a : ℕ) + 1 < S.dim n) : ∃ i r, S.vectorE n t i r a ≠ 0 := by
  rcases eq_or_ne S A with rfl | hS
  · have hN : A.dim n = n := rfl
    refine ⟨⟨n - 2 - a, by simp only [ClassicalSeries.rank]; omega⟩, ⟨a + 1, ha⟩, ?_⟩
    simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt, if_true]
    rw [if_pos (show n - 2 - (a : ℕ) + 1 < n by omega), Matrix.of_apply,
      if_pos (And.intro (show (a : ℕ) + 1 = A.dim n - 1 - (n - 2 - a) by omega)
        (show (a : ℕ) = A.dim n - 2 - (n - 2 - a) by omega))]
    exact one_ne_zero
  have hN := ClassicalSeries.two_mul_le_dim (n := n) hS
  have hN' : S.dim n ≤ 2 * n + 1 := by
    rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
      simp [ClassicalSeries.dim]
  have hr := ClassicalSeries.rank_eq (n := n) hS
  by_cases h1 : (a : ℕ) + 1 < n
  · refine ⟨⟨a, by omega⟩, ⟨a + 1, by omega⟩, ?_⟩
    simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt, if_pos h1, if_neg hS,
      Matrix.sub_apply, Matrix.of_apply]
    rw [if_pos ⟨trivial, trivial⟩, if_neg (by omega), sub_zero]
    exact one_ne_zero
  by_cases h2 : S.dim n < (a : ℕ) + n + 1
  · refine ⟨⟨S.dim n - 2 - a, by omega⟩, ⟨a + 1, ha⟩, ?_⟩
    simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt,
      if_pos (show S.dim n - 2 - (a : ℕ) + 1 < n by omega), if_neg hS, Matrix.sub_apply,
      Matrix.of_apply]
    rw [if_neg (by omega), if_pos (by omega), zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  refine ⟨⟨n - 1, by omega⟩, ?_⟩
  rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
    simp only [ClassicalSeries.minParam] at * <;>
    simp only [ClassicalSeries.vectorE, ClassicalSeries.unitAt,
      if_neg (show ¬n - 1 + 1 < n by omega)]
  · have hd : B.dim n = 2 * n + 1 := rfl
    rcases eq_or_ne (a : ℕ) n with h | h
    · refine ⟨⟨n + 1, by omega⟩, ?_⟩
      simp [h, show n ≠ n - 1 by omega]
    · refine ⟨⟨n, by omega⟩, ?_⟩
      simp [show (a : ℕ) = n - 1 by omega]
  · have hd : C.dim n = 2 * n := rfl
    refine ⟨⟨n, by omega⟩, ?_⟩
    simp [show (a : ℕ) = n - 1 by omega]
  · have hd : D.dim n = 2 * n := rfl
    refine ⟨⟨n + 1, by omega⟩, ?_⟩
    simp [show (a : ℕ) = n - 1 by omega]

/-- A weight of the vector representation is determined by its coordinates. -/
theorem coordinate_injective (hn : S.minParam ≤ n) {a b : Fin (S.dim n)}
    (h : coordinate S n a = coordinate S n b) : a = b := by
  obtain ⟨u, hu⟩ := exists_rootCoeff hn a
  obtain ⟨v, hv⟩ := exists_rootCoeff hn b
  have hs : (S.scale : ℤ) ≠ 0 := by
    rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.scale]
  have hf : rootFactor S n ≠ 0 := by
    rcases eq_or_ne S A with rfl | hS
    · simp only [ClassicalSeries.minParam] at hn
      simp [rootFactor]; omega
    · simp [rootFactor, hS]
  set w : Fin n → ℤ := fun l => S.vectorWeight n a l - S.vectorWeight n b l with hw
  have hroot : ∀ i, S.simpleRoot n i ⬝ᵥ w = 0 := fun i => by
    have e := congrArg (fun z => ((S.cartanDatum n).d i : ℤ) * z i) h
    simp only [d_mul_coordinate hn, ClassicalSeries.rootWeightPairing] at e
    rw [show w = S.vectorWeight n a - S.vectorWeight n b from rfl, dotProduct_sub,
      mul_left_cancel₀ hs e, sub_self]
  have hspan : ∀ l, rootFactor S n * w l = ∑ i, (u i - v i) * S.simpleRoot n i l := fun l => by
    simp only [sub_mul, Finset.sum_sub_distrib, hu, hv, rootTarget, hw]
    ring
  have h0 : ∑ l, rootFactor S n * (w l * w l) = 0 := by
    simp only [← mul_assoc, hspan, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show ∑ l, S.simpleRoot n i l * w l = 0 from hroot i, mul_zero]
  rw [← Finset.mul_sum, mul_eq_zero, or_iff_right hf] at h0
  refine vectorWeight_injective hn fun l => sub_eq_zero.1 (mul_self_eq_zero.1 ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_self_nonneg (w m)).1 h0 l
    (Finset.mem_univ l)

/-- A nonzero entry of `E i` adds the simple root to the coordinates. -/
theorem coordinate_shift (hn : S.minParam ≤ n) {i : Fin (S.rank n)} {r a : Fin (S.dim n)}
    (h : S.vectorE n t i r a ≠ 0) :
    coordinate S n r = coordinate S n a + (S.cartanDatum n).simpleRoot i := by
  funext j
  have hd : ((S.cartanDatum n).d j : ℤ) ≠ 0 := by exact_mod_cast ((S.cartanDatum n).d_pos j).ne'
  refine mul_left_cancel₀ hd ?_
  rw [Pi.add_apply, mul_add, d_mul_coordinate hn, d_mul_coordinate hn,
    QuantumGroup.CartanDatum.simpleRoot, form_eq hn]
  simp only [ClassicalSeries.rootWeightPairing, dotProduct, (vectorE_shift hn h).2, mul_add,
    Finset.sum_add_distrib]

/-- There are no three steps along one simple root. -/
theorem no_triple (hn : S.minParam ≤ n) {i : Fin (S.rank n)} {a b c e : Fin (S.dim n)}
    (h₁ : S.vectorE n t i b a ≠ 0) (h₂ : S.vectorE n t i c b ≠ 0)
    (h₃ : S.vectorE n t i e c ≠ 0) : False := by
  refine simpleRoot_ne_zero hn i (funext fun l => ?_)
  have := (vectorE_shift hn h₁).2 l
  have := (vectorE_shift hn h₂).2 l
  have := (vectorE_shift hn h₃).2 l
  have := vectorWeight_bound a l
  have := vectorWeight_bound e l
  simp only [Pi.zero_apply]
  omega

end FurtherTheory.ClassicalRMatrix
