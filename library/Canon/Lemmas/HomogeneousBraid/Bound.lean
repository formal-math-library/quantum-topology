/-
Finiteness of the states of bounded order.
-/
import Canon.Lemmas.HomogeneousBraid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The labels of a state are bounded by its order

Seen from the right, the change of a label at every crossing is bounded below by a bound for the
order and for the positions further right; the changes at one position add up to zero, so they
are bounded above as well.

* `HomogeneousBraid.exists_forall_le_of_stateOrder_le`: finitely many states of bounded order.
* `HomogeneousBraid.exists_coeff_stateSum_eq`: every coefficient of the state sum is constant in
  large boxes.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open MelvinMorton

/-- A cyclic sequence of integers with steps at least `-E` has entries at distance at most
`n * n * E` from each other, `n` the number of steps. -/
theorem abs_sub_le_of_cyclic {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : f (Fin.last n) = f 0) {E : ℤ}
    (hE : 0 ≤ E) (h : ∀ i : Fin n, -E ≤ f i.succ - f i.castSucc) (i j : Fin (n + 1)) :
    |f i - f j| ≤ 2 * (n * (n * E)) := by
  have hzero : ∑ i : Fin n, (f i.succ - f i.castSucc) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ f
    have h2 := Fin.sum_univ_castSucc f
    rw [hf] at h2
    linarith
  have hup : ∀ i : Fin n, |f i.succ - f i.castSucc| ≤ n * E := by
    intro i
    have h1 := Finset.single_le_sum
      (f := fun i : Fin n => f i.succ - f i.castSucc + E)
      (fun k _ => by linarith [h k]) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, hzero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have hn : (1 : ℤ) ≤ n := by exact_mod_cast i.pos
    have h2 : E ≤ n * E := le_mul_of_one_le_left hE hn
    rw [abs_le]
    constructor <;> linarith [h i]
  have hfrom : ∀ i : Fin (n + 1), |f i - f 0| ≤ (i : ℕ) * (n * E) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ k ih =>
      have h3 := abs_add_le (f k.succ - f k.castSucc) (f k.castSucc - f 0)
      rw [sub_add_sub_cancel] at h3
      have h4 := hup k
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      push_cast
      linarith
  have hle : ∀ i : Fin (n + 1), |f i - f 0| ≤ n * (n * E) := fun i =>
    (hfrom i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Fin.is_le i) (by positivity))
  have h5 := abs_sub_le (f i) (f 0) (f j)
  have h6 := hle i
  have h7 := hle j
  rw [abs_sub_comm] at h7
  linarith

/-- An admissible crossing changes the sum of the labels at its two positions by zero and
leaves the other positions alone. -/
theorem Admissible.left_add_right {ι : Type*} {inv : ι → Bool} {c : Crossing ι} {x y : ι → ℤ}
    (h : Admissible inv c x y) : y c.left + y c.right = x c.left + x c.right := by
  have h1 := h.conserved
  unfold src tgt at h1
  cases hc : c.pos <;> simp only [hc, Bool.false_eq_true, if_false, if_true] at h1 <;> linarith

/-- An admissible crossing keeps the labels at positions other than its two. -/
theorem Admissible.eq_of_ne {ι : Type*} {inv : ι → Bool} {c : Crossing ι} {x y : ι → ℤ}
    (h : Admissible inv c x y) {j : ι} (hl : j ≠ c.left) (hr : j ≠ c.right) : y j = x j := by
  refine h.off j ?_ ?_
  · unfold src
    split_ifs
    exacts [hl, hr]
  · unfold tgt
    split_ifs
    exacts [hr, hl]

/-- An admissible crossing keeps the sum of all labels. -/
theorem Admissible.sum_eq {ι : Type*} [Fintype ι] {inv : ι → Bool} {c : Crossing ι}
    {x y : ι → ℤ} (h : Admissible inv c x y) : ∑ j, y j = ∑ j, x j := by
  classical
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ {c.left, c.right}) fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [h.eq_of_ne hj.1 hj.2, sub_self],
    Finset.sum_pair c.ne]
  linarith [h.left_add_right]

/-- The label of a natural number is at distance at most one from it or its negative. -/
theorem natCast_le_abs_label {ι : Type*} (inv : ι → Bool) (r : ι → ℕ) (j : ι) :
    (r j : ℤ) ≤ |label inv r j| := by
  unfold label
  split_ifs
  · rw [abs_of_neg (by omega)]
    omega
  · exact le_abs_self _

variable {m : ℕ} {w : List (Crossing (Fin (m + 1)))} {inv : Fin (m + 1) → Bool}

/-- **Finiteness.**  For a word of crossings of neighbours that uses every column, the states of
order at most `D` have bounded labels. -/
theorem exists_forall_le_of_stateOrder_le (hinv : IsInvertedSet inv w 0)
    (hadj : ∀ c ∈ w, (c.right : ℕ) = c.left + 1)
    (huse : ∀ j : Fin (m + 1), j ≠ 0 → ∃ c ∈ w, c.right = j) (D : ℕ) :
    ∃ M, ∀ r, IsState inv w 0 r → stateOrder inv w r ≤ D → ∀ i j, r i j ≤ M := by
  set n := w.length with hn
  suffices key : ∀ k : ℕ, ∃ B : ℕ, ∀ r, IsState inv w 0 r → stateOrder inv w r ≤ D →
      ∀ i, ∀ j : Fin (m + 1), j ≠ 0 → m + 1 ≤ j + k → |label inv (r i) j| ≤ B by
    obtain ⟨B, hB⟩ := key (m + 1)
    refine ⟨2 * (m + 1) * B, fun r hr hD i j => ?_⟩
    have hall : ∀ i, ∀ j : Fin (m + 1), j ≠ 0 → |label inv (r i) j| ≤ B :=
      fun i j hj => hB r hr hD i j hj (by omega)
    have hsum : ∀ i, ∑ j, label inv (r i) j = ∑ j, label inv (r 0) j := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ k ih => rw [(hr.2.2 k).sum_eq, ih]
    have h0 : label inv (r 0) 0 = 0 := by simp [label, hinv.base, hr.2.1]
    have h1 := hsum i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h0, zero_add] at h1
    have h2 : ∀ i, |∑ k : Fin m, label inv (r i) k.succ| ≤ m * B := fun i =>
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ => hall i k.succ (Fin.succ_ne_zero k)).trans (by simp))
    have h4 : (r i j : ℤ) ≤ 2 * (m + 1) * B := by
      refine (natCast_le_abs_label inv (r i) j).trans ?_
      rcases eq_or_ne j 0 with rfl | hj
      · have := h2 i
        have := h2 0
        rw [abs_le] at *
        constructor <;> nlinarith [(Nat.cast_nonneg B : (0 : ℤ) ≤ B)]
      · exact (hall i j hj).trans (by nlinarith [(Nat.cast_nonneg B : (0 : ℤ) ≤ B)])
    exact_mod_cast h4
  intro k
  induction k with
  | zero => exact ⟨0, fun r _ _ i j _ hjk => absurd hjk (by omega)⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨D + B + 2 * (n * (n * (D + 2 * B))), fun r hr hD i j hj hjk => ?_⟩
    by_cases hjk' : m + 1 ≤ j + k
    · refine (hB r hr hD i j hj hjk').trans ?_
      push_cast
      have h1 : (0 : ℤ) ≤ 2 * (n * (n * ((D : ℤ) + 2 * B))) := by positivity
      linarith [(Nat.cast_nonneg D : (0 : ℤ) ≤ D)]
    have hord : ∀ u : Fin n,
        order (w.get u) (label inv (r u.castSucc)) (label inv (r u.succ)) ≤ D := fun u =>
      (Finset.single_le_sum (f := fun u : Fin w.length =>
        order (w.get u) (label inv (r u.castSucc)) (label inv (r u.succ)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans hD
    -- the bound for the order at a crossing on the left of the position
    have hanchor : ∀ u : Fin n, (w.get u).right = j →
        (|label inv (r u.castSucc) j| ≤ D ∨ |label inv (r u.succ) j| ≤ D) ∧
          -((D : ℤ) + 2 * B) ≤ label inv (r u.succ) j - label inv (r u.castSucc) j := by
      intro u hu
      have h1 := hord u
      have h2 := hinv.right_eq _ (List.get_mem w u)
      rw [hu] at h2
      unfold order tgt src at h1
      cases hp : (w.get u).pos
      · simp only [hp, Bool.false_eq_true, if_false, hu, Bool.not_false] at h1 h2
        simp only [label, h2, if_true] at h1 ⊢
        constructor
        · right
          rw [abs_of_neg (by omega)]
          omega
        · omega
      · simp only [hp, if_true, hu, Bool.not_true] at h1 h2
        simp only [label, h2, Bool.false_eq_true, if_false] at h1 ⊢
        constructor
        · left
          rw [abs_of_nonneg (by omega)]
          omega
        · omega
    have hstep : ∀ u : Fin n, -((D : ℤ) + 2 * B) ≤
        label inv (r u.succ) j - label inv (r u.castSucc) j := by
      intro u
      by_cases hr' : (w.get u).right = j
      · exact (hanchor u hr').2
      by_cases hl : (w.get u).left = j
      · have h1 := hadj _ (List.get_mem w u)
        rw [hl] at h1
        have h2 : (w.get u).right ≠ 0 := by
          intro e
          rw [e] at h1
          simp at h1
        have h3 := hB r hr hD u.castSucc _ h2 (by omega)
        have h4 := hB r hr hD u.succ _ h2 (by omega)
        have h5 := (hr.2.2 u).left_add_right
        rw [hl] at h5
        rw [abs_le] at h3 h4
        omega
      · rw [(hr.2.2 u).eq_of_ne (Ne.symm hl) (Ne.symm hr'), sub_self]
        omega
    obtain ⟨c, hc, hcj⟩ := huse j hj
    obtain ⟨u, hu⟩ := List.mem_iff_get.mp hc
    have hdist := abs_sub_le_of_cyclic (fun i => label inv (r i) j)
      (by simp only [hr.1]) (by positivity) hstep
    have htri : ∀ i', |label inv (r i) j| ≤ |label inv (r i') j| +
        2 * (n * (n * ((D : ℤ) + 2 * B))) := by
      intro i'
      have h1 := hdist i i'
      have h2 := abs_sub_abs_le_abs_sub (label inv (r i) j) (label inv (r i') j)
      linarith
    push_cast
    rcases (hanchor u (hu ▸ hcj)).1 with h | h
    · linarith [htri u.castSucc, (Nat.cast_nonneg B : (0 : ℤ) ≤ B)]
    · linarith [htri u.succ, (Nat.cast_nonneg B : (0 : ℤ) ≤ B)]

variable {S : Type*} [CommRing S]

/-- The weight of a state is divisible by the power of `t` of its order. -/
theorem X_pow_stateOrder_dvd_stateWeight {ι : Type*} [Fintype ι] (Q : Sˣ) (inv : ι → Bool)
    (w : List (Crossing ι)) (o : ι) (r : Fin (w.length + 1) → ι → ℕ) :
    PowerSeries.X ^ stateOrder inv w r ∣ stateWeight Q inv w o r := by
  unfold stateWeight
  split_ifs with h
  · rw [stateOrder, ← Finset.prod_pow_eq_pow_sum]
    refine Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_) _
    exact Dvd.dvd.mul_right (dvd_mul_left _ _) _
  · exact dvd_zero _

/-- Every coefficient of the state sum is constant in large boxes. -/
theorem exists_coeff_stateSum_eq (hinv : IsInvertedSet inv w 0)
    (hadj : ∀ c ∈ w, (c.right : ℕ) = c.left + 1)
    (huse : ∀ j : Fin (m + 1), j ≠ 0 → ∃ c ∈ w, c.right = j) (Q : Sˣ) (i : ℕ) :
    ∃ M₀, ∀ M, M₀ ≤ M → PowerSeries.coeff i (stateSum Q inv w 0 M) =
      PowerSeries.coeff i (stateSum Q inv w 0 M₀) := by
  obtain ⟨M₀, hM₀⟩ := exists_forall_le_of_stateOrder_le hinv hadj huse i
  refine ⟨M₀, fun M hM => ?_⟩
  rw [stateSum, stateSum, map_sum, map_sum]
  refine (Finset.sum_subset ?_ fun r _ hr => ?_).symm
  · intro r hr
    simp only [stateBox, Fintype.mem_piFinset, Finset.mem_range] at hr ⊢
    exact fun a b => lt_of_lt_of_le (hr a b) (by omega)
  · by_cases hs : IsState inv w 0 r ∧ stateOrder inv w r ≤ i
    · refine absurd ?_ hr
      simp only [stateBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
      exact hM₀ r hs.1 hs.2
    · rcases not_and_or.mp hs with hs | hs
      · simp [stateWeight, hs]
      · exact PowerSeries.X_pow_dvd_iff.mp (X_pow_stateOrder_dvd_stateWeight Q inv w 0 r) i
          (not_le.mp hs)

end HomogeneousBraid
