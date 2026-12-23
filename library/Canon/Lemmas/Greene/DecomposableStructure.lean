/-
Just right standard bases of changemaker lattices that split as two linear lattices.
-/
import Canon.Lemmas.Greene.JustRightGraph

/-!
# The shape of a disconnected just right standard basis

Proposition 5.7 of Greene's paper on the lens space realisation problem, in the form used in the
later sections: an initial segment of a standard basis with disconnected intersection graph is
made by expansions from one of the bases `A_{s,m}`, `B_m`, `C_{s,m}` or from the empty basis, the
latter meaning from the first vector of norm at least three.

## Main definitions

* `Greene.JustRight.SmallBelow`, `IsExpandedFrom`, `IsBaseA`, `IsBaseB`, `IsBaseC`.
* `Greene.JustRight.IsDecomposableShape`: the four kinds of basis.

## Main statements

* `Greene.JustRight.IsIntersectionGraph.isDecomposableShape`: Proposition 5.7.
-/

namespace Greene.JustRight

variable (low : ℕ → ℕ)

/-- The vectors of index below `s` have norm two. -/
def SmallBelow (s : ℕ) : Prop := ∀ j, 1 ≤ j → j < s → low j + 1 = j

/-- The vectors of index in `(m, n]` are expansions. -/
def IsExpandedFrom (m n : ℕ) : Prop := ∀ j, m < j → j ≤ n → IsExpansion low j

/-- The base `A_{s,m}`. -/
def IsBaseA (s m : ℕ) : Prop :=
  s + 1 < m ∧ low s = 0 ∧ low (s + 1) + 1 = s ∧ low m + 1 = s ∧
    ∀ j, s + 1 < j → j < m → low j + 1 = j

/-- The base `B_m`. -/
def IsBaseB (m : ℕ) : Prop :=
  2 < m ∧ low 2 = 0 ∧ low m = 0 ∧ ∀ j, 2 < j → j < m → low j + 1 = j

/-- The base `C_{s,m}`. -/
def IsBaseC (s m : ℕ) : Prop :=
  s + 1 < m ∧ low s = 0 ∧ low m = s ∧ ∀ j, s < j → j < m → low j + 1 = j

/-- A basis of `n` vectors built by expansions from `A_{s,m}`, `B_m`, `C_{s,m}` or from the empty
basis. -/
def IsDecomposableShape (n : ℕ) : Prop :=
  ∃ s, 2 ≤ s ∧ s ≤ n ∧ SmallBelow low s ∧ low s = 0 ∧
    (IsExpandedFrom low s n ∨ ∃ m, m ≤ n ∧
      (IsBaseA low s m ∨ (s = 2 ∧ IsBaseB low m) ∨ IsBaseC low s m) ∧ IsExpandedFrom low m n)

variable {low}

namespace IsIntersectionGraph

variable {n : ℕ}

/-- Without vectors of norm at least three the graph is connected. -/
theorem reach_of_all_small (h : IsIntersectionGraph low n)
    (hall : ∀ j, 1 ≤ j → j ≤ n → low j + 1 = j) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) : Reach low n i j := by
  have := h.low_lt i hi hin
  have key : ∀ x, 1 ≤ x → x ≤ n → Reach low n x 1 := fun x hx hxn =>
    reach_of_run le_rfl x hx hxn fun y hy hyx => hall y (by omega) (hyx.trans hxn)
  exact (key i hi hin).trans (key j hj hjn).symm

/-- A disconnected graph has a first vector of norm at least three, not connected to `1`, with
first support index `0`. -/
theorem exists_first_of_disconnected (h : IsIntersectionGraph low n)
    (hd : ¬ ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → Reach low n i j) :
    ∃ s, 2 ≤ s ∧ s ≤ n ∧ SmallBelow low s ∧ low s = 0 ∧ ¬ Reach low n 1 s := by
  rcases h.exists_first_big with hall | ⟨s, hs2, hsn, hs, hbelow⟩
  · exact absurd (fun i j => h.reach_of_all_small hall) hd
  · have hr : ¬ Reach low n 1 s := fun hr =>
      hd fun i j => h.reach_of_reach_one_first hs hbelow hr le_rfl
    refine ⟨s, hs2, hsn, hbelow, (h.low_first hsn hs hbelow).resolve_right fun he => hr ?_, hr⟩
    exact .of_adj (adj_of_lt (by omega) (Or.inl he)) le_rfl (by omega) (by omega) hsn

/-- In a disconnected graph two smaller neighbours of an index are adjacent. -/
theorem adj_of_disconnected (h : IsIntersectionGraph low n) {s : ℕ}
    (hs : Big low s) (hbelow : SmallBelow low s) (hr : ¬ Reach low n 1 s) {j a b : ℕ}
    (hjn : j ≤ n) (ha : 1 ≤ a) (haj : a < j) (hb : 1 ≤ b) (hbj : b < j) (hab : a ≠ b)
    (hja : Adj low j a) (hjb : Adj low j b) : Adj low a b := by
  refine h.adj_of_reach j a b hjn ha haj hb hbj hab hja hjb ?_
  have join : Reach low n a b := (Reach.of_adj hja.symm ha (by omega) (by omega) hjn).trans
    (Reach.of_adj hjb (by omega) hjn hb (by omega))
  rcases h.reach_one_or_first hs hbelow a ha (by omega) with ha' | ha' <;>
    rcases h.reach_one_or_first hs hbelow b hb (by omega) with hb' | hb'
  · exact (ha'.mono (by omega)).trans (hb'.mono (by omega)).symm
  · exact absurd (((ha'.mono (by omega)).symm.trans join).trans (hb'.mono (by omega))) hr
  · exact absurd (((hb'.mono (by omega)).symm.trans join.symm).trans (ha'.mono (by omega))) hr
  · exact (ha'.mono (by omega)).trans (hb'.mono (by omega)).symm

/-- Lemmas 5.3 and 5.4: an index is an expansion or ends one of the three bases. -/
theorem expansion_or_base (h : IsIntersectionGraph low n) {s : ℕ} (hs2 : 2 ≤ s)
    (hbelow : SmallBelow low s) (hs0 : low s = 0) (hr : ¬ Reach low n 1 s) {j : ℕ}
    (hsj : s < j) (hjn : j ≤ n) :
    IsExpansion low j ∨ IsBaseA low s j ∨ (s = 2 ∧ IsBaseB low j) ∨ IsBaseC low s j := by
  rcases h.small_or_big (by omega) hjn with hsmall | hbig
  · exact Or.inl (Or.inl hsmall)
  have hs : Big low s := by simp only [Big]; omega
  simp only [Big] at hbig
  rcases Nat.eq_zero_or_pos (low j) with h0 | hpos
  · have hp := h.pairing s j (by omega) hsj hjn (by omega) (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_, h0, fun i hi hij => ?_⟩))
    · rw [show (2 : ℕ) = s by omega, hs0]
    rcases h.small_or_big (by omega) (by omega : i ≤ n) with hsm | hbi
    · exact hsm
    exfalso
    simp only [Big] at hbi
    have hjs : Adj low j s := (adj_of_lt hsj (Or.inr ⟨by omega, hs⟩)).symm
    have hji : Adj low j i := (adj_of_lt hij (Or.inr ⟨by omega, hbi⟩)).symm
    exact h.no_heavy_triangle s i j (by omega) (by omega) hij hjn hs hbi hbig
      (h.adj_of_disconnected hs hbelow hr hjn (by omega) hsj (by omega) hij (by omega)
        hjs hji) hjs.symm hji.symm
  · have hjI : Adj low j (low j) := (adj_low (h.low_lt j (by omega) hjn)).symm
    have htri : ∀ i, low j + 2 ≤ i → i < j → low i + 2 ≤ i →
        low j + 1 = s ∧ i = s + 1 ∧ low i = low j := by
      intro i hi hij hbi
      have hji : Adj low j i := (adj_of_lt hij (Or.inr ⟨hi, hbi⟩)).symm
      obtain ⟨-, h2, -, h4, h5⟩ := h.of_triangle hpos (by omega : low j < i) hij hjn
        (h.adj_of_disconnected hs hbelow hr hjn hpos (by omega) (by omega) hij (by omega)
          hjI hji) hjI.symm hji.symm
      simp only [Big] at hs
      have hIs : low j < s := by
        by_contra hc
        have := h5 s (by omega) (by omega)
        omega
      have hsi : s ≤ i := by
        by_contra hc
        have := hbelow i (by omega) (by omega)
        omega
      have hne : s ≠ i := fun e => by rw [← e] at h2; omega
      omega
    by_cases hex : ∃ i, low j + 2 ≤ i ∧ i < j ∧ low i + 2 ≤ i
    · obtain ⟨i, hi, hij, hbi⟩ := hex
      obtain ⟨e1, rfl, e3⟩ := htri i hi hij hbi
      refine Or.inr (Or.inl ⟨hij, hs0, by omega, by omega, fun x hx hxj => ?_⟩)
      rcases h.small_or_big (by omega) (by omega : x ≤ n) with hsm | hbx
      · exact hsm
      · simp only [Big] at hbx
        obtain ⟨-, e, -⟩ := htri x (by omega) hxj hbx
        omega
    have hbet : ∀ i, low j + 1 < i → i < j → low i + 1 = i := fun i hi hij =>
      (h.small_or_big (by omega) (by omega)).resolve_right fun hb =>
        hex ⟨i, by omega, hij, hb⟩
    rcases (h.small_or_big (by omega) (by omega : low j + 1 ≤ n)).symm with hnext | hnext
    · exact Or.inl (Or.inr ⟨hbig, hnext, hbet⟩)
    have hnext' : low (low j + 1) = low j := by omega
    -- the neighbours `low j + 1` and `j` of `low j` leave no room for a smaller one
    have claw : ∀ a, 1 ≤ a → a < low j → Adj low (low j) a → False := fun a ha haI hIa => by
      rcases h.no_claw (low j) a (low j + 1) j ⟨hpos, by omega⟩ ⟨ha, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, hjn⟩ (by omega) (by omega) (by omega) hIa
        (adj_of_lt (by omega) (Or.inl hnext')) hjI.symm with e | e | e <;>
      · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
    have hIs : low j = s := by
      rcases h.small_or_big hpos (by omega : low j ≤ n) with hI | hI
      · by_cases hI1 : low j = 1
        · exfalso
          simp only [Big] at hs
          rcases (by omega : s = low j + 1 ∨ low j + 1 < s) with e | e
          · rw [← e] at hnext'
            omega
          · have := hbet s e hsj
            omega
        · exact absurd (adj_of_lt (by omega : low j - 1 < low j) (Or.inl (by omega))).symm
            (claw (low j - 1) (by omega) (by omega))
      · simp only [Big] at hI hs
        rcases Nat.eq_zero_or_pos (low (low j)) with hI0 | hIpos
        · by_contra hne
          have hsI : s < low j := by
            by_contra hc
            have := hbelow (low j) (by omega) (by omega)
            omega
          exact claw s (by omega) hsI (adj_of_lt hsI (Or.inr ⟨by omega, hs⟩)).symm
        · exact absurd (adj_low (by omega : low (low j) < low j)).symm
            (claw (low (low j)) hIpos (by omega))
    refine Or.inr (Or.inr (Or.inr ⟨by omega, hs0, hIs, fun i hi hij => ?_⟩))
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with e | e
    · rw [← e, ← hIs]; exact hnext
    · exact hbet i (by omega) hij

/-- **Greene, Proposition 5.7.** A disconnected just right standard basis is built by expansions
from `A_{s,m}`, `B_m`, `C_{s,m}` or the empty basis. -/
theorem isDecomposableShape (h : IsIntersectionGraph low n)
    (hd : ¬ ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → Reach low n i j) :
    IsDecomposableShape low n := by
  obtain ⟨s, hs2, hsn, hbelow, hs0, hr⟩ := h.exists_first_of_disconnected hd
  refine ⟨s, hs2, hsn, hbelow, hs0, ?_⟩
  by_cases hall : IsExpandedFrom low s n
  · exact Or.inl hall
  simp only [IsExpandedFrom, not_forall] at hall
  obtain ⟨m, hsm, hmn, hm⟩ := hall
  refine Or.inr ⟨m, hmn, (h.expansion_or_base hs2 hbelow hs0 hr hsm hmn).resolve_left hm,
    fun j hmj hjn => ?_⟩
  refine (h.expansion_or_base hs2 hbelow hs0 hr (hsm.trans hmj) hjn).resolve_right fun hb =>
    hm ?_
  rcases hb with ⟨-, -, e1, -, e⟩ | ⟨e2, -, -, -, e⟩ | ⟨-, -, -, e⟩
  · rcases (by omega : m = s + 1 ∨ s + 1 < m) with rfl | hlt
    · refine Or.inr ⟨by simp only [Big]; omega, ?_, fun i hi hi' => by omega⟩
      rw [e1]
      simp only [Big]
      omega
    · exact Or.inl (e m hlt hmj)
  · exact Or.inl (e m (by omega) hmj)
  · exact Or.inl (e m hsm hmj)

end IsIntersectionGraph

end Greene.JustRight
