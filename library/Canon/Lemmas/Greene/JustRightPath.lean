/-
Just right standard bases of linear lattices whose intersection graph is a path.
-/
import Canon.Lemmas.Greene.DecomposableStructure

/-!
# All vectors just right, without a triangle

Propositions 6.4 and 6.5 of Greene's paper on the lens space realisation problem: if the
intersection graph of a just right standard basis of a linear lattice has no triangle, then the
basis belongs to one of five families when some vector has two smaller neighbours, and to one of
three otherwise.

## Main definitions

* `Greene.JustRight.IsJoinShape₁` to `IsJoinShape₅`: the families of Proposition 6.4.
* `Greene.JustRight.IsTailShape`, `IsExpandedShape`: those of Proposition 6.5 that are not all of
  norm two.

## Main statements

* `Greene.JustRight.IsIntersectionGraph.joinShape`: Proposition 6.4.
* `Greene.JustRight.IsIntersectionGraph.uniqueNeighbourShape`: Proposition 6.5.
-/

namespace Greene.JustRight

variable (low : ℕ → ℕ)

/-- The norms `2, 3, 3, 5`. -/
def IsJoinShape₁ (n : ℕ) : Prop :=
  n = 4 ∧ low 1 = 0 ∧ low 2 = 0 ∧ low 3 = 1 ∧ low 4 = 0

/-- The norms `2, 3, 4, 4`. -/
def IsJoinShape₂ (n : ℕ) : Prop :=
  n = 4 ∧ low 1 = 0 ∧ low 2 = 0 ∧ low 3 = 0 ∧ low 4 = 1

/-- The norms `s + 1, 2, 3, 5` at the indices `s, …, s + 3`. -/
def IsJoinShape₃ (n : ℕ) : Prop :=
  ∃ s, 2 ≤ s ∧ n = s + 3 ∧ SmallBelow low s ∧ low s = 0 ∧ low (s + 1) = s ∧ low (s + 2) = s ∧
    low (s + 3) + 1 = s

/-- The norms `s + 1, 2, 4, 4` at the indices `s, …, s + 3`. -/
def IsJoinShape₄ (n : ℕ) : Prop :=
  ∃ s, 2 ≤ s ∧ n = s + 3 ∧ SmallBelow low s ∧ low s = 0 ∧ low (s + 1) = s ∧
    low (s + 2) + 1 = s ∧ low (s + 3) = s

/-- The norm `4` at `3`, `m` at some `m > 3`, and `3` at `m + 1`. -/
def IsJoinShape₅ (n : ℕ) : Prop :=
  ∃ m, 3 < m ∧ m ≤ n ∧ SmallBelow low 3 ∧ low 3 = 0 ∧ low m = 1 ∧
    (∀ j, 3 < j → j < m → low j + 1 = j) ∧ (m < n → low (m + 1) + 1 = m) ∧
    ∀ j, m + 1 < j → j ≤ n → low j + 1 = j

/-- The norms `3` at `3` and `5` at `4`, all others two. -/
def IsTailShape (n : ℕ) : Prop :=
  4 ≤ n ∧ SmallBelow low 3 ∧ low 3 = 1 ∧ low 4 = 0 ∧ ∀ j, 4 < j → j ≤ n → low j + 1 = j

/-- Norm `s` at the first index `s` of norm at least three, followed by expansions. -/
def IsExpandedShape (n : ℕ) : Prop :=
  ∃ s, 3 ≤ s ∧ s ≤ n ∧ SmallBelow low s ∧ low s = 1 ∧ IsExpandedFrom low s n

variable {low}

namespace IsIntersectionGraph

variable {n : ℕ}

/-- Lemma 6.3: if `m` has two smaller neighbours and `m - 1` two other neighbours up to `m`,
then `m` is the last index. -/
theorem eq_top (h : IsIntersectionGraph low n)
    (htri : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Adj low a b → Adj low a c → Adj low b c →
      False)
    {m a b c d : ℕ} (hmn : m ≤ n) (hbig : Big low m) (ha : 1 ≤ a) (ham : a < m) (hb : 1 ≤ b)
    (hbm : b < m) (hab : a ≠ b) (hma : Adj low m a) (hmb : Adj low m b) (hc : 1 ≤ c) (hcm : c ≤ m)
    (hd : 1 ≤ d) (hdm : d ≤ m) (hcd : c ≠ d) (hpc : Adj low (m - 1) c) (hpd : Adj low (m - 1) d) :
    n = m := by
  by_contra hne
  have hl := h.low_lt (m + 1) (by omega) (by omega)
  simp only [Big] at hbig
  by_cases h1 : low (m + 1) = m - 1
  · exact h.not_three_adj htri ⟨by omega, by omega⟩ ⟨hc, by omega⟩ ⟨hd, by omega⟩
      ⟨by omega, by omega⟩ hcd (by omega) (by omega) hpc hpd
      (adj_of_lt (j := m + 1) (by omega) (Or.inl h1))
  · exact h.not_three_adj htri ⟨by omega, hmn⟩ ⟨ha, by omega⟩ ⟨hb, by omega⟩
      ⟨by omega, by omega⟩ hab (by omega) (by omega) hma hmb
      (adj_of_lt (j := m + 1) (by omega) (by omega))

/-- Case (I) of Proposition 6.4: the vector with two smaller neighbours is supported from `0`. -/
theorem joinShape_of_low_eq_zero (h : IsIntersectionGraph low n)
    (htri : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Adj low a b → Adj low a c → Adj low b c →
      False)
    {s m b : ℕ} (hs2 : 2 ≤ s) (hsm : s < m) (hmn : m ≤ n) (hbelow : SmallBelow low s)
    (hs0 : low s = 0) (hm0 : low m = 0) (hr : ¬ Reach low (m - 1) 1 s) (hb : 1 ≤ b)
    (hbm : b < m) (hbs : b ≠ s) (hmb : Adj low m b) : IsJoinShape₁ low n := by
  have hp := h.pairing s m (by omega) hsm hmn (by omega) (by omega)
  obtain rfl : s = 2 := by omega
  have h1 := h.low_one (by omega)
  have hms : Adj low m 2 := (adj_of_lt hsm (Or.inr ⟨by omega, by omega⟩)).symm
  have hchain : ∀ y, 2 ≤ y → y < m → ¬ Reach low (m - 1) y 2 →
      ∃ x, 3 ≤ x ∧ x < m ∧ low x = 1 := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy hym hyr
      have hy2 : y ≠ 2 := by rintro rfl; exact hyr .refl
      have hlt := h.low_lt y (by omega) (by omega)
      rcases (by omega : low y = 0 ∨ low y = 1 ∨ 2 ≤ low y) with e | e | e
      · exact absurd (.of_adj (adj_of_lt (by omega) (Or.inr ⟨by omega, by omega⟩)).symm (by omega)
          (by omega) (by omega) (by omega)) hyr
      · exact ⟨y, by omega, hym, e⟩
      · refine ih (low y) hlt e (by omega) fun hr' => hyr ?_
        exact (Reach.of_adj (adj_low hlt).symm (by omega) (by omega) (by omega) (by omega)).trans
          hr'
  have hb3 : 2 < b ∧ low b + 2 ≤ b := by
    rcases hmb.symm.of_lt hbm with e | ⟨e, e'⟩ <;> omega
  obtain ⟨x, hx3, hxm, hx1⟩ : ∃ x, 3 ≤ x ∧ x < m ∧ low x = 1 := by
    refine hchain b (by omega) hbm fun hr' => htri 2 b m (by omega) hb3.1 hbm hmn ?_ hms.symm
      hmb.symm
    exact h.adj_of_reach m 2 b hmn (by omega) hsm hb hbm (by omega) hms hmb hr'.symm
  have hmx : Adj low m x := (adj_of_lt hxm (Or.inr ⟨by omega, by omega⟩)).symm
  have hp' := h.pairing x m (by omega) hxm hmn (by omega) (by omega)
  obtain rfl : x = 3 := by omega
  obtain rfl : m = 4 := by
    by_contra hne
    have hsmall : low 4 + 1 = 4 := (h.small_or_big (by omega) (by omega)).resolve_right fun hb4 => by
      simp only [Big] at hb4
      exact h.not_three_adj htri (c := m) ⟨by omega, hmn⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ (d := 4) ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) hms
        hmx (adj_of_lt (by omega) (Or.inr ⟨by omega, hb4⟩)).symm
    exact h.not_three_adj htri (c := 3) (a := 1) (b := 4) (d := m) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hmn⟩ (by omega) (by omega) (by omega)
      (adj_of_lt (by omega) (Or.inl hx1)).symm (adj_of_lt (by omega) (Or.inl (by omega)))
      hmx.symm
  exact ⟨h.eq_top htri hmn (by simp only [Big]; omega) (by omega) hsm (by omega) hxm (by omega)
    hms hmx (c := 1) le_rfl (by omega) (d := 4) (by omega) le_rfl (by omega)
    (adj_of_lt (by omega) (Or.inl hx1)).symm hmx.symm, h1, hs0, hx1, hm0⟩

/-- The tail of the fifth family of Proposition 6.4. -/
theorem joinShape₅_tail (h : IsIntersectionGraph low n)
    (htri : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Adj low a b → Adj low a c → Adj low b c →
      False)
    {m : ℕ} (hm3 : 3 < m) (hmn : m ≤ n) (h3 : low 3 = 0) (hm1 : low m = 1)
    (hmid : ∀ j, 3 < j → j < m → low j + 1 = j) :
    (m < n → low (m + 1) + 1 = m) ∧ ∀ j, m + 1 < j → j ≤ n → low j + 1 = j := by
  have hm1' : Adj low m 1 := (adj_of_lt (by omega) (Or.inl hm1)).symm
  have hm3' : Adj low m 3 := (adj_of_lt hm3 (Or.inr ⟨by omega, by omega⟩)).symm
  have noadj : ∀ x, m < x → x ≤ n → Adj low m x → False := fun x hx hxn hmx =>
    h.not_three_adj htri (c := m) (a := 1) (b := 3) (d := x) ⟨by omega, hmn⟩ ⟨le_rfl, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, hxn⟩ (by omega) (by omega) (by omega) hm1' hm3' hmx
  have hfirst : m < n → low (m + 1) + 1 = m := fun hlt => by
    by_contra hne
    have := h.low_lt (m + 1) (by omega) hlt
    exact noadj (m + 1) (by omega) hlt (adj_of_lt (by omega) (by omega))
  refine ⟨hfirst, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hjn
    refine (h.small_or_big (by omega) hjn).resolve_right fun hb => ?_
    simp only [Big] at hb
    have e1 := hfirst (by omega)
    by_cases hk : low j + 2 ≤ m ∨ low j = m
    · exact noadj j (by omega) hjn (adj_of_lt (by omega) (by omega))
    by_cases hk' : low j + 1 = m
    · obtain ⟨a, ha1, ha2, ha⟩ : ∃ a, 1 ≤ a ∧ a ≤ m ∧ a + 1 ≠ m ∧ Adj low (m - 1) a := by
        rcases (by omega : m = 4 ∨ 4 < m) with rfl | h4
        · exact ⟨4, by omega, le_rfl, by omega, hm3'.symm⟩
        · have := hmid (m - 1) (by omega) (by omega)
          exact ⟨m - 2, by omega, by omega, by omega,
            (adj_of_lt (by omega) (Or.inl (by omega))).symm⟩
      exact h.not_three_adj htri (c := m - 1) (a := a) (b := m + 1) (d := j)
        ⟨by omega, by omega⟩ ⟨ha1, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hjn⟩ (by omega)
        (by omega) (by omega) ha.2 (adj_of_lt (by omega) (Or.inl (by omega)))
        (adj_of_lt (by omega) (Or.inl (by omega)))
    have e2 := ih (low j + 1) (by omega) (by omega) (by omega)
    obtain ⟨a, ha1, ha2, ha⟩ : ∃ a, 1 ≤ a ∧ a < low j ∧ Adj low (low j) a := by
      have hlt := h.low_lt (low j) (by omega) (by omega)
      refine ⟨low (low j), ?_, hlt, (adj_low hlt).symm⟩
      rcases (by omega : low j = m + 1 ∨ m + 1 < low j) with e | e
      · rw [e]; omega
      · have := ih (low j) (by omega) e (by omega)
        omega
    exact h.not_three_adj htri (c := low j) (a := a) (b := low j + 1) (d := j)
      ⟨by omega, by omega⟩ ⟨ha1, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hjn⟩ (by omega)
      (by omega) (by omega) ha (adj_of_lt (by omega) (Or.inl (by omega)))
      (adj_of_lt (by omega) (Or.inl rfl))

/-- **Greene, Proposition 6.4.** A just right standard basis of a linear lattice without triangle
in which a vector has two smaller neighbours belongs to one of five families. -/
theorem joinShape (h : IsIntersectionGraph low n)
    (htri : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Adj low a b → Adj low a c → Adj low b c →
      False)
    {m a b : ℕ} (hmn : m ≤ n) (ha : 1 ≤ a) (ham : a < m) (hb : 1 ≤ b) (hbm : b < m)
    (hab : a ≠ b) (hma : Adj low m a) (hmb : Adj low m b) :
    IsJoinShape₁ low n ∨ IsJoinShape₂ low n ∨ IsJoinShape₃ low n ∨ IsJoinShape₄ low n ∨
      IsJoinShape₅ low n := by
  have hnot : ∀ x y, 1 ≤ x → x < m → 1 ≤ y → y < m → x ≠ y → Adj low m x → Adj low m y →
      ¬ Reach low (m - 1) x y := by
    intro x y hx hxm hy hym hxy hmx hmy hr
    have hadj := h.adj_of_reach m x y hmn hx hxm hy hym hxy hmx hmy hr
    rcases Nat.lt_or_gt_of_ne hxy with e | e
    · exact htri x y m hx e hym hmn hadj hmx.symm hmy.symm
    · exact htri y x m hy e hxm hmn hadj.symm hmy.symm hmx.symm
  have h' := h.mono (show m - 1 ≤ n by omega)
  obtain ⟨s, hs2, hsm, hbelow, hs0, hr⟩ := h'.exists_first_of_disconnected fun hc =>
    hnot a b ha ham hb hbm hab hma hmb (hc a b ha (by omega) hb (by omega))
  have three : ∀ {c x y z}, 1 ≤ c ∧ c ≤ n → 1 ≤ x ∧ x ≤ n → 1 ≤ y ∧ y ≤ n → 1 ≤ z ∧ z ≤ n →
      x ≠ y → x ≠ z → y ≠ z → Adj low c x → Adj low c y → Adj low c z → False :=
    fun {_ _ _ _} => h.not_three_adj htri
  rcases Nat.eq_zero_or_pos (low m) with hm0 | hmpos
  · left
    by_cases hbs : b = s
    · exact h.joinShape_of_low_eq_zero htri hs2 (by omega) hmn hbelow hs0 hm0 hr ha ham
        (by omega) hma
    · exact h.joinShape_of_low_eq_zero htri hs2 (by omega) hmn hbelow hs0 hm0 hr hb hbm hbs hmb
  right
  have hk := h.low_lt m (by omega) hmn
  have hmk : Adj low m (low m) := (adj_low hk).symm
  obtain ⟨j, hj1, hjm, hjk, hmj⟩ : ∃ j, 1 ≤ j ∧ j < m ∧ j ≠ low m ∧ Adj low m j := by
    by_cases hak : a = low m
    · exact ⟨b, hb, hbm, by omega, hmb⟩
    · exact ⟨a, ha, ham, hak, hma⟩
  obtain ⟨hkj, hjbig⟩ : low m + 2 ≤ j ∧ low j + 2 ≤ j :=
    (hmj.symm.of_lt hjm).resolve_left (Ne.symm hjk)
  have hdis : ¬ Reach low (m - 1) (low m) j :=
    hnot (low m) j hmpos hk hj1 hjm (Ne.symm hjk) hmk hmj
  have hmbig : Big low m := by simp only [Big]; omega
  have hbet : ∀ x, low m + 2 ≤ x → x < m → x ≠ j → low x + 1 = x := fun x hx hxm hxj =>
    (h.small_or_big (by omega) (by omega)).resolve_right fun hxb =>
      three ⟨by omega, hmn⟩ ⟨hmpos, by omega⟩ ⟨hj1, by omega⟩ (z := x) ⟨by omega, by omega⟩
        (by omega) (by omega) (by omega) hmk hmj (adj_of_lt hxm (Or.inr ⟨hx, hxb⟩)).symm
  by_cases hj2 : j ≠ low m + 2
  · have hp := h.pairing j m hj1 hjm hmn hkj hjbig
    have hj' := hbet (j - 1) (by omega) (by omega) (by omega)
    have q1 : Adj low (j - 2) (j - 1) := adj_of_lt (by omega) (Or.inl (by omega))
    have q2 : Adj low (j - 2) j := adj_of_lt (by omega) (Or.inl (by omega))
    have hq : ∀ x, 1 ≤ x → x < j - 2 → Adj low (j - 2) x → False := fun x hx hxq hqx =>
      three ⟨by omega, by omega⟩ ⟨hx, by omega⟩ ⟨by omega, by omega⟩ ⟨hj1, by omega⟩ (by omega)
        (by omega) (by omega) hqx q1 q2
    obtain ⟨hsq, hsk⟩ : j - 2 = s ∧ s = low m + 1 := by
      have hlt := h.low_lt (j - 2) (by omega) (by omega)
      have hq0 : low (j - 2) = 0 := by
        by_contra hne
        exact hq (low (j - 2)) (by omega) hlt (adj_low hlt).symm
      have hsq : j - 2 = s := by
        by_contra hne
        have hge : s < j - 2 := by
          by_contra hc
          have := hbelow (j - 2) (by omega) (by omega)
          omega
        exact hq s (by omega) hge (adj_of_lt hge (Or.inr ⟨by omega, by omega⟩)).symm
      refine ⟨hsq, ?_⟩
      by_contra hne
      have := hbet s (by omega) (by omega) (by omega)
      omega
    obtain rfl : j = s + 2 := by omega
    obtain rfl : m = s + 3 := by
      by_contra hne
      have := hbet (s + 3) (by omega) (by omega) (by omega)
      exact three (c := s + 2) ⟨hj1, by omega⟩ (x := s) ⟨by omega, by omega⟩ (y := s + 3)
        ⟨by omega, by omega⟩ (z := m) ⟨by omega, hmn⟩ (by omega) (by omega) (by omega)
        (adj_of_lt (by omega) (Or.inl (by omega))).symm
        (adj_of_lt (by omega) (Or.inl (by omega))) hmj.symm
    refine Or.inr (Or.inl ⟨s, hs2, ?_, hbelow, hs0, ?_, by omega, by omega⟩)
    · exact h.eq_top htri hmn hmbig hmpos hk hj1 hjm (Ne.symm hjk) hmk hmj (c := s) (by omega)
        (by omega) (d := s + 3) (by omega) le_rfl (by omega)
        (adj_of_lt (i := s) (j := s + 2) (by omega) (Or.inl (by omega))).symm hmj.symm
    · have : s + 2 - 1 = s + 1 := rfl
      rw [this] at hj'
      omega
  obtain rfl : j = low m + 2 := by omega
  have hjk' : low (low m + 2) ≠ low m := fun e => hdis (.of_adj
    (adj_of_lt (by omega) (Or.inl e)) hmpos (by omega) (by omega) (by omega))
  by_cases hjs : low m + 2 = s
  · right; right; right
    obtain rfl : s = 3 := by
      by_contra hne
      have e1 := hbelow (low m) hmpos (by omega)
      have e2 := hbelow (low m + 1) (by omega) (by omega)
      exact three (c := low m) ⟨hmpos, by omega⟩ (x := low m - 1) ⟨by omega, by omega⟩
        (y := low m + 1) ⟨by omega, by omega⟩ (z := m) ⟨by omega, hmn⟩ (by omega) (by omega)
        (by omega) (adj_of_lt (by omega) (Or.inl (by omega))).symm
        (adj_of_lt (by omega) (Or.inl (by omega))) hmk.symm
    have hmid : ∀ x, 3 < x → x < m → low x + 1 = x := fun x hx hxm =>
      hbet x (by omega) hxm (by omega)
    exact ⟨m, by omega, hmn, hbelow, hs0, by omega, hmid,
      h.joinShape₅_tail htri (by omega) hmn hs0 (by omega) hmid⟩
  have hsj : s < low m + 2 := by
    by_contra hc
    have := hbelow (low m + 2) (by omega) (by omega)
    omega
  obtain ⟨y, hy1, hyj, hjy⟩ : ∃ y, 1 ≤ y ∧ y < low m + 2 ∧ Adj low (low m + 2) y := by
    rcases Nat.eq_zero_or_pos (low (low m + 2)) with e | e
    · exact ⟨s, by omega, hsj, (adj_of_lt hsj (Or.inr ⟨by omega, by omega⟩)).symm⟩
    · exact ⟨_, e, by omega, (adj_low (by omega : low (low m + 2) < low m + 2)).symm⟩
  have hm3 : m = low m + 3 := by
    by_contra hne
    have := hbet (low m + 3) (by omega) (by omega) (by omega)
    exact three ⟨hj1, by omega⟩ ⟨hy1, by omega⟩ (y := low m + 3) ⟨by omega, by omega⟩
      ⟨by omega, hmn⟩ (by omega) (by omega) (by omega) hjy
      (adj_of_lt (by omega) (Or.inl (by omega))) hmj.symm
  have uniq : ∀ x, 1 ≤ x → x < low m + 2 → Adj low (low m + 2) x → x = y := fun x hx hxj hjx => by
    by_contra hne
    exact three ⟨hj1, by omega⟩ ⟨hx, by omega⟩ ⟨hy1, by omega⟩ (z := m) ⟨by omega, hmn⟩ hne
      (by omega) (by omega) hjx hjy hmj.symm
  rcases (h.small_or_big (by omega) (by omega : low m + 1 ≤ n)).symm with hn' | hn'
  · simp only [Big] at hn'
    have hjn' : Adj low (low m + 2) (low m + 1) :=
      (adj_of_lt (by omega) (Or.inr ⟨by omega, hn'⟩)).symm
    have ey := uniq (low m + 1) (by omega) (by omega) hjn'
    have hj0 : low (low m + 2) = 0 := by
      by_contra hne
      have := uniq _ (by omega) (by omega)
        (adj_low (by omega : low (low m + 2) < low m + 2)).symm
      omega
    obtain rfl : s = low m + 1 := by
      have := uniq s (by omega) hsj (adj_of_lt hsj (Or.inr ⟨by omega, by omega⟩)).symm
      omega
    have hp := h.pairing (low m + 1) (low m + 2) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hk1 : low m = 1 := by omega
    rw [hk1] at hm3 hj0 hs0
    subst hm3
    refine Or.inl ⟨h.eq_top htri hmn hmbig hmpos hk hj1 hjm (Ne.symm hjk) hmk hmj (c := 2)
      (by omega) (by omega) (d := 4) (by omega) le_rfl (by omega) ?_ ?_, h.low_one (by omega),
      hs0, hj0, hk1⟩
    · simpa [hk1] using hjn'
    · simpa [hk1] using hmj.symm
  have hkk' : Adj low (low m) (low m + 1) := adj_of_lt (by omega) (Or.inl (by omega))
  have hk0 : ∀ x, 1 ≤ x → x < low m → Adj low (low m) x → False := fun x hx hxk hkx =>
    three ⟨hmpos, by omega⟩ ⟨hx, by omega⟩ (y := low m + 1) ⟨by omega, by omega⟩
      (z := m) ⟨by omega, hmn⟩ (by omega) (by omega) (by omega) hkx hkk' hmk.symm
  obtain rfl : s = low m := by
    have hlt := h.low_lt (low m) hmpos (by omega)
    by_contra hne
    have hsle : s ≤ low m + 1 := by omega
    have hs1 : s ≠ low m + 1 := fun e => by rw [← e] at hn'; omega
    rcases Nat.eq_zero_or_pos (low (low m)) with e | e
    · exact hk0 s (by omega) (by omega)
        (adj_of_lt (by omega : s < low m) (Or.inr ⟨by omega, by omega⟩)).symm
    · exact hk0 _ e hlt (adj_low hlt).symm
  have hj0 : low (low m + 2) + 1 = low m := by
    by_contra hne
    refine hdis (.of_adj (adj_of_lt (by omega) (Or.inr ⟨?_, by omega⟩)) hmpos (by omega)
      (by omega) (by omega))
    omega
  refine Or.inr (Or.inr (Or.inl ⟨low m, hs2, ?_, hbelow, hs0, by omega, hj0, ?_⟩))
  · rw [← hm3]
    refine h.eq_top htri hmn hmbig hmpos hk hj1 hjm (Ne.symm hjk) hmk hmj (c := y)
      hy1 (by omega) (d := m) (by omega) le_rfl (by omega) ?_ ?_ <;>
      rw [show m - 1 = low m + 2 by omega]
    · exact hjy
    · exact hmj.symm
  · rw [← hm3]

/-- **Greene, Proposition 6.5.** A just right standard basis of a linear lattice without triangle
in which no vector has two smaller neighbours belongs to one of three families. -/
theorem uniqueNeighbourShape (h : IsIntersectionGraph low n)
    (hconn : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Reach low n a b)
    (htri : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Adj low a b → Adj low a c → Adj low b c →
      False)
    (huniq : ∀ j a b, j ≤ n → 1 ≤ a → a < j → 1 ≤ b → b < j → Adj low j a → Adj low j b →
      a = b) :
    (∀ j, 1 ≤ j → j ≤ n → low j + 1 = j) ∨ IsTailShape low n ∨ IsExpandedShape low n := by
  rcases h.exists_first_big with hall | ⟨s, hs2, hsn, hs, hbelow⟩
  · exact Or.inl hall
  simp only [Big] at hs
  have hs1 : low s = 1 := by
    refine (h.low_first hsn hs hbelow).resolve_left fun hs0 => ?_
    let Down : ℕ → Prop := fun p =>
      Relation.ReflTransGen (fun p q => 1 ≤ q ∧ q < p ∧ p ≤ n ∧ Adj low p q) p s
    have hstep : ∀ p q, AdjWithin low n p q → Down p → Down q := by
      intro p q ⟨hp, hpn, hq, hqn, hpq⟩ hd
      rcases id hpq with ⟨hlt, -⟩ | ⟨hlt, -⟩
      · exact .head ⟨hp, hlt, hqn, (adj_of_lt hlt (hpq.of_lt hlt)).symm⟩ hd
      · rcases Relation.ReflTransGen.cases_head hd with rfl | ⟨r, ⟨hr1, hr2, -, hr4⟩, hd'⟩
        · have := hbelow q hq hlt
          rcases hpq.symm.of_lt hlt with e | ⟨e, e'⟩ <;> omega
        · rwa [huniq p q r hpn hq hlt hr1 hr2 hpq hr4]
    have hall : ∀ q, Reach low n s q → Down q := fun q hq => by
      induction hq with
      | refl => exact .refl
      | tail _ e ih => exact hstep _ _ e ih
    rcases Relation.ReflTransGen.cases_head
      (hall 1 (hconn s 1 (by omega) hsn le_rfl (by omega))) with e | ⟨r, ⟨hr1, hr2, -, -⟩, -⟩ <;>
    omega
  by_cases h0 : ∃ m, s < m ∧ m ≤ n ∧ low m = 0
  · obtain ⟨m, hsm, hmn, hm0⟩ := h0
    right; left
    have hp := h.pairing s m (by omega) hsm hmn (by omega) hs
    obtain rfl : s = 3 := by omega
    have hms : Adj low m 3 := (adj_of_lt hsm (Or.inr ⟨by omega, hs⟩)).symm
    have h31 : Adj low 3 1 := (adj_of_lt (by omega) (Or.inl hs1)).symm
    obtain rfl : m = 4 := by
      by_contra hne
      have h4 : low 4 + 1 = 4 := (h.small_or_big (by omega) (by omega)).resolve_right fun hb => by
        simp only [Big] at hb
        have := huniq m 4 3 hmn (by omega) (by omega) (by omega) hsm
          (adj_of_lt (by omega) (Or.inr ⟨by omega, hb⟩)).symm hms
        omega
      exact h.not_three_adj htri (c := 3) (a := 1) (b := 4) (d := m) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hmn⟩ (by omega) (by omega)
        (by omega) h31 (adj_of_lt (by omega) (Or.inl (by omega))) hms.symm
    refine ⟨hmn, hbelow, hs1, hm0, fun j => ?_⟩
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hjn
      refine (h.small_or_big (by omega) hjn).resolve_right fun hb => ?_
      simp only [Big] at hb
      have h2 := hbelow 2 (by omega) (by omega)
      rcases (by omega : low j = 1 ∨ low j = 0 ∨ low j = 3 ∨ low j = 2 ∨ low j = 4 ∨ 5 ≤ low j)
        with e | e | e | e | e | e
      · exact h.not_three_adj htri (c := 1) (a := 2) (b := 3) (d := j) ⟨le_rfl, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, hsn⟩ ⟨by omega, hjn⟩ (by omega) (by omega) (by omega)
          (adj_of_lt (by omega) (Or.inl (by omega))) h31.symm (adj_of_lt (by omega) (Or.inl e))
      iterate 2
        exact h.not_three_adj htri (c := 3) (a := 1) (b := 4) (d := j) ⟨by omega, hsn⟩
          ⟨by omega, by omega⟩ ⟨by omega, hmn⟩ ⟨by omega, hjn⟩ (by omega) (by omega) (by omega)
          h31 hms.symm (adj_of_lt (by omega) (by omega))
      · have := huniq j 2 4 hjn (by omega) (by omega) (by omega) hj
          (adj_of_lt (by omega) (Or.inl e)).symm
          (adj_of_lt hj (Or.inr ⟨by omega, by omega⟩)).symm
        omega
      · have e5 := ih 5 (by omega) (by omega) (by omega)
        exact h.not_three_adj htri (c := 4) (a := 3) (b := 5) (d := j) ⟨by omega, hmn⟩
          ⟨by omega, hsn⟩ ⟨by omega, by omega⟩ ⟨by omega, hjn⟩ (by omega) (by omega) (by omega)
          hms (adj_of_lt (by omega) (Or.inl (by omega))) (adj_of_lt (by omega) (Or.inl e))
      · have e1 := ih (low j) (by omega) (by omega) (by omega)
        have e2 := ih (low j + 1) (by omega) (by omega) (by omega)
        exact h.not_three_adj htri (c := low j) (a := low j - 1) (b := low j + 1) (d := j)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hjn⟩
          (by omega) (by omega) (by omega) (adj_of_lt (by omega) (Or.inl (by omega))).symm
          (adj_of_lt (by omega) (Or.inl (by omega))) (adj_of_lt (by omega) (Or.inl rfl))
  right; right
  refine ⟨s, by omega, hsn, hbelow, hs1, fun j hsj hjn => ?_⟩
  have hpos : ∀ x, s ≤ x → x ≤ n → 1 ≤ low x := fun x hx hxn => by
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · omega
    · exact Nat.pos_of_ne_zero fun e => h0 ⟨x, hlt, hxn, e⟩
  rcases h.small_or_big (by omega) hjn with hsmall | hb
  · exact Or.inl hsmall
  simp only [Big] at hb
  have hk := hpos j hsj.le hjn
  have hbet : ∀ i, low j + 1 < i → i < j → low i + 1 = i := fun i hi hij =>
    (h.small_or_big (by omega) (by omega)).resolve_right fun hbi => by
      have := huniq j (low j) i hjn hk (by omega) (by omega) hij
        (adj_low (by omega : low j < j)).symm (adj_of_lt hij (Or.inr ⟨by omega, hbi⟩)).symm
      omega
  rcases (h.small_or_big (by omega) (by omega : low j + 1 ≤ n)).symm with hn' | hn'
  · exact Or.inr ⟨hb, hn', hbet⟩
  exfalso
  have hsk : s ≠ low j + 1 := fun e => by rw [← e] at hn'; omega
  have hks : s ≤ low j := by
    by_contra hc
    have := hbet s (by omega) hsj
    omega
  have hlt := h.low_lt (low j) hk (by omega)
  exact h.not_three_adj htri (c := low j) (a := low (low j)) (b := low j + 1) (d := j)
    ⟨hk, by omega⟩ ⟨hpos _ hks (by omega), by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hjn⟩
    (by omega) (by omega) (by omega) (adj_low hlt).symm
    (adj_of_lt (by omega) (Or.inl (by omega))) (adj_low (by omega : low j < j))

end IsIntersectionGraph

end Greene.JustRight
