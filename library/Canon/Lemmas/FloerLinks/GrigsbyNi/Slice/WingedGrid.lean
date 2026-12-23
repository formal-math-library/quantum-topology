/-
Crossingless grids of degrees with two wings: an induction principle.
-/
import Canon.Lemmas.Dowlin.Crossingless

/-!
# Winged grids of degrees

In a grid of degrees the first column and the last row may hold the cut ends of strands: only the
other rows and columns need total degree two, the cell where the two meet (the corner) has
positive degree and segments do not cross (`Grid.IsWinged`).  Exchanges of two adjacent columns
other than the first, with disjoint spans, lead to a grid in which a row other than the last has
all its degree in two adjacent columns, or in which the last row has a cell of degree two beside
the corner (`Grid.IsWinged.induction_on`).

## Main results

* `Grid.IsWinged.induction_on`: the induction principle.
* `Grid.IsWinged.deleteRowDegree`: deleting such a row keeps the grid winged.
-/

open Finset

namespace Grid

/-- Every row but the last and every column but the first has total degree two, their common cell
has positive degree and no horizontal segment between cells of positive degree strictly crosses a
vertical one. -/
structure IsWinged {N : ℕ} (d : Fin (N + 1) × Fin (N + 1) → ℕ) : Prop where
  /-- The total degree of a row other than the last. -/
  row_sum : ∀ j, j ≠ Fin.last N → ∑ x, d (x, j) = 2
  /-- The total degree of a column other than the first. -/
  col_sum : ∀ x, x ≠ 0 → ∑ j, d (x, j) = 2
  /-- The corner is marked. -/
  corner_pos : 0 < d (0, Fin.last N)
  /-- Segments do not cross. -/
  noCrossing : ∀ a b c s j t, 0 < d (a, j) → 0 < d (b, j) → 0 < d (c, s) → 0 < d (c, t) →
    a < c → c < b → s < j → j < t → False

/-- Skipping a row other than the last keeps the last row, and only it, last. -/
theorem succAbove_eq_last_iff {n : ℕ} {r : Fin (n + 2)} (hr : r ≠ Fin.last (n + 1))
    (y : Fin (n + 1)) : r.succAbove y = Fin.last (n + 1) ↔ y = Fin.last n := by
  rw [← Fin.succAbove_ne_last_last hr, Fin.succAbove_right_inj]

namespace IsWinged

variable {n : ℕ} {d : Fin (n + 1) × Fin (n + 1) → ℕ}

/-- Two positive values that add up to at most two exclude a third. -/
private theorem eq_or_eq {f : Fin n → ℕ} (hf : ∑ x, f x = 2) {a b x : Fin n} (ha : 0 < f a)
    (hb : 0 < f b) (hab : a ≠ b) (hx : 0 < f x) : x = a ∨ x = b := by
  by_contra h
  simp only [not_or] at h
  have hs : ∑ y ∈ ({a, b, x} : Finset (Fin n)), f y ≤ ∑ y, f y :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hab, Ne.symm h.1]), sum_insert (by simp [Ne.symm h.2]),
    sum_singleton, hf] at hs
  omega

/-- A positive value other than two has a companion. -/
private theorem exists_ne_pos {f : Fin n → ℕ} (hf : ∑ x, f x = 2) {a : Fin n} (h2 : f a ≠ 2) :
    ∃ b, b ≠ a ∧ 0 < f b := by
  by_contra h
  simp only [not_exists, not_and, not_lt, Nat.le_zero] at h
  exact h2 ((Fintype.sum_eq_single a h).symm.trans hf)

/-- A cell of an inner column has degree at most two, a cell of an inner row as well. -/
theorem le_two (h : IsWinged d) {p : Fin (n + 1) × Fin (n + 1)} (hp : p ≠ (0, Fin.last n)) :
    d p ≤ 2 := by
  obtain ⟨x, j⟩ := p
  by_cases hx : x = 0
  · rw [← h.row_sum j fun e => hp (by rw [hx, e])]
    exact single_le_sum (f := fun x => d (x, j)) (fun _ _ => Nat.zero_le _) (mem_univ x)
  · rw [← h.col_sum x hx]
    exact single_le_sum (f := fun j => d (x, j)) (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- In a row of total degree two, the other cells of two that exhaust it are empty. -/
theorem eq_zero_of_row (h : IsWinged d) {r : Fin (n + 1)} (hr : r ≠ Fin.last n)
    {a b x : Fin (n + 1)} (hab : a ≠ b) (h2 : d (a, r) + d (b, r) = 2) (ha : x ≠ a) (hb : x ≠ b) :
    d (x, r) = 0 := by
  have hs : ∑ y ∈ ({a, b, x} : Finset (Fin (n + 1))), d (y, r) ≤ ∑ y, d (y, r) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hab, Ne.symm ha]), sum_insert (by simp [Ne.symm hb]),
    sum_singleton, h.row_sum r hr] at hs
  omega

/-- A U-turn: two cells of one row whose columns continue upwards, the left one first at the
upper cell named. -/
private def UTurn (d : Fin (n + 1) × Fin (n + 1) → ℕ) (k : ℕ) : Prop :=
  ∃ a b r ea eb : Fin (n + 1), a < b ∧ (b : ℕ) ≤ a + k ∧ 0 < d (a, r) ∧ 0 < d (b, r) ∧
    0 < d (a, ea) ∧ 0 < d (b, eb) ∧ r < ea ∧ r < eb ∧ ∀ s, r < s → s < ea → d (a, s) = 0

/-- Above a mark below another of its column there is a first one. -/
private theorem exists_next {a r e : Fin (n + 1)} (he : 0 < d (a, e)) (hre : r < e) :
    ∃ ea, 0 < d (a, ea) ∧ r < ea ∧ ∀ s, r < s → s < ea → d (a, s) = 0 := by
  let S : Finset (Fin (n + 1)) := univ.filter fun s => r < s ∧ 0 < d (a, s)
  have hS : S.Nonempty := ⟨e, by simp [S, hre, he]⟩
  have hmem := S.min'_mem hS
  simp only [S, mem_filter, mem_univ, true_and] at hmem
  refine ⟨S.min' hS, hmem.2, hmem.1, fun s h1 h2 => ?_⟩
  by_contra h0
  exact (not_le.2 h2) (min'_le _ _ (by simp [S, h1, Nat.pos_of_ne_zero h0]))

/-- The lowest row of a grid without double cells is a U-turn. -/
private theorem exists_uTurn {d : Fin (n + 2) × Fin (n + 2) → ℕ} (h : IsWinged d)
    (h2 : ∀ p, p ≠ (0, Fin.last (n + 1)) → d p ≠ 2) : ∃ k, UTurn d k := by
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  obtain ⟨a, -, ha⟩ := exists_ne_pos (h.row_sum 0 h0) (a := 0) (h2 _ (by simp [h0]))
  obtain ⟨b, hba, hb⟩ := exists_ne_pos (h.row_sum 0 h0) (a := a) (h2 _ (by simp [h0]))
  have up : ∀ z, 0 < d (z, 0) → ∃ e, 0 < e ∧ 0 < d (z, e) := by
    intro z hz
    by_cases hz0 : z = 0
    · exact ⟨Fin.last (n + 1), Fin.pos_iff_ne_zero.2 h0.symm, hz0 ▸ h.corner_pos⟩
    · obtain ⟨e, he, he'⟩ := exists_ne_pos (h.col_sum z hz0) (a := 0) (h2 _ (by simp [h0]))
      exact ⟨e, Fin.pos_iff_ne_zero.2 he, he'⟩
  have build : ∀ x y, x < y → 0 < d (x, 0) → 0 < d (y, 0) → ∃ k, UTurn d k := by
    intro x y hxy hx hy
    obtain ⟨e, he, he'⟩ := up x hx
    obtain ⟨ea, hea, hea0, hgap⟩ := exists_next he' he
    obtain ⟨eb, heb0, heb⟩ := up y hy
    exact ⟨n + 2, x, y, 0, ea, eb, hxy, by omega, hx, hy, hea, heb, hea0, heb0, hgap⟩
  rcases lt_or_gt_of_ne hba with hlt | hlt
  · exact build b a hlt hb ha
  · exact build a b hlt ha hb

/-- Inside a U-turn of minimal width, below its shorter side, there is no mark. -/
private theorem box_empty (h : IsWinged d) (h2 : ∀ p, p ≠ (0, Fin.last n) → d p ≠ 2)
    {a b r ea eb : Fin (n + 1)} (ha : 0 < d (a, r)) (hb : 0 < d (b, r)) (hea : 0 < d (a, ea))
    (heb : 0 < d (b, eb)) (hrb : r < eb) (hgap : ∀ s, r < s → s < ea → d (a, s) = 0)
    (hmin : ∀ k, UTurn d k → (b : ℕ) ≤ a + k) {x j : Fin (n + 1)} (hax : a < x) (hxb : x < b)
    (hrj : r < j) (hja : j < ea) (hjb : j < eb) : d (x, j) = 0 := by
  by_contra hd
  let S : Finset (Fin (n + 1) × Fin (n + 1)) := univ.filter fun p =>
    a < p.1 ∧ p.1 < b ∧ r < p.2 ∧ p.2 < ea ∧ p.2 < eb ∧ 0 < d p
  have hS : S.Nonempty := ⟨(x, j), by simp [S, hax, hxb, hrj, hja, hjb, Nat.pos_of_ne_zero hd]⟩
  obtain ⟨⟨y, m⟩, hy, hlow⟩ := S.exists_min_image (fun p => p.2) hS
  simp only [S, mem_filter, mem_univ, true_and, Prod.forall] at hy hlow
  obtain ⟨hay, hyb, hrm, hma, hmb, hdy⟩ := hy
  have hm : m ≠ Fin.last n := ne_of_lt (hmb.trans_le (Fin.le_last _))
  have hr : r ≠ Fin.last n := ne_of_lt (hrb.trans_le (Fin.le_last _))
  -- marks of the lowest row continue upwards
  have up : ∀ z, a < z → z < b → 0 < d (z, m) → ∃ e, m < e ∧ 0 < d (z, e) ∧
      ∀ s, m < s → s < e → d (z, s) = 0 := by
    intro z haz hzb hz
    have hz0 : z ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) haz)
    obtain ⟨e, hem, he⟩ := exists_ne_pos (h.col_sum z hz0) (a := m) (h2 _ (by simp [hz0]))
    have hlt : m < e := by
      refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) hem.symm
      rcases lt_trichotomy e r with her | her | her
      · exact h.noCrossing a b z e r m ha hb he hz haz hzb her hrm
      · subst her
        rcases eq_or_eq (h.row_sum e hr) ha hb (ne_of_lt (haz.trans hzb)) he with rfl | rfl
        · exact lt_irrefl _ haz
        · exact lt_irrefl _ hzb
      · exact absurd (hlow z e ⟨haz, hzb, her, hlt.trans hma, hlt.trans hmb, he⟩) (not_le.2 hlt)
    obtain ⟨e', h1, h1', h1''⟩ := exists_next he hlt
    exact ⟨e', h1', h1, h1''⟩
  obtain ⟨z, hzy, hz⟩ := exists_ne_pos (h.row_sum m hm) (a := y) (h2 _ (by simp [hm]))
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) (hay.trans hyb))
  have haz : a < z := by
    rcases lt_trichotomy z a with hlt | hlt | hlt
    · exact (h.noCrossing z y a r m ea hz hdy ha hea hlt hay hrm hma).elim
    · rw [hlt, hgap m hrm hma] at hz
      exact absurd hz (lt_irrefl 0)
    · exact hlt
  have hzb : z < b := by
    rcases lt_trichotomy z b with hlt | hlt | hlt
    · exact hlt
    · subst hlt
      rcases eq_or_eq (h.col_sum z hb0) hb heb (ne_of_lt hrb) hz with e | e
      · exact absurd e (ne_of_gt hrm)
      · exact absurd e (ne_of_lt hmb)
    · exact (h.noCrossing y z b r m eb hdy hz hb heb hyb hlt hrm hmb).elim
  obtain ⟨ey, hey, hey', hgy⟩ := up y hay hyb hdy
  obtain ⟨ez, hez, hez', hgz⟩ := up z haz hzb hz
  rcases lt_or_gt_of_ne hzy with hlt | hlt
  · have := hmin ((y : ℕ) - z)
      ⟨z, y, m, ez, ey, hlt, by omega, hz, hdy, hez', hey', hez, hey, hgz⟩
    omega
  · have := hmin ((z : ℕ) - y)
      ⟨y, z, m, ey, ez, hlt, by omega, hdy, hz, hey', hez', hey, hez, hgy⟩
    omega

/-- Exchanging two adjacent columns other than the first, with disjoint spans, keeps a grid
winged. -/
theorem swapWeight (h : IsWinged d) {i j : Fin (n + 1)} (hi0 : i ≠ 0) (hij : (i : ℕ) + 1 = j)
    (hsep : (∀ s t, 0 < d (i, s) → 0 < d (j, t) → s < t) ∨
      ∀ s t, 0 < d (i, s) → 0 < d (j, t) → t < s) :
    IsWinged (swapWeight i j d) := by
  have hj0 : j ≠ 0 := fun e => by simp [e] at hij
  have hfix : Equiv.swap i j (0 : Fin (n + 1)) = 0 :=
    Equiv.swap_apply_of_ne_of_ne hi0.symm hj0.symm
  refine ⟨fun m hm => ?_, fun x hx => ?_, by simpa [Grid.swapWeight, hfix] using h.corner_pos, ?_⟩
  · rw [← h.row_sum m hm, ← Equiv.sum_comp (Equiv.swap i j)]
    simp [Grid.swapWeight]
  · simpa [Grid.swapWeight] using h.col_sum (Equiv.swap i j x)
      fun e => hx ((Equiv.swap i j).injective (e.trans hfix.symm))
  · intro a b c s m t ha hb hs ht hac hcb hsm hmt
    simp only [Grid.swapWeight] at ha hb hs ht
    have hord : ∀ u v : Fin (n + 1), u < v → ¬(u = i ∧ v = j) →
        Equiv.swap i j u < Equiv.swap i j v := by
      intro u v huv hne
      simp only [Equiv.swap_apply_def, Fin.lt_def] at huv ⊢
      simp only [Fin.ext_iff] at hne ⊢
      split_ifs <;> omega
    by_cases h1 : a = i ∧ c = j
    · obtain ⟨rfl, rfl⟩ := h1
      rw [Equiv.swap_apply_left] at ha
      rw [Equiv.swap_apply_right] at hs ht
      rcases hsep with hs' | hs'
      · exact absurd (hs' t m ht ha) (lt_asymm hmt)
      · exact absurd (hs' s m hs ha) (lt_asymm hsm)
    by_cases h2 : c = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h2
      rw [Equiv.swap_apply_right] at hb
      rw [Equiv.swap_apply_left] at hs ht
      rcases hsep with hs' | hs'
      · exact absurd (hs' m s hb hs) (lt_asymm hsm)
      · exact absurd (hs' m t hb ht) (lt_asymm hmt)
    exact h.noCrossing _ _ _ s m t ha hb hs ht (hord a c hac h1) (hord c b hcb h2) hsm hmt

/-- An adjacent pair of columns carrying the whole degree of a row. -/
private theorem destabilisable_of_adjacent {d : Fin (n + 2) × Fin (n + 2) → ℕ}
    {x y r : Fin (n + 2)} (hr : r ≠ Fin.last (n + 1)) (hxy : (x : ℕ) + 1 = y)
    (hsum : 2 ≤ d (x, r) + d (y, r)) (h : IsWinged d) :
    ∃ (c : Fin (n + 1)) (r : Fin (n + 2)), r ≠ Fin.last (n + 1) ∧
      d (c.castSucc, r) + d (c.succ, r) = 2 := by
  have hy := y.isLt
  have hx : (x : ℕ) < n + 1 := by omega
  obtain rfl : y = (⟨x, hx⟩ : Fin (n + 1)).succ := Fin.ext hxy.symm
  refine ⟨⟨x, hx⟩, r, hr, le_antisymm ?_ hsum⟩
  exact (Finset.add_le_sum (f := fun x => d (x, r)) (fun _ _ => Nat.zero_le _) (mem_univ _)
    (mem_univ _) (ne_of_lt Fin.castSucc_lt_succ)).trans_eq (h.row_sum r hr)

/-- One step: destabilisation, or a commutation that makes a U-turn narrower. -/
private theorem step {d : Fin (n + 2) × Fin (n + 2) → ℕ} (h : IsWinged d) (k : ℕ)
    (hk : UTurn d k) (h2 : ∀ p, p ≠ (0, Fin.last (n + 1)) → d p ≠ 2) :
    (∃ (c : Fin (n + 1)) (r : Fin (n + 2)), r ≠ Fin.last (n + 1) ∧
      d (c.castSucc, r) + d (c.succ, r) = 2) ∨
    ∃ i j ra rb : Fin (n + 2), i ≠ 0 ∧ (i : ℕ) + 1 = j ∧ ra ≠ rb ∧
      (∀ ρ, InArc ra rb ρ → d (i, ρ) = 0) ∧ (∀ ρ, InArc rb ra ρ → d (j, ρ) = 0) ∧
      IsWinged (Grid.swapWeight i j d) ∧ ∃ k' < k, UTurn (Grid.swapWeight i j d) k' := by
  classical
  let w := Nat.find (⟨k, hk⟩ : ∃ k, UTurn d k)
  obtain ⟨a, b, r, ea, eb, hab, hle, ha, hb, hea, heb, hra, hrb, hgap⟩ :=
    Nat.find_spec (⟨k, hk⟩ : ∃ k, UTurn d k)
  have hwk : w ≤ k := Nat.find_min' _ hk
  have hmin : ∀ k', UTurn d k' → (b : ℕ) ≤ a + k' := fun k' hk' =>
    hle.trans (Nat.add_le_add_left (Nat.find_min' _ hk') _)
  have box := fun {x j : Fin (n + 2)} =>
    box_empty h h2 ha hb hea heb hrb hgap hmin (x := x) (j := j)
  have hwidth : (b : ℕ) - a ≤ k := by omega
  have hrl : r ≠ Fin.last (n + 1) := ne_of_lt (hra.trans_le (Fin.le_last _))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.lt_def.1 hab)) with hone | hwide
  · exact Or.inl (destabilisable_of_adjacent (x := a) (y := b) hrl hone (by omega) h)
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab)
  have hpos : ∀ x, a < x → x ≠ 0 := fun x hx => ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hx)
  -- the row of the U-turn meets no column inside
  have hout : ∀ x, a < x → x < b → d (x, r) = 0 := fun x hax hxb => by
    by_contra h0
    rcases eq_or_eq (h.row_sum r hrl) ha hb (ne_of_lt hab) (Nat.pos_of_ne_zero h0) with rfl | rfl
    · exact lt_irrefl _ hax
    · exact lt_irrefl _ hxb
  -- a column inside meets neither the row of the U-turn nor the box
  have inner : ∀ x e, a < x → x < b → r < e → e ≤ ea → e ≤ eb → d (x, e) = 0 →
      (∀ s, 0 < d (x, s) → s < r) ∨ ∀ s, 0 < d (x, s) → e < s := by
    intro x e hax hxb hre hea' heb' hd0
    have hout' : ∀ s, 0 < d (x, s) → s < r ∨ e < s := by
      intro s hs
      rcases lt_trichotomy s r with hsr | hsr | hsr
      · exact Or.inl hsr
      · rw [hsr, hout x hax hxb] at hs
        omega
      · rcases lt_trichotomy s e with hse | hse | hse
        · have := box hax hxb hsr (lt_of_lt_of_le hse hea') (lt_of_lt_of_le hse heb')
          omega
        · subst hse
          omega
        · exact Or.inr hse
    by_cases hall : ∀ s, 0 < d (x, s) → s < r
    · exact Or.inl hall
    · refine Or.inr fun s hs => ?_
      simp only [not_forall, not_lt] at hall
      obtain ⟨t, ht, htr⟩ := hall
      rcases hout' s hs with hsr | hse
      · refine (h.noCrossing a b x s r t ha hb hs ht hax hxb hsr (lt_of_le_of_ne htr ?_)).elim
        rintro rfl
        rcases hout' r ht with h' | h' <;> omega
      · exact hse
  -- the next row cyclically
  have hnext : ∀ e : Fin (n + 2), r < e → ∀ x, a < x →
      (∀ s, 0 < d (x, s) → s < r) ∨ (∀ s, 0 < d (x, s) → e < s) →
      ∃ q : Fin (n + 2), q ≠ r ∧ (∀ ρ, InArc r q ρ ↔ r ≤ ρ ∧ ρ ≤ e) ∧
        ∀ ρ, InArc q r ρ ↔ ¬(r ≤ ρ ∧ ρ ≤ e) := by
    intro e hre x hax hspan
    obtain ⟨s, -, hs⟩ := exists_ne_pos (h.col_sum x (hpos x hax)) (a := x)
      (h2 _ (by simp [hpos x hax]))
    by_cases he : (e : ℕ) + 1 < n + 2
    · refine ⟨⟨e + 1, he⟩, fun hq => ?_, fun ρ => ?_, fun ρ => ?_⟩
      · have := Fin.ext_iff.1 hq
        simp only [Fin.lt_def] at hre
        change (e : ℕ) + 1 = r at this
        omega
      all_goals
        simp only [InArc, Fin.lt_def, Fin.le_def] at hre ⊢
        omega
    · have hr0 : 0 < (r : ℕ) := by
        rcases hspan with hl | hl
        · exact (Nat.zero_le _).trans_lt (Fin.lt_def.1 (hl s hs))
        · exact absurd (Fin.lt_def.1 (hl s hs)) (by have := s.isLt; omega)
      refine ⟨⟨0, by omega⟩, fun hq => ?_, fun ρ => ?_, fun ρ => ?_⟩
      · have := Fin.ext_iff.1 hq
        change 0 = (r : ℕ) at this
        omega
      all_goals
        have := ρ.isLt
        simp only [InArc, Fin.lt_def, Fin.le_def] at hre ⊢
        omega
  -- from the first column the right side is the shorter one
  have ha0 : a = 0 → eb ≤ ea := by
    rintro rfl
    by_contra hlt
    rw [not_le] at hlt
    have hel : ea ≠ Fin.last (n + 1) := ne_of_lt (hlt.trans_le (Fin.le_last _))
    obtain ⟨z, hz0, hz⟩ := exists_ne_pos (h.row_sum ea hel) (a := 0) (h2 _ (by simp [hel]))
    have hzb : z < b := by
      rcases lt_trichotomy z b with hzb | hzb | hzb
      · exact hzb
      · subst hzb
        rcases eq_or_eq (h.col_sum z hb0) hb heb (ne_of_lt hrb) hz with e | e <;> omega
      · exact (h.noCrossing 0 z b r ea eb hea hz hb heb hab hzb hra hlt).elim
    have hzpos : (0 : Fin (n + 2)) < z := Fin.pos_iff_ne_zero.2 hz0
    obtain ⟨e, hne, he⟩ := exists_ne_pos (h.col_sum z hz0) (a := ea) (h2 _ (by simp [hz0]))
    rcases lt_or_gt_of_ne hne with helt | hegt
    · rcases lt_trichotomy e r with her | her | her
      · exact h.noCrossing 0 b z e r ea ha hb he hz hzpos hzb her hra
      · rw [her, hout z hzpos hzb] at he
        exact lt_irrefl 0 he
      · rw [box hzpos hzb her helt (helt.trans hlt)] at he
        exact lt_irrefl 0 he
    · obtain ⟨ea', hea', hlt', hgap'⟩ :=
        exists_next h.corner_pos (lt_of_le_of_ne (Fin.le_last ea) hel)
      have := hmin z ⟨0, z, ea, ea', e, hzpos, by simp, hea, hz, hea', he, hlt', hegt, hgap'⟩
      simp only [Fin.val_zero, zero_add] at this
      omega
  -- the marks of the two sides
  have hcolb : ∀ s, 0 < d (b, s) → s = r ∨ s = eb := fun s hs =>
    eq_or_eq (h.col_sum b hb0) hb heb (ne_of_lt hrb) hs
  have hbn := b.isLt
  by_cases hle' : eb ≤ ea
  · -- move the right side to the left
    have hi : (b : ℕ) - 1 < n + 2 := by omega
    let i : Fin (n + 2) := ⟨b - 1, hi⟩
    have hij : (i : ℕ) + 1 = b := by simp only [i]; omega
    have hai : a < i := Fin.lt_def.2 (by simp only [i]; omega)
    have hib : i < b := Fin.lt_def.2 (by omega)
    by_cases hd0 : d (i, eb) = 0
    swap
    · by_cases hl : eb = Fin.last (n + 1)
      · obtain ⟨s, hs, hs'⟩ := exists_ne_pos (h.col_sum i (hpos i hai)) (a := eb)
          (h2 _ (by simp [hpos i hai]))
        have hse : s < eb := lt_of_le_of_ne (hl ▸ Fin.le_last s) hs
        rcases lt_trichotomy s r with hsr | hsr | hsr
        · exact (h.noCrossing a b i s r eb ha hb hs' (Nat.pos_of_ne_zero hd0) hai hib hsr
            hrb).elim
        · rw [hsr, hout i hai hib] at hs'
          omega
        · rw [box hai hib hsr (lt_of_lt_of_le hse hle') hse] at hs'
          omega
      · exact Or.inl (destabilisable_of_adjacent (x := i) (y := b) hl hij (by omega) h)
    have hspan := inner i eb hai hib hrb hle' le_rfl hd0
    obtain ⟨q, hqr, hq1, hq2⟩ := hnext eb hrb i hai hspan
    refine Or.inr ⟨i, b, r, q, hpos i hai, hij, hqr.symm, fun ρ hρ => ?_, fun ρ hρ => ?_, ?_, ?_⟩
    · rw [hq1] at hρ
      by_contra hne
      rcases hspan with hl | hl <;>
        have := hl ρ (Nat.pos_of_ne_zero hne) <;> omega
    · rw [hq2] at hρ
      by_contra hne
      rcases hcolb ρ (Nat.pos_of_ne_zero hne) with rfl | rfl <;> omega
    · refine h.swapWeight (hpos i hai) hij
        (hspan.imp (fun hl s t hs ht => ?_) fun hl s t hs ht => ?_)
      · rcases hcolb t ht with rfl | rfl <;> have := hl s hs <;> omega
      · rcases hcolb t ht with rfl | rfl <;> have := hl s hs <;> omega
    · refine ⟨(b : ℕ) - a - 1, by omega, a, i, r, ea, eb, hai, by simp only [i]; omega, ?_, ?_, ?_,
        ?_, hra, hrb, ?_⟩ <;>
        simp only [Grid.swapWeight, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (ne_of_lt hai) (ne_of_lt hab)] <;> assumption
  · -- move the left side to the right
    have hane : a ≠ 0 := fun e => hle' (ha0 e)
    rw [not_le] at hle'
    have hel : ea ≠ Fin.last (n + 1) := ne_of_lt (hle'.trans_le (Fin.le_last _))
    have hcola : ∀ s, 0 < d (a, s) → s = r ∨ s = ea := fun s hs =>
      eq_or_eq (h.col_sum a hane) ha hea (ne_of_lt hra) hs
    let j : Fin (n + 2) := ⟨a + 1, by omega⟩
    have hij : (a : ℕ) + 1 = j := rfl
    have haj : a < j := Fin.lt_def.2 (by simp only [j]; omega)
    have hjb : j < b := Fin.lt_def.2 (by simp only [j]; omega)
    by_cases hd0 : d (j, ea) = 0
    swap
    · exact Or.inl (destabilisable_of_adjacent (x := a) (y := j) hel hij (by omega) h)
    have hspan := inner j ea haj hjb hra le_rfl hle'.le hd0
    obtain ⟨q, hqr, hq1, hq2⟩ := hnext ea hra j haj hspan
    refine Or.inr ⟨a, j, q, r, hane, hij, hqr, fun ρ hρ => ?_, fun ρ hρ => ?_, ?_, ?_⟩
    · rw [hq2] at hρ
      by_contra hne
      rcases hcola ρ (Nat.pos_of_ne_zero hne) with rfl | rfl <;> omega
    · rw [hq1] at hρ
      by_contra hne
      rcases hspan with hl | hl <;>
        have := hl ρ (Nat.pos_of_ne_zero hne) <;> omega
    · refine h.swapWeight hane hij
        (hspan.symm.imp (fun hl s t hs ht => ?_) fun hl s t hs ht => ?_)
      · rcases hcola s hs with rfl | rfl <;> have := hl t ht <;> omega
      · rcases hcola s hs with rfl | rfl <;> have := hl t ht <;> omega
    · refine ⟨(b : ℕ) - a - 1, by omega, j, b, r, ea, eb, hjb, by simp only [j]; omega, ?_, ?_, ?_,
        ?_, hra, hrb, ?_⟩ <;>
        simp only [Grid.swapWeight, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) (ne_of_gt hjb)] <;> assumption

/-- **Induction on winged grids.**  A property holds for all winged grids if it holds for those
with a row other than the last whose degree lies in two adjacent columns and for those with a
cell of degree two in the last row beside the corner, and passes back along the exchange of two
adjacent columns other than the first with disjoint spans. -/
theorem induction_on {n : ℕ} {P : (Fin (n + 2) × Fin (n + 2) → ℕ) → Prop}
    (base : ∀ d, IsWinged d →
      (∃ (c : Fin (n + 1)) (r : Fin (n + 2)), r ≠ Fin.last (n + 1) ∧
        d (c.castSucc, r) + d (c.succ, r) = 2) → P d)
    (base_double : ∀ d, IsWinged d → ∀ x, x ≠ 0 → d (x, Fin.last (n + 1)) = 2 → P d)
    (swap : ∀ (d : Fin (n + 2) × Fin (n + 2) → ℕ) (i j ra rb : Fin (n + 2)), IsWinged d →
      i ≠ 0 → (i : ℕ) + 1 = j → ra ≠ rb → (∀ ρ, InArc ra rb ρ → d (i, ρ) = 0) →
      (∀ ρ, InArc rb ra ρ → d (j, ρ) = 0) → IsWinged (Grid.swapWeight i j d) →
      P (Grid.swapWeight i j d) → P d)
    {d : Fin (n + 2) × Fin (n + 2) → ℕ} (h : IsWinged d) : P d := by
  have double : ∀ d, IsWinged d → (∃ p, p ≠ (0, Fin.last (n + 1)) ∧ d p = 2) → P d := by
    rintro d hd ⟨⟨x, r⟩, hne, hp⟩
    by_cases hr : r = Fin.last (n + 1)
    · subst hr
      exact base_double d hd x (fun e => hne (by rw [e])) hp
    refine base d hd ?_
    by_cases hx : (x : ℕ) + 1 < n + 2
    · exact destabilisable_of_adjacent (x := x) (y := ⟨x + 1, hx⟩) hr rfl (by omega) hd
    · exact destabilisable_of_adjacent (x := ⟨x - 1, by omega⟩) (y := x) hr
        (by change (x : ℕ) - 1 + 1 = x; omega) (by omega) hd
  suffices key : ∀ k d, IsWinged d → UTurn d k → P d by
    by_cases hp : ∃ p, p ≠ (0, Fin.last (n + 1)) ∧ d p = 2
    · exact double d h hp
    · obtain ⟨k, hk⟩ := exists_uTurn h (fun p hne hd => hp ⟨p, hne, hd⟩)
      exact key k d h hk
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hd hk
    by_cases hp : ∃ p, p ≠ (0, Fin.last (n + 1)) ∧ d p = 2
    · exact double d hd hp
    rcases step hd k hk (fun p hne h => hp ⟨p, hne, h⟩) with
      hb | ⟨i, j, ra, rb, hi0, hij, hab, hi, hj, hd', k', hk', hu⟩
    · exact base d hd hb
    · exact swap d i j ra rb hd hi0 hij hab hi hj hd' (ih k' hk' _ hd' hu)

/-- **Destabilisation keeps a grid winged.** -/
theorem deleteRowDegree {n : ℕ} {d : Fin (n + 2) × Fin (n + 2) → ℕ} (h : IsWinged d)
    {c : Fin (n + 1)} {r : Fin (n + 2)} (hrl : r ≠ Fin.last (n + 1))
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) :
    IsWinged (Grid.deleteRowDegree c r d) := by
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  have hfib := predAbove_eq_self_iff c
  have hoff : ∀ l, c.predAbove l ≠ c → d (l, r) = 0 := fun l hl => by
    rw [Ne, hfib, not_or] at hl
    exact h.eq_zero_of_row hrl hne hr hl.1 hl.2
  have hzero : ∀ {x : Fin (n + 1)}, x ≠ 0 → ∀ l, c.predAbove l = x → l ≠ 0 := by
    rintro x hx l hl rfl
    exact hx (hl.symm.trans (Fin.predAbove_right_zero (i := c)))
  have hpos : ∀ q, 0 < Grid.deleteRowDegree c r d q →
      ∃ l, c.predAbove l = q.1 ∧ 0 < d (l, r.succAbove q.2) := by
    intro q hq
    obtain ⟨l, hl, hne'⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hq)
    exact ⟨l, (mem_filter.1 hl).2, Nat.pos_of_ne_zero hne'⟩
  refine ⟨fun y hy => ?_, fun x hx => ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (h.row_sum (r.succAbove y) fun e => hy ((succAbove_eq_last_iff hrl y).1 e))
    exact sum_fiberwise univ c.predAbove fun l => d (l, r.succAbove y)
  · simp only [Grid.deleteRowDegree]
    rw [sum_comm]
    have hs : ∀ l, l ≠ 0 → ∑ y, d (l, r.succAbove y) = 2 - d (l, r) := fun l hl => by
      have := Fin.sum_univ_succAbove (fun y => d (l, y)) r
      rw [h.col_sum l hl] at this
      omega
    rw [sum_congr rfl fun l hl => hs l (hzero hx l (mem_filter.1 hl).2)]
    by_cases hxc : x = c
    · subst hxc
      rw [show (univ.filter fun l => x.predAbove l = x) = {x.castSucc, x.succ} by
        ext l; simp [hfib l], sum_pair hne]
      omega
    · obtain ⟨l, rfl⟩ : ∃ l, c.predAbove l = x :=
        ⟨c.castSucc.succAbove x, c.predAbove_succAbove x⟩
      have huniq : ∀ l', c.predAbove l' = c.predAbove l → l' = l := fun l' e =>
        eq_of_predAbove_eq_of_ne e (e ▸ hxc)
      rw [show (univ.filter fun l' => c.predAbove l' = c.predAbove l) = {l} by
        ext l'; simpa using ⟨huniq l', fun e => by rw [e]⟩, sum_singleton, hoff l hxc]
  · rw [Grid.deleteRowDegree, (succAbove_eq_last_iff hrl _).2 rfl]
    exact h.corner_pos.trans_le (single_le_sum (f := fun l => d (l, Fin.last (n + 1)))
      (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, Fin.predAbove_right_zero (i := c)⟩))
  · intro a b x s y t ha hb hs ht hax hxb hsy hyt
    obtain ⟨la, hla, hda⟩ := hpos (a, y) ha
    obtain ⟨lb, hlb, hdb⟩ := hpos (b, y) hb
    obtain ⟨ls, hls, hds⟩ := hpos (x, s) hs
    obtain ⟨lt', hlt, hdt⟩ := hpos (x, t) ht
    simp only at hla hlb hls hlt hda hdb hds hdt
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hax)
    have hsy' : r.succAbove s < r.succAbove y := Fin.succAbove_lt_succAbove_iff.2 hsy
    have hyt' : r.succAbove y < r.succAbove t := Fin.succAbove_lt_succAbove_iff.2 hyt
    have hleft : ∀ l, c.predAbove l = x → la < l ∧ l < lb := by
      intro l hl
      refine ⟨lt_of_not_ge fun hge => ?_, lt_of_not_ge fun hge => ?_⟩
      · have := Fin.predAbove_right_monotone c hge
        rw [hl, hla] at this
        exact (not_le.2 hax) this
      · have := Fin.predAbove_right_monotone c hge
        rw [hl, hlb] at this
        exact (not_le.2 hxb) this
    by_cases hst : ls = lt'
    · subst hst
      exact h.noCrossing la lb ls _ _ _ hda hdb hds hdt (hleft ls hls).1 (hleft ls hls).2 hsy' hyt'
    · have hxc : x = c := by
        by_contra hx
        exact hst (eq_of_predAbove_eq_of_ne (hls.trans hlt.symm) (hls ▸ hx))
      subst hxc
      have hone : ∀ l y', x.predAbove l = x → y' ≠ r → 0 < d (l, y') → d (l, r) ≤ 1 := by
        intro l y' hl hy' hd
        have h1 : d (l, y') + d (l, r) ≤ ∑ z, d (l, z) :=
          Finset.add_le_sum (f := fun z => d (l, z)) (fun z _ => Nat.zero_le _)
            (mem_univ y') (mem_univ r) hy'
        rw [h.col_sum l (hzero hx0 l hl)] at h1
        omega
      have h1 := hone ls _ hls (Fin.succAbove_ne r s) hds
      have h2 := hone lt' _ hlt (Fin.succAbove_ne r t) hdt
      have hboth : 0 < d (ls, r) ∧ 0 < d (lt', r) := by
        rcases (hfib ls).1 hls with rfl | rfl <;> rcases (hfib lt').1 hlt with rfl | rfl <;>
          first
            | exact absurd rfl hst
            | omega
      rcases lt_or_gt_of_ne (Fin.succAbove_ne r y) with hr' | hr'
      · exact h.noCrossing la lb ls _ _ r hda hdb hds hboth.1 (hleft ls hls).1 (hleft ls hls).2
          hsy' hr'
      · exact h.noCrossing la lb lt' r _ _ hda hdb hboth.2 hdt (hleft lt' hlt).1 (hleft lt' hlt).2
          hr' hyt'

end IsWinged

end Grid
