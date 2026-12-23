import Canon.Lemmas.GarsideBaxter.Retraction.Matching
import Mathlib.Tactic.Ring

/-!
# The places of the descending chain of a word

The descending chain of atoms at the beginning of a word with a near head stays in the window. Its
places there are the digits of a number, padded with one past the window. Splitting keeps this
number, and any other merge to the lower word of a split lowers it.

* `GarsideBaxter.Retraction.Frame.place`: the place of an atom in the window.
* `GarsideBaxter.Retraction.Frame.scan`: the number.
* `GarsideBaxter.Retraction.Frame.scan_merge_lt`: merges lower it.
-/

namespace GarsideBaxter.Retraction.Frame

variable {W : Type*} [Group W] (F : Frame W)

/-- The index of an atom of the window, one past the window for the others. -/
def place (r : W) : ℕ :=
  if F.key r ≤ toLex (0, (F.window : ℤ)) then (ofLex (F.key r)).2.toNat else F.window + 1

/-- The place of an atom of the window. -/
theorem place_of_window {r : W} (h : F.key r ≤ toLex (0, (F.window : ℤ))) :
    (F.place r : ℤ) = (ofLex (F.key r)).2 ∧ (ofLex (F.key r)).1 = 0 ∧ F.place r ≤ F.window := by
  obtain ⟨n, hi, h0, hN⟩ := F.key_le_window_iff.1 h
  simp only [place, if_pos h]
  simp only [F.key_of_index hi, if_pos h0, ofLex_toLex]
  refine ⟨Int.toNat_of_nonneg h0.le, trivial, ?_⟩
  omega

/-- A place is at most one past the window. -/
theorem place_le (r : W) : F.place r ≤ F.window + 1 := by
  by_cases h : F.key r ≤ toLex (0, (F.window : ℤ))
  · exact (F.place_of_window h).2.2.trans (Nat.le_succ _)
  · simp [place, h]

/-- Smaller keys in the window have smaller places. -/
theorem place_lt {r r' : W} (h : F.key r < F.key r')
    (hr : F.key r ≤ toLex (0, (F.window : ℤ))) : F.place r < F.place r' := by
  obtain ⟨h1, h2, h3⟩ := F.place_of_window hr
  by_cases hr' : F.key r' ≤ toLex (0, (F.window : ℤ))
  · obtain ⟨h1', h2', -⟩ := F.place_of_window hr'
    rcases Prod.Lex.lt_iff.1 h with h | ⟨-, h⟩ <;> omega
  · rw [place.eq_def F r', if_neg hr']
    omega

/-- The base of the digits. -/
abbrev base : ℕ := F.window + 2

open Classical in
/-- The places along the descending chain at the beginning, as a number with `L` digits. -/
noncomputable def scan : ℕ → List W → ℕ
  | L + 1, x :: l => F.place (F.first x) * F.base ^ L +
      if F.len x = 1 ∧ ∃ y ∈ l.head?, F.key (F.first y) ≤ F.key x then scan L l
      else F.base ^ L - 1
  | _, _ => 0

/-- The number is smaller than the next power of the base. -/
theorem scan_lt (L : ℕ) (l : List W) : F.scan L l < F.base ^ L := by
  induction L generalizing l with
  | zero => simp [scan]
  | succ L ih =>
    rcases l with _ | ⟨x, l⟩
    · simp [scan]
    have hp : 0 < F.base ^ L := pow_pos (by simp [base]) _
    have h1 := Nat.mul_le_mul_right (F.base ^ L) (F.place_le (F.first x))
    have h2 := ih l
    have h3 : F.base ^ (L + 1) = (F.window + 1) * F.base ^ L + F.base ^ L := by
      rw [pow_succ]; ring
    rw [scan, h3]
    split_ifs <;> omega

/-- The first digit decides. -/
theorem scan_cons_lt (L : ℕ) (x : W) (l : List W) :
    F.scan (L + 1) (x :: l) < (F.place (F.first x) + 1) * F.base ^ L := by
  have hp : 0 < F.base ^ L := pow_pos (by simp [base]) _
  have := F.scan_lt L l
  rw [scan, add_one_mul]
  split_ifs <;> omega

/-- A smaller first digit gives a smaller number. -/
theorem scan_lt_scan (L : ℕ) {x y : W} {l k : List W}
    (h : F.place (F.first x) < F.place (F.first y)) :
    F.scan (L + 1) (x :: l) < F.scan (L + 1) (y :: k) := by
  refine (F.scan_cons_lt L x l).trans_le ((Nat.mul_le_mul_right _ h).trans ?_)
  rw [scan.eq_def F (L + 1) (y :: k)]
  exact Nat.le_add_right _ _

/-- A first digit in the window keeps the number below the padding. -/
theorem scan_lt_pad (L : ℕ) {x : W} {l : List W} (h : F.place (F.first x) ≤ F.window) :
    F.scan (L + 1) (x :: l) < F.base ^ (L + 1) - 1 := by
  have hp : 0 < F.base ^ L := pow_pos (by simp [base]) _
  have h1 := F.scan_cons_lt L x l
  have h2 := Nat.mul_le_mul_right (F.base ^ L) (Nat.succ_le_succ h)
  have h3 : F.base ^ (L + 1) = (F.window + 1) * F.base ^ L + F.base ^ L := by rw [pow_succ]; ring
  simp only [Nat.succ_eq_add_one] at h2
  omega

/-- Splitting keeps the number. -/
theorem Split.scan_eq {F : Frame W} {l m : List W} (h : F.Split l m) (hl : F.IsWord l) :
    ∀ L, F.scan L l = F.scan L m := by
  induction h with
  | @here g z l hg hk =>
    intro L
    rcases L with _ | L
    · rfl
    obtain ⟨hgz, he, -⟩ := IsWord.pair (a := []) hl
    have hz := F.len_pos (hgz.1 z (by simp))
    have hfirst : F.first (g * z) = F.first g := by
      simp [first, F.factors_mul hgz hg hk, F.factors_atom (hgz.le_w List.mem_cons_self) hg]
    rw [scan, scan, hfirst, if_neg, if_neg]
    · exact fun h => by omega
    · simp [hk.not_ge]
  | @cons p x y l m hp hk h ih =>
    intro L
    rcases L with _ | L
    · rfl
    have hl' := (hl.of_isInfix (List.infix_cons (List.infix_refl _))).1
    simp [scan, ih hl' L, h.first_head hl']

/-- An atom followed by something starting no higher merges to something starting lower. -/
theorem key_first_mul_lt {x y : W} (h : F.IsWord [x, y]) (hx : F.len x = 1)
    (hk : F.key (F.first y) ≤ F.key x) : F.key (F.first (x * y)) < F.key x := by
  have hxy : F.Le (x * y) F.w := by simpa using h.2.2
  have hxw : F.Le x F.w := h.le_w List.mem_cons_self
  have hyw : F.Le y F.w := h.le_w (by simp)
  have hle : F.Le x (x * y) := by simpa using h.le_prod (x := x) List.mem_cons_self
  refine (F.key_first_le hxy hx hle).lt_of_ne fun he => ?_
  have he' : F.len (x * y) = F.len x + F.len y := by simpa [Exact] using h.2.1
  have hne : x * y ≠ 1 := F.ne_one_of_len_pos (by omega)
  obtain ⟨t, ht⟩ := F.factors_eq_cons hxy hne
  obtain ⟨⟨hp, ha, hn⟩, hs⟩ := ht ▸ F.factors_spec hxy
  obtain ⟨h1, h2⟩ := F.first_spec hxy hne
  obtain hfx := F.key_injective _ _ h1 hx (h2.trans hxy) hxw he
  rw [hfx, List.prod_cons, mul_left_cancel_iff] at hp
  simp only [List.length_cons] at hn
  have hty := F.factors_eq hyw ⟨hp, fun r hr => ha r (List.mem_cons_of_mem _ hr), by omega⟩
    (List.pairwise_cons.1 hs).2
  obtain ⟨u, hu⟩ := F.factors_eq_cons hyw (h.1 y (by simp))
  have := (List.pairwise_cons.1 hs).1 (F.first y) (by rw [← hty, hu]; simp)
  rw [hfx] at this
  exact this.not_ge hk

/-- The lower word of a split with an atom at its head goes on along the descending chain. -/
theorem Split.of_atom {F : Frame W} {k : List W} {p v : W} {l : List W}
    (h : F.Split k (p :: v :: l)) (hk : F.IsWord k) (hp : F.len p = 1) :
    F.key (F.first v) ≤ F.key p ∧ ∃ k', F.IsWord k' ∧ F.Split k' (v :: l) := by
  generalize hm : p :: v :: l = m at h
  cases h with
  | @here g z l hg hlt =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hm
    have := (IsWord.pair (a := []) hk).2.1
    have := F.len_pos (hk.1 z (by simp))
    omega
  | @cons q x y l m hq hle h =>
    obtain ⟨rfl, hm'⟩ := List.cons.inj hm
    obtain ⟨rfl, rfl⟩ := List.cons.inj hm'
    have hk' := (hk.of_isInfix (List.infix_cons (List.infix_refl _))).1
    exact ⟨by rwa [h.first_head hk'], _, hk', h⟩

/-- **A merge to the lower word of another split lowers the number.** -/
theorem scan_merge_lt {L : ℕ} {x y : W} {a c m k : List W} (hw : F.IsWord (a ++ x :: y :: c))
    (hL : (a ++ x :: y :: c).length ≤ L) (hs : F.Split (a ++ x :: y :: c) m)
    (hv : F.key (F.first ((a ++ x :: y :: c).headD 1)) ≤ toLex (0, (F.window : ℤ)))
    (hk : F.IsWord k) (hks : F.Split k (a ++ (x * y) :: c)) (hne : a ++ (x * y) :: c ≠ m) :
    F.scan L (a ++ (x * y) :: c) < F.scan L (a ++ x :: y :: c) := by
  induction a generalizing L m k with
  | nil =>
    cases hs with
    | here => exact absurd rfl hne
    | cons hp hle h =>
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := L) (by simp at hL; omega)
      have hfirst : F.first x = x := by
        simp [first, F.factors_atom (hw.le_w List.mem_cons_self) hp]
      simp only [List.nil_append, List.headD_cons, hfirst] at hv
      refine F.scan_lt_scan L ?_
      rw [hfirst]
      have hlt := F.key_first_mul_lt (IsWord.pair (a := []) hw).1 hp hle
      exact F.place_lt hlt (hlt.le.trans hv)
  | cons p a ih =>
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := L) (by simp at hL; omega)
    have hw' := (hw.of_isInfix (List.infix_cons (List.infix_refl _))).1
    obtain ⟨v', t', hv'⟩ := List.exists_cons_of_ne_nil
      (l := a ++ (x * y) :: c) (by simp)
    simp only [List.cons_append, hv'] at hs hks hne ⊢
    generalize hl : a ++ x :: y :: c = t at hs
    simp only [List.cons_append, hl] at hv hL hw' ⊢
    cases hs with
    | @here _ z r hp hlt =>
      obtain ⟨hle', -⟩ := hks.of_atom hk hp
      rcases a with _ | ⟨u, a⟩
      · simp only [List.nil_append, List.cons.injEq] at hl hv'
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨rfl, rfl⟩ := hv'
        have hfirst : F.first p = p := by
          simp [first, F.factors_atom (hw.le_w List.mem_cons_self) hp]
        rw [List.headD_cons, hfirst] at hv
        obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := L) (by simp at hL; omega)
        rw [scan.eq_def F (L + 1 + 1), scan.eq_def F (L + 1 + 1) (p :: x :: y :: c)]
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left', hp,
          hle', hlt.not_ge, and_self, and_false, if_true, if_false]
        exact Nat.add_lt_add_left
          (F.scan_lt_pad L (F.place_of_window (hle'.trans hv)).2.2) _
      · simp only [List.cons_append, List.cons.injEq] at hl hv'
        obtain ⟨rfl, -⟩ := hl
        obtain ⟨rfl, -⟩ := hv'
        exact absurd hle' hlt.not_ge
    | @cons _ u y' r m' hp hle h =>
      obtain ⟨hle', k', hk', hks'⟩ := hks.of_atom hk hp
      have hfirst : F.first p = p := by
        simp [first, F.factors_atom (hw.le_w List.mem_cons_self) hp]
      rw [List.headD_cons, hfirst] at hv
      have := ih hw' (by simp [hl] at hL ⊢; omega) (hl ▸ h) (by simpa [hl] using hle.trans hv) hk'
        (hv' ▸ hks') (by simpa [hv'] using hne)
      rw [hl, hv'] at this
      rw [scan.eq_def F (L + 1), scan.eq_def F (L + 1) (p :: u :: r)]
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left', hp,
        hle, hle', and_self, if_true]
      exact Nat.add_lt_add_left this _

end GarsideBaxter.Retraction.Frame
