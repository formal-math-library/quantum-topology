/-
Resolutions of a partially closed braid word whose cut strands run through.
-/
import Canon.Lemmas.Dowlin.DesignedGrid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Through states of a partially closed braid word

Close all but the first `n` strands of a braid word on `m` strands and smooth every letter, those
in the set `R` by a cup and a cap.  The result is through if its points can be coloured by `1`,
`0` and `-1` so that the colour is constant along the vertical segments and the closing arcs,
changes sign at cups and caps and is `1` at the `2 n` cut ends: no component then has both ends
at the bottom or both at the top.  The sum of the colours to the left of a point, less one where
the colour is `-1`, is constant along a component, so it numbers the cut strands without any
planar topology.

The main result is that turning back the first turned letter of the lowest position keeps a state
through (`Grid.BraidGrid.IsThrough.update_lowest`); this makes the subcube of the through states
simply connected.

## Main declarations

* `Grid.BraidGrid.StateJoin`, `Grid.BraidGrid.IsThroughColouring`, `Grid.BraidGrid.IsThrough`.
* `Grid.BraidGrid.IsThrough.update_lowest`.
-/

open Finset Function

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : ℕ) (R : Fin w.length → Bool)

/-- Two points of the levels between the letters that one segment of the smoothing joins: a
vertical segment, a cup or cap of a turned letter, or a closing arc. -/
inductive StateJoin : Fin (w.length + 1) × Fin m → Fin (w.length + 1) × Fin m → Prop
  /-- A vertical segment beside a letter or through a letter that is not turned. -/
  | vertical (t : Fin w.length) (k : Fin m) (h : k ∈ ({lo w t, hi w t} : Finset _) → R t = false) :
      StateJoin (t.castSucc, k) (t.succ, k)
  /-- The lower arc of a turned letter. -/
  | lower (t : Fin w.length) (h : R t = true) : StateJoin (t.castSucc, lo w t) (t.castSucc, hi w t)
  /-- The upper arc of a turned letter. -/
  | upper (t : Fin w.length) (h : R t = true) : StateJoin (t.succ, lo w t) (t.succ, hi w t)
  /-- A closing arc. -/
  | closing (k : Fin m) (h : n ≤ k) : StateJoin (0, k) (Fin.last w.length, k)

/-- A colouring that shows a state to be through. -/
structure IsThroughColouring (c : Fin (w.length + 1) × Fin m → ℤ) : Prop where
  /-- Vertical segments keep the colour. -/
  vertical : ∀ (t : Fin w.length) (k : Fin m),
    (k ∈ ({lo w t, hi w t} : Finset _) → R t = false) → c (t.castSucc, k) = c (t.succ, k)
  /-- Lower arcs change the sign. -/
  lower : ∀ t, R t = true → c (t.castSucc, lo w t) + c (t.castSucc, hi w t) = 0
  /-- Upper arcs change the sign. -/
  upper : ∀ t, R t = true → c (t.succ, lo w t) + c (t.succ, hi w t) = 0
  /-- Closing arcs keep the colour. -/
  closing : ∀ k : Fin m, n ≤ k → c (0, k) = c (Fin.last w.length, k)
  /-- The cut strands leave the bottom upwards. -/
  bottom : ∀ k : Fin m, (k : ℕ) < n → c (0, k) = 1
  /-- The cut strands arrive at the top upwards. -/
  top : ∀ k : Fin m, (k : ℕ) < n → c (Fin.last w.length, k) = 1

/-- The state is through. -/
def IsThrough : Prop := ∃ c, IsThroughColouring w n R c

variable {w n R}

/-- Points joined to a cut end, at the bottom or at the top. -/
def IsReached (x : Fin (w.length + 1) × Fin m) : Prop :=
  ∃ (k : Fin m) (s : Fin (w.length + 1)), (k : ℕ) < n ∧ (s = 0 ∨ s = Fin.last w.length) ∧
    Relation.EqvGen (StateJoin w n R) (s, k) x

/-- The number of the cut strand read at a point. -/
def strandIndex (c : Fin (w.length + 1) × Fin m → ℤ) (x : Fin (w.length + 1) × Fin m) : ℤ :=
  (∑ k ∈ univ.filter (· < x.2), c (x.1, k)) + min (c x) 0

/-- The positions of a letter are neighbours. -/
theorem lo_val_add_one (t : Fin w.length) : (hi w t).val = (lo w t).val + 1 := rfl

/-- The step of the sums from the left, at a position. -/
theorem sum_lt_succ {f : Fin m → ℤ} {a b : Fin m} (h : (b : ℕ) = a + 1) :
    ∑ k ∈ univ.filter (· < b), f k = (∑ k ∈ univ.filter (· < a), f k) + f a := by
  rw [show univ.filter (· < b) = insert a (univ.filter (· < a)) by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega,
    sum_insert (by simp)]
  ring

namespace IsThroughColouring

variable {c : Fin (w.length + 1) × Fin m → ℤ} (h : IsThroughColouring w n R c)

include h

/-- The colour is the same up to sign along a component. -/
theorem abs_eq {x y : Fin (w.length + 1) × Fin m} (hxy : Relation.EqvGen (StateJoin w n R) x y) :
    |c x| = |c y| := by
  induction hxy with
  | rel x y hxy =>
    cases hxy with
    | vertical t k hk => rw [h.vertical t k hk]
    | lower t ht => rw [eq_neg_of_add_eq_zero_left (h.lower t ht), abs_neg]
    | upper t ht => rw [eq_neg_of_add_eq_zero_left (h.upper t ht), abs_neg]
    | closing k hk => rw [h.closing k hk]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A point joined to a cut end has colour `1` or `-1`. -/
theorem abs_eq_one {x : Fin (w.length + 1) × Fin m} (hx : IsReached (n := n) (R := R) x) :
    |c x| = 1 := by
  obtain ⟨k, s, hk, hs, hkx⟩ := hx
  rw [← h.abs_eq hkx]
  rcases hs with rfl | rfl
  · rw [h.bottom k hk, abs_one]
  · rw [h.top k hk, abs_one]

/-- A colouring that is not zero only on the components of the cut ends. -/
theorem exists_reached :
    ∃ c', IsThroughColouring w n R c' ∧
      ∀ x, c' x ≠ 0 → IsReached (n := n) (R := R) x := by
  classical
  let c' : Fin (w.length + 1) × Fin m → ℤ := fun x =>
    if IsReached (n := n) (R := R) x then c x else 0
  have hjoin : ∀ {x y}, StateJoin w n R x y →
      (IsReached (n := n) (R := R) x ↔ IsReached (n := n) (R := R) y) := fun hxy =>
    ⟨fun ⟨k, s, hk, hs, e⟩ => ⟨k, s, hk, hs, e.trans _ _ _ (.rel _ _ hxy)⟩,
      fun ⟨k, s, hk, hs, e⟩ => ⟨k, s, hk, hs, e.trans _ _ _ (.symm _ _ (.rel _ _ hxy))⟩⟩
  refine ⟨c', ⟨fun t k hk => ?_, fun t ht => ?_, fun t ht => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩, fun x hx => ?_⟩
  · simp only [c', hjoin (.vertical t k hk), h.vertical t k hk]
  · simp only [c', hjoin (.lower t ht)]
    split_ifs
    · exact h.lower t ht
    · rfl
  · simp only [c', hjoin (.upper t ht)]
    split_ifs
    · exact h.upper t ht
    · rfl
  · simp only [c', hjoin (.closing k hk), h.closing k hk]
  · exact (if_pos (show IsReached (n := n) (R := R) (0, k) from
      ⟨k, 0, hk, Or.inl rfl, .refl _⟩)).trans (h.bottom k hk)
  · exact (if_pos (show IsReached (n := n) (R := R) (Fin.last w.length, k) from
      ⟨k, _, hk, Or.inr rfl, .refl _⟩)).trans (h.top k hk)
  · by_contra hno
    exact hx (if_neg hno)

/-- The colours are at most one in absolute value where they are not zero, so that the number of
the strand is constant along segments. -/
theorem strandIndex_eq (hu : ∀ x, c x ≠ 0 → |c x| = 1) {x y : Fin (w.length + 1) × Fin m}
    (hxy : Relation.EqvGen (StateJoin w n R) x y) (hx : c x ≠ 0) :
    strandIndex c x = strandIndex c y := by
  induction hxy with
  | rel x y hxy =>
    cases hxy with
    | vertical t k hk =>
      have key : ∑ j ∈ univ.filter (· < k), c (t.castSucc, j) =
          ∑ j ∈ univ.filter (· < k), c (t.succ, j) := by
        by_cases hR : R t = false
        · exact sum_congr rfl fun j _ => h.vertical t j fun _ => hR
        rw [Bool.not_eq_false] at hR
        have hk' : k ≠ lo w t ∧ k ≠ hi w t := by
          by_contra hc
          rw [not_and_or, not_not, not_not] at hc
          exact absurd (hk (by simpa using hc)) (by simp [hR])
        have h1 := lo_val_add_one (w := w) t
        by_cases hlt : k < lo w t
        · refine sum_congr rfl fun j hj => h.vertical t j fun hmem => absurd hmem ?_
          have hj' := (mem_filter.1 hj).2
          simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.lt_def] at hj' hlt ⊢
          omega
        · have hbig : hi w t < k := by
            simp only [Fin.ext_iff, ne_eq, Fin.lt_def] at hk' hlt ⊢
            omega
          have hsub : ({lo w t, hi w t} : Finset (Fin m)) ⊆ univ.filter (· < k) := by
            intro j hj
            simp only [mem_insert, mem_singleton, Fin.ext_iff] at hj
            simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hbig ⊢
            omega
          rw [← sum_sdiff hsub, ← sum_sdiff hsub, sum_pair (lo_ne_hi w t),
            sum_pair (lo_ne_hi w t), h.lower t hR, h.upper t hR]
          congr 1
          exact sum_congr rfl fun j hj => h.vertical t j fun hmem =>
            absurd hmem (mem_sdiff.1 hj).2
      simp only [strandIndex, key, h.vertical t k hk]
    | lower t ht =>
      have e := h.lower t ht
      have h1 := hu _ hx
      simp only [strandIndex, sum_lt_succ (f := fun j => c (t.castSucc, j))
        (lo_val_add_one (w := w) t)]
      rcases abs_choice (c (t.castSucc, lo w t)) with ha | ha <;> rw [ha] at h1 <;> omega
    | upper t ht =>
      have e := h.upper t ht
      have h1 := hu _ hx
      simp only [strandIndex, sum_lt_succ (f := fun j => c (t.succ, j))
        (lo_val_add_one (w := w) t)]
      rcases abs_choice (c (t.succ, lo w t)) with ha | ha <;> rw [ha] at h1 <;> omega
    | closing k hk =>
      simp only [strandIndex, h.closing k hk]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) < n
      · rw [h.bottom j hj, h.top j hj]
      · exact h.closing j (not_lt.1 hj)
  | refl x => rfl
  | symm x y hyx ih =>
    exact (ih fun h0 => hx (abs_eq_zero.1 (by rw [← h.abs_eq hyx, h0, abs_zero]))).symm
  | trans x y z hxy _ ih₁ ih₂ =>
    exact (ih₁ hx).trans (ih₂ fun h0 => hx (abs_eq_zero.1 (by rw [h.abs_eq hxy, h0, abs_zero])))

end IsThroughColouring

/-- The alternating colour of the positions. -/
def alternating (x : Fin (w.length + 1) × Fin m) : ℤ := (-1) ^ (x.2 : ℕ)

/-- **Turning back the first turned letter of the lowest position keeps a state through.** -/
theorem IsThrough.update_lowest {t : Fin w.length} (hR : IsThrough w n R) (ht : R t = true)
    (hpos : ∀ s, R s = true → pos w t ≤ pos w s)
    (hfirst : ∀ s, R s = true → pos w s = pos w t → t ≤ s) :
    IsThrough w n (update R t false) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hR
  set R' := update R t false with hR'
  have hoff : ∀ s, R' s = true → s ≠ t ∧ R s = true := fun s hs => by
    have hne : s ≠ t := fun e => by rw [e, hR', update_self] at hs; simp at hs
    exact ⟨hne, by rwa [hR', update_of_ne hne] at hs⟩
  by_cases hpn : n ≤ pos w t
  · -- no turned letter touches a cut strand
    refine ⟨fun x => if (x.2 : ℕ) < n then 1 else 0, fun s k _ => rfl, fun s hs => ?_, fun s hs => ?_,
      fun k hk => rfl, fun k hk => by simp [hk], fun k hk => by simp [hk]⟩
    all_goals
      have h1 := hpos s (hoff s hs).2
      have h2 := lo_val_add_one (w := w) s
      have h3 : (lo w s).val = pos w s := rfl
      simp only
      rw [if_neg (by omega), if_neg (by omega), add_zero]
  rw [not_le] at hpn
  obtain ⟨c, hc, hreach⟩ := hc₀.exists_reached
  have hu : ∀ x, c x ≠ 0 → |c x| = 1 := fun x hx => hc.abs_eq_one (hreach x hx)
  -- below the lowest position everything is vertical
  have hcol : ∀ (k : Fin m) (s : Fin (w.length + 1)), (k : ℕ) < pos w t → c (s, k) = 1 := by
    intro k s hk
    induction s using Fin.induction with
    | zero => exact hc.bottom k (by omega)
    | succ i ih =>
      rw [← hc.vertical i k fun hmem => ?_]
      · exact ih
      · by_contra hR
        have h1 := hpos i (Bool.not_eq_false _ ▸ hR)
        have h2 := lo_val_add_one (w := w) i
        have h3 : (lo w i).val = pos w i := rfl
        simp only [mem_insert, mem_singleton, Fin.ext_iff] at hmem
        omega
  -- up to the letter the lowest position is vertical
  have hbelow : ∀ s : Fin (w.length + 1), (s : ℕ) ≤ t → c (s, lo w t) = 1 := by
    intro s hs
    induction s using Fin.induction with
    | zero => exact hc.bottom _ hpn
    | succ i ih =>
      simp only [Fin.val_succ] at hs
      rw [← hc.vertical i _ fun hmem => ?_]
      · exact ih (by simp only [Fin.val_castSucc]; omega)
      · by_contra hR
        have h0 := Bool.not_eq_false _ ▸ hR
        have h1 := hpos i h0
        have h2 := lo_val_add_one (w := w) i
        have h3 : (lo w i).val = pos w i := rfl
        have h4 : (lo w t).val = pos w t := rfl
        simp only [mem_insert, mem_singleton, Fin.ext_iff] at hmem
        have h5 : t ≤ i := hfirst i h0 (by omega)
        simp only [Fin.le_def] at h5
        omega
  set x₀ : Fin (w.length + 1) × Fin m := (t.succ, lo w t) with hx₀
  -- a point above the letter is not on a strand to the left
  have hleft : c x₀ ≠ -1 := by
    intro hx
    obtain ⟨k, s, hk, hs, hjoin⟩ := hreach x₀ (by rw [hx]; norm_num)
    have hcs : c (s, k) = 1 := by
      rcases hs with rfl | rfl
      · exact hc.bottom k hk
      · exact hc.top k hk
    have hsum : ∀ (s' : Fin (w.length + 1)),
        ∑ j ∈ univ.filter (· < lo w t), c (s', j) = pos w t := fun s' => by
      rw [sum_congr rfl fun j hj => hcol j s' (Fin.lt_def.1 (mem_filter.1 hj).2),
        sum_const, nsmul_one]
      have : univ.filter (· < lo w t) = Finset.Iio (lo w t) := by ext; simp
      rw [this, Fin.card_Iio]
      rfl
    have hidx := hc.strandIndex_eq hu hjoin (by rw [hcs]; norm_num)
    have hk' : strandIndex c (s, k) = k := by
      have : ∀ j : Fin m, j < k → c (s, j) = 1 := fun j hj => by
        rcases hs with rfl | rfl
        · exact hc.bottom j (by simp only [Fin.lt_def] at hj; omega)
        · exact hc.top j (by simp only [Fin.lt_def] at hj; omega)
      rw [strandIndex, sum_congr rfl fun j hj => this j (mem_filter.1 hj).2, hcs, sum_const,
        nsmul_one, show univ.filter (· < k) = Finset.Iio k by ext; simp, Fin.card_Iio]
      simp
    rw [hk', strandIndex, hx₀, hsum, ← hx₀, hx] at hidx
    norm_num at hidx
    -- the strand with that number is a vertical column
    have hcolset : ∀ x y, Relation.EqvGen (StateJoin w n R) x y → (x.2 = k ↔ y.2 = k) := by
      intro x y e
      induction e with
      | rel x y e =>
        cases e with
        | vertical => exact Iff.rfl
        | lower s hs =>
          have h1 := hpos s hs
          have h2 := lo_val_add_one (w := w) s
          have h3 : (lo w s).val = pos w s := rfl
          simp only [Fin.ext_iff]
          omega
        | upper s hs =>
          have h1 := hpos s hs
          have h2 := lo_val_add_one (w := w) s
          have h3 : (lo w s).val = pos w s := rfl
          simp only [Fin.ext_iff]
          omega
        | closing => exact Iff.rfl
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have h4 : lo w t = k := (hcolset _ _ hjoin).1 rfl
    have h5 : ((lo w t).val : ℤ) = pos w t := rfl
    rw [h4] at h5
    omega
  -- recolour the component of the point when it is not of a cut strand
  let d : Fin (w.length + 1) × Fin m → ℤ := fun x =>
    if c x₀ = 0 ∧ Relation.EqvGen (StateJoin w n R) x₀ x
    then (-1) ^ pos w t * alternating x else c x
  have hjoin : ∀ {x y}, StateJoin w n R x y →
      (c x₀ = 0 ∧ Relation.EqvGen (StateJoin w n R) x₀ x ↔
        c x₀ = 0 ∧ Relation.EqvGen (StateJoin w n R) x₀ y) := fun hxy =>
    ⟨fun e => ⟨e.1, e.2.trans _ _ _ (.rel _ _ hxy)⟩,
      fun e => ⟨e.1, e.2.trans _ _ _ (.symm _ _ (.rel _ _ hxy))⟩⟩
  have halt : ∀ (s : Fin (w.length + 1)) (i : Fin w.length),
      alternating (s, lo w i) + alternating (s, hi w i) = 0 := fun s i => by
    simp only [alternating, lo_val_add_one, pow_succ]
    ring
  have hd : IsThroughColouring w n R d := by
    refine ⟨fun s k hk => ?_, fun s hs => ?_, fun s hs => ?_, fun k hk => ?_, fun k hk => ?_,
      fun k hk => ?_⟩
    · simp only [d, hjoin (.vertical s k hk), hc.vertical s k hk]
      rfl
    · simp only [d, hjoin (.lower s hs)]
      split_ifs
      · rw [← mul_add, halt, mul_zero]
      · exact hc.lower s hs
    · simp only [d, hjoin (.upper s hs)]
      split_ifs
      · rw [← mul_add, halt, mul_zero]
      · exact hc.upper s hs
    · simp only [d, hjoin (.closing k hk), hc.closing k hk]
      rfl
    · refine (if_neg fun e => ?_).trans (hc.bottom k hk)
      have := hc.abs_eq e.2
      rw [e.1, hc.bottom k hk] at this
      norm_num at this
    · refine (if_neg fun e => ?_).trans (hc.top k hk)
      have := hc.abs_eq e.2
      rw [e.1, hc.top k hk] at this
      norm_num at this
  have hup : d x₀ = 1 := by
    by_cases h0 : c x₀ = 0
    · rw [show d x₀ = _ from if_pos ⟨h0, .refl _⟩]
      show (-1 : ℤ) ^ pos w t * (-1) ^ (lo w t : ℕ) = 1
      rw [show (lo w t : ℕ) = pos w t from rfl, ← mul_pow]
      norm_num
    · rw [show d x₀ = c x₀ from if_neg fun e => h0 e.1]
      have h1 := hu x₀ h0
      rcases abs_choice (c x₀) with ha | ha <;> omega
  have hdn : d (t.castSucc, lo w t) = 1 := by
    refine (if_neg fun e => ?_).trans (hbelow _ (by simp))
    have := hc.abs_eq e.2
    rw [e.1, hbelow _ (by simp)] at this
    norm_num at this
  refine ⟨d, fun s k hk => ?_, fun s hs => hd.lower s (hoff s hs).2,
    fun s hs => hd.upper s (hoff s hs).2, hd.closing, hd.bottom, hd.top⟩
  by_cases hst : s = t
  · subst hst
    by_cases hk1 : k = lo w s
    · subst hk1
      rw [hdn]
      exact hup.symm
    by_cases hk2 : k = hi w s
    · subst hk2
      have e1 := hd.lower s ht
      have e2 := hd.upper s ht
      rw [hdn] at e1
      rw [show d (s.succ, lo w s) = 1 from hup] at e2
      omega
    · exact hd.vertical s k fun hmem => by simp [hk1, hk2] at hmem
  · exact hd.vertical s k fun hmem => by
      have := hk hmem
      rwa [hR', update_of_ne hst] at this

end Grid.BraidGrid
