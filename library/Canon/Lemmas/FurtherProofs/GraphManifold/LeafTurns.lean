/-
The turns of a path in the order of a simply connected one-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafOrder

/-!
# Turns in leaf orders

Two points of a leaf order are joined by a zigzag of intervals.  A shortest path that begins upwards
and does not reach its end that way turns at a pair of points that are not separated from above.
This first turn does not depend on the zigzag.

## Main definitions

* `LeafOrder.Zigzag n x y`: the points `x` and `y` are joined by `n` intervals.
* `LeafOrder.Facing p q`: different points `p` and `q` with the same points just above them.
* `LeafOrder.Turn x m p q`: the path from `x` to `m` goes up to `p` and then down from `q`.

## Main statements

* `LeafOrder.exists_turn`: a shortest path that begins upwards and does not go on so turns.
* `LeafOrder.Turn.unique`: there is only one first turn.
-/

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

variable {L : Type u} [PartialOrder L] {a b l m p q t x y z w : L} {n k : ℕ}

/-- The points `x` and `y` are joined by `n` intervals. -/
inductive Zigzag : ℕ → L → L → Prop
  | refl (x : L) : Zigzag 0 x x
  | step {n : ℕ} {x y z : L} : Cmp x y → Zigzag n y z → Zigzag (n + 1) x z

/-- The different points `p` and `q` have the same points just above them. -/
def Facing (p q : L) : Prop := p ≠ q ∧ ∃ t, p < t ∧ ∀ w ≤ t, p < w ↔ q < w

/-- The path from `x` to `m` goes up to `p` and then down from `q`. -/
structure Turn (x m p q : L) : Prop where
  le : x ≤ p
  above : Above p m
  facing : Facing p q
  not_above : ¬ Above q m

theorem Zigzag.trans (h : Zigzag n x y) (h' : Zigzag k y z) : Zigzag (n + k) x z := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | @step n _ _ _ h _ ih => rw [Nat.add_right_comm]; exact .step h (ih h')

theorem Zigzag.single (h : Cmp x y) : Zigzag 1 x y := .step h (.refl y)

theorem Zigzag.symm (h : Zigzag n x y) : Zigzag n y x := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact ih.trans (.single h.symm)

theorem Zigzag.exists_add (h : Zigzag (n + k) x z) : ∃ y, Zigzag n x y ∧ Zigzag k y z := by
  induction n generalizing x with
  | zero => exact ⟨x, .refl x, by rwa [Nat.zero_add] at h⟩
  | succ n ih =>
    rw [Nat.add_right_comm] at h
    obtain _ | ⟨h, h'⟩ := h
    obtain ⟨y, h₁, h₂⟩ := ih h'
    exact ⟨y, .step h h₁, h₂⟩

theorem Facing.symm (h : Facing p q) : Facing q p := by
  obtain ⟨h, t, ht, h'⟩ := h
  exact ⟨h.symm, t, (h' t le_rfl).1 ht, fun w hw => (h' w hw).symm⟩

variable [IsLeafOrder L]

theorem exists_zigzag (x y : L) : ∃ n, Zigzag n x y := by
  induction IsLeafOrder.joined x y with
  | refl => exact ⟨0, .refl x⟩
  | tail _ h ih => exact ⟨_, ih.choose_spec.trans (.single h)⟩

/-- A zigzag that changes the side of `l` has a corner beyond `l`. -/
theorem Zigzag.exists_gt (h : Zigzag n x m) (hl : ¬ (Above l x ↔ Above l m)) :
    ∃ k ≤ n, ∃ w, l < w ∧ Zigzag k w m := by
  induction h with
  | refl => exact absurd .rfl hl
  | @step n x y m h h' ih =>
    by_cases hy : Above l y ↔ Above l m
    · rw [← hy] at hl
      by_cases hx : Above l x
      · have hy' : ¬ Above l y := fun h => hl (iff_of_true hx h)
        exact ⟨n + 1, le_rfl, x, (le_and_lt_of_cmp h.symm hy' hx).2, .step h h'⟩
      · have hy' : Above l y := by_contra fun h => hl (iff_of_false hx h)
        exact ⟨n, n.le_succ, y, (le_and_lt_of_cmp h hx hy').2, h'⟩
    · obtain ⟨k, hk, h⟩ := ih hy
      exact ⟨k, hk.trans n.le_succ, h⟩

theorem Facing.exists_le (h : Facing p q) (ht : p < t) : ∃ w, p < w ∧ q < w ∧ w ≤ t := by
  obtain ⟨-, s, hs, h⟩ := h
  obtain ⟨w, hw, hws, hwt⟩ := IsLeafOrder.exists_le_le hs ht
  exact ⟨w, hw, (h w hws).1 hw, hwt⟩

theorem Facing.above (h : Facing p q) : Above p q := by
  obtain ⟨h, t, ht, h'⟩ := h
  have hq := (h' t le_rfl).1 ht
  by_contra h₀
  have h₁ := (le_and_lt_of_cmp (.inl hq.le) h₀ (above_of_lt ht)).1.lt_of_ne h.symm
  exact lt_irrefl p ((h' p ht.le).2 h₁)

/-- What does not lie above `q` lies above the points that `q` faces. -/
theorem Facing.above_of_not_above (h : Facing p q) (hm : ¬ Above q m) : Above p m := by
  rcases eq_or_above_or_below q m with rfl | hm' | hm'
  · exact h.above
  · exact absurd hm' hm
  · have h₁ := mt (below_iff_of_above h.symm.above hm').1 h.above.not_below
    refine ((eq_or_above_or_below p m).resolve_left ?_).resolve_right h₁
    rintro rfl
    exact hm h.symm.above

theorem Facing.trans (h : Facing q p) (h' : Facing p w) (hne : q ≠ w) : Facing q w := by
  obtain ⟨-, t, ht, h⟩ := h.symm
  obtain ⟨-, t', ht', h'⟩ := h'
  obtain ⟨v, hv, hvt, hvt'⟩ := IsLeafOrder.exists_le_le ht ht'
  exact ⟨hne, v, (h v hvt).1 hv, fun w hw =>
    (h w (hw.trans hvt)).symm.trans (h' w (hw.trans hvt'))⟩

/-- Before its first turn the path has only the points that separate its ends. -/
theorem Turn.le_of_above (h : Turn x m p q) (hy : x ≤ y) (hm : Above y m) : y ≤ p := by
  have hx : ¬ Above y x := not_above_of_le hy
  rcases eq_or_above_or_below y p with rfl | hp | hp
  · exact le_rfl
  · exact (le_and_lt_of_cmp (.inl h.le) hx hp).2.le
  have hp' : Above p y := (above_iff_of_below hp hm).1 h.above
  have hlt := (le_and_lt_of_cmp (.inl hy) (not_above_of_le h.le) hp').2
  obtain ⟨w, -, hw, hwy⟩ := h.facing.exists_le hlt
  exact absurd ((nested_of_lt (hw.trans_le hwy)).above hm) h.not_above

/-- There is only one first turn. -/
theorem Turn.unique {p' q' : L} (h : Turn x m p q) (h' : Turn x m p' q') : p = p' ∧ q = q' := by
  obtain rfl : p = p' := (h'.le_of_above h.le h.above).antisymm (h.le_of_above h'.le h'.above)
  refine ⟨rfl, by_contra fun hne => h.not_above ?_⟩
  exact (h.facing.symm.trans h'.facing hne).above_of_not_above h'.not_above

/-- A shortest path that begins upwards and does not reach its end that way has a first turn. -/
theorem exists_turn (h₁ : Cmp x a) (h₂ : Cmp a b) (h₃ : Zigzag n b m)
    (h : ∀ k < n + 2, ¬ Zigzag k x m) (hm : Above x m) :
    b < a ∧ ∃ p q, Turn x m p q ∧ b ≤ q := by
  -- no later corner is larger than `x`
  have hcut {w k} (hw : x ≤ w) (hk : k ≤ n) : ¬ Zigzag k w m := fun h' =>
    h (k + 1) (by omega) (.step (.inl hw) h')
  have hside {l} (hl : x ≤ l) : Above l b ↔ Above l m := by
    by_contra hne
    obtain ⟨k, hk, w, hw, h'⟩ := h₃.exists_gt hne
    exact hcut (hl.trans hw.le) hk h'
  have hb : Above x b := (hside le_rfl).2 hm
  have hxb : ¬ x ≤ b := fun h' => hcut h' le_rfl h₃
  have hxa : x ≤ a := by
    rcases h₁ with h₁ | h₁
    · exact h₁
    · exact absurd (le_and_lt_of_cmp h₂ (not_above_of_le h₁) hb).2.le hxb
  have hba : b < a := by
    rcases h₂ with h₂ | h₂
    · exact absurd (hxa.trans h₂) hxb
    · exact h₂.lt_of_ne fun e => hxb (hxa.trans e.ge)
  refine ⟨hba, ?_⟩
  -- the last point that separates `x` from `b`
  obtain ⟨p, hp, hsup⟩ := exists_sup (S := {y | y ∈ Set.Icc x a ∧ Above y b}) (x := x) (y := a)
    ⟨x, ⟨le_rfl, hxa⟩, hb⟩ fun y hy => hy.1
  have hle {y} (hy : y ∈ Set.Icc x a) (h : Above y b) : y ≤ p := (hsup p hp).1 le_rfl y ⟨hy, h⟩
  have hpb : Above p b := by
    by_contra hpb
    have hbp : b < p := by
      refine lt_of_le_of_ne ?_ fun e => hxb (hp.1.trans e.ge)
      rcases hp.2.eq_or_lt with rfl | hpa
      exacts [hba.le, (le_and_lt_of_cmp (.inl hba.le) hpb (above_of_lt hpa)).1]
    have hxp : x < p := hp.1.lt_of_ne fun e => hpb (e ▸ hb)
    obtain ⟨w, hwp, hxw, hbw⟩ := IsLeafOrder.exists_ge_ge hxp hbp
    have hw : w ∈ Set.Icc x a := ⟨hxw, hwp.le.trans hp.2⟩
    refine hwp.not_ge ((hsup w hw).2 fun y hy => ?_)
    refine (cmp_of_mem_Icc hy.1 hw).resolve_right fun hwy => ?_
    exact not_above_of_le (hbw.trans hwy) hy.2
  have hpa : p < a := hp.2.lt_of_ne fun e => not_above_of_le hba.le (e ▸ hpb)
  have hbt {t} (hpt : p < t) (hta : t ≤ a) : b < t := by
    have hxt := hp.1.trans hpt.le
    refine lt_of_le_of_ne ?_ fun e => hxb (hxt.trans e.ge)
    rcases hta.eq_or_lt with rfl | hta
    · exact hba.le
    · have ht : ¬ Above t b := fun h => hpt.not_ge (hle ⟨hxt, hta.le⟩ h)
      exact (le_and_lt_of_cmp (.inl hba.le) ht (above_of_lt hta)).1
  -- the first point after `p`
  obtain ⟨q, hq, hsup'⟩ := exists_sup (S := {y | y ∈ Set.Icc b a ∧ ¬ p < y}) (x := b) (y := a)
    ⟨b, ⟨le_rfl, hba.le⟩, fun h => hxb (hp.1.trans h.le)⟩ fun y hy => hy.1
  have hle' {y} (hy : y ∈ Set.Icc b a) (h : ¬ p < y) : y ≤ q := (hsup' q hq).1 le_rfl y ⟨hy, h⟩
  have hpq : ¬ p < q := by
    intro hpq
    have hbq : b < q := hbt hpq hq.2
    obtain ⟨w, hwq, hpw, hbw⟩ := IsLeafOrder.exists_ge_ge hpq hbq
    obtain ⟨v, hwv, hvq⟩ := exists_between hwq
    have hv : v ∈ Set.Icc b a := ⟨hbw.trans hwv.le, hvq.le.trans hq.2⟩
    refine hvq.not_ge ((hsup' v hv).2 fun y hy => ?_)
    refine (cmp_of_mem_Icc hy.1 hv).resolve_right fun hvy => ?_
    exact hy.2 ((hpw.trans_lt hwv).trans_le hvy)
  have hfac : Facing p q := by
    refine ⟨fun e => not_above_of_le (hq.1.trans e.ge) hpb, a, hpa, fun w hwa =>
      ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hw : w ∈ Set.Icc b a := ⟨(hbt h hwa).le, hwa⟩
      refine lt_of_le_of_ne ((cmp_of_mem_Icc hw hq).resolve_left fun h' => hpq (h.trans_le h')) ?_
      rintro rfl
      exact hpq h
    · by_contra hw
      exact h.not_ge (hle' ⟨hq.1.trans h.le, hwa⟩ hw)
  refine ⟨p, q, ⟨hp.1, (hside hp.1).1 hpb, hfac, fun hqm => ?_⟩, hq.1⟩
  obtain ⟨k, hk, w, hw, h'⟩ := h₃.exists_gt fun h => not_above_of_le hq.1 (h.2 hqm)
  obtain ⟨v, -, hv, hvw⟩ := hfac.symm.exists_le hw
  exact hcut (hp.1.trans (hv.le.trans hvw)) hk h'

theorem exists_turn_of_above (hm : Above x m) (h : ¬ x ≤ m) : ∃ p q, Turn x m p q := by
  classical
  have hex := exists_zigzag x m
  have hmin : ∀ k < Nat.find hex, ¬ Zigzag k x m := fun k hk => Nat.find_min hex hk
  have hn := Nat.find_spec hex
  generalize Nat.find hex = n at hn hmin
  match n, hn with
  | 0, .refl _ => exact absurd le_rfl h
  | 1, .step h₁ (.refl _) => exact absurd hm (not_above_of_le (h₁.resolve_left h))
  | n + 2, .step h₁ (.step h₂ h₃) =>
    obtain ⟨-, p, q, hpq, -⟩ := exists_turn h₁ h₂ h₃ hmin hm
    exact ⟨p, q, hpq⟩

theorem Above.of_le (h : Above y z) (hx : x ≤ y) : Above x z := by
  rcases hx.eq_or_lt with rfl | hx
  exacts [h, (nested_of_lt hx).above h]

/-- The first and the last turn of a shortest path are the same, or the path between them is
shorter. -/
theorem Turn.eq_or_zigzag {p' q' : L} (h : Turn x m p p') (h' : Turn m x q q') (hn : Zigzag n x m)
    (hmin : ∀ k < n, ¬ Zigzag k x m) : q = p' ∨ ∃ k, k + 2 ≤ n ∧ Zigzag k p' q' := by
  have hx : Above x m := h.above.of_le h.le
  have hm : Above m x := h'.above.of_le h'.le
  have hmin' : ∀ k < n, ¬ Zigzag k m x := fun k hk h => hmin k hk h.symm
  match n, hn with
  | 0, .refl _ => exact absurd hx not_above_self
  | 1, .step h (.refl _) =>
    rcases h with h | h
    exacts [absurd hm (not_above_of_le h), absurd hx (not_above_of_le h)]
  | 2, .step h₁ (.step h₂ (.refl _)) =>
    obtain ⟨-, r, r', hr, hle⟩ := exists_turn h₁ h₂ (.refl m) hmin hx
    obtain ⟨rfl, rfl⟩ := h.unique hr
    refine .inl (by_contra fun hne => ?_)
    have hp' : Above p' x := h.facing.symm.above_of_not_above (not_above_of_le h.le)
    obtain ⟨w, -, hw, hwq⟩ := h.facing.symm.exists_le ((h'.le_of_above hle hp').lt_of_ne' hne)
    exact not_above_of_le (h.le.trans (hw.le.trans hwq)) h'.above
  | 3, .step h₁ (.step h₂ (.step h₃ (.refl _))) =>
    have h₄ := (exists_turn h₁ h₂ (.single h₃) hmin hx).1
    exact absurd (exists_turn h₃.symm h₂.symm (.single h₁.symm) hmin' hm).1 h₄.asymm
  | n + 4, .step h₁ (.step h₂ h₃) =>
    obtain ⟨w, h₄, h₅⟩ := h₃.exists_add
    obtain _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩ := h₅
    obtain ⟨-, r, r', hr, hle⟩ := exists_turn h₁ h₂ h₃ hmin hx
    obtain ⟨rfl, rfl⟩ := h.unique hr
    obtain ⟨-, r, r', hr, hle'⟩ := exists_turn h₆.symm h₅.symm
      (h₄.symm.trans (.step h₂.symm (.single h₁.symm))) hmin' hm
    obtain ⟨rfl, rfl⟩ := h'.unique hr
    exact .inr ⟨n + 2, by omega, .step (.inr hle) (h₄.trans (.single (.inl hle')))⟩

end FurtherProofs.GraphManifold.LeafOrder
