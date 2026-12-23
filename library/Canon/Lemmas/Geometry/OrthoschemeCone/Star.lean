/-
The coordinates near a point with weight at an interior element of the interval.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.Proper

/-!
# Stars in orthoscheme cones

Let `a < v < b`. Where the weight at `v` is positive every element with weight is comparable to
`v`, so a point splits into a point of the cone from `a` to `v` and one of the cone from `v` to
`b`, the coordinates being concatenated, and conversely.

## Main results

* `Geometry.OrthoschemeCone.vec_eq_down_add_up`: the coordinates are concatenated.
* `Geometry.OrthoschemeCone.down_glue`, `Geometry.OrthoschemeCone.up_glue`: gluing inverts
  splitting.
* `Geometry.OrthoschemeCone.joined_iff`: chambers split into chambers.
-/

open Set Function

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b v : P}

open Classical in
/-- The weight from `v` on. -/
noncomputable def upSum (v : P) (w : P → ℝ) : ℝ := ∑ z, if v ≤ z then w z else 0

open Classical in
/-- The part below `v`, with the weight from `v` on put at `v`. -/
noncomputable def down (hav : a < v) (p : OrthoschemeCone N r a b) (hvb : v ≤ b) :
    OrthoschemeCone N r a v where
  weight z := if z = v then upSum v p.weight else if z < v then p.weight z else 0
  mem z hz := by
    split_ifs at hz with h h'
    · subst h
      exact ⟨hav, le_rfl⟩
    · exact ⟨(p.mem z hz).1, h'.le⟩
    · exact absurd rfl hz
  chain := by
    have key : ∀ z, (if z = v then upSum v p.weight else if z < v then p.weight z else 0) ≠ 0 →
        z = v ∨ z < v ∧ p.weight z ≠ 0 := fun z hz => by
      split_ifs at hz with h h'
      · exact .inl h
      · exact .inr ⟨h', hz⟩
      · exact absurd rfl hz
    intro x hx y hy hne
    rcases key x hx with rfl | ⟨hxv, hxw⟩ <;> rcases key y hy with rfl | ⟨hyv, hyw⟩
    · exact absurd rfl hne
    · exact .inr hyv.le
    · exact .inl hxv.le
    · exact p.chain hxw hyw hne
  nonneg z hz := by
    simp only [hz, if_false]
    split_ifs with h
    · exact p.nonneg z (h.trans_le hvb).ne
    · exact le_rfl

open Classical in
/-- The part above `v`. -/
noncomputable def up (v : P) (p : OrthoschemeCone N r a b) : OrthoschemeCone N r v b where
  weight z := if v < z then p.weight z else 0
  mem z hz := by
    split_ifs at hz with h
    · exact ⟨h, (p.mem z hz).2⟩
    · exact absurd rfl hz
  chain := p.chain.mono fun z hz => by
    simp only [mem_support, ne_eq, ite_eq_right_iff, not_forall] at hz
    exact hz.2
  nonneg z hz := by
    split_ifs
    · exact p.nonneg z hz
    · exact le_rfl

open Classical in
/-- A point below `v` and one above with less weight in total glue to a point of the interval. -/
noncomputable def glue (hav : a < v) (hvb : v < b) (p : OrthoschemeCone N r a v)
    (q : OrthoschemeCone N r v b) (h : ∑ z, q.weight z ≤ p.weight v) :
    OrthoschemeCone N r a b where
  weight z := if z = v then p.weight v - ∑ y, q.weight y else p.weight z + q.weight z
  mem z hz := by
    split_ifs at hz with h'
    · exact h' ▸ ⟨hav, hvb.le⟩
    · by_cases hp : p.weight z = 0
      · rw [hp, zero_add] at hz
        exact ⟨hav.trans (q.mem z hz).1, (q.mem z hz).2⟩
      · exact ⟨(p.mem z hp).1, (p.mem z hp).2.trans hvb.le⟩
  chain := by
    have key : ∀ z, (if z = v then p.weight v - ∑ y, q.weight y
        else p.weight z + q.weight z) ≠ 0 →
        z = v ∨ p.weight z ≠ 0 ∨ q.weight z ≠ 0 := fun z hz => by
      by_cases h' : z = v
      · exact .inl h'
      · rw [if_neg h'] at hz
        refine .inr (not_and_or.1 fun hh => hz ?_)
        rw [hh.1, hh.2, add_zero]
    intro x hx y hy hne
    rcases key x hx with rfl | hxp | hxq <;> rcases key y hy with rfl | hyp | hyq
    · exact absurd rfl hne
    · exact .inr (p.mem y hyp).2
    · exact .inl (q.mem y hyq).1.le
    · exact .inl (p.mem x hxp).2
    · exact p.chain hxp hyp hne
    · exact .inl ((p.mem x hxp).2.trans (q.mem y hyq).1.le)
    · exact .inr (q.mem x hxq).1.le
    · exact .inr ((p.mem y hyp).2.trans (q.mem x hxq).1.le)
    · exact q.chain hxq hyq hne
  nonneg z hz := by
    split_ifs with h'
    · linarith
    · exact add_nonneg (p.nonneg z h') (q.nonneg z hz)

omit [Fintype P] in
/-- An element with weight below or at `v` has no weight above it. -/
theorem weight_eq_zero_of_le {q : OrthoschemeCone N r v b} {z : P} (h : z ≤ v) :
    q.weight z = 0 :=
  by_contra fun hz => (q.mem z hz).1.not_ge h

omit [Fintype P] in
/-- An element not below or at `v` has no weight in the lower cone. -/
theorem weight_eq_zero_of_not_le {p : OrthoschemeCone N r a v} {z : P} (h : ¬ z ≤ v) :
    p.weight z = 0 :=
  by_contra fun hz => h (p.mem z hz).2

/-- The weights from `v` on of a glued point add up to the weight at `v` below. -/
theorem upSum_glue (hav : a < v) (hvb : v < b) (p : OrthoschemeCone N r a v)
    (q : OrthoschemeCone N r v b) (h : ∑ z, q.weight z ≤ p.weight v) :
    upSum v (glue hav hvb p q h).weight = p.weight v := by
  classical
  have e : ∀ z, (if v ≤ z then (glue hav hvb p q h).weight z else 0) =
      (if z = v then p.weight v - ∑ y, q.weight y else 0) + q.weight z := fun z => by
    simp only [glue]
    rcases eq_or_ne z v with rfl | hz
    · simp [weight_eq_zero_of_le (q := q) (le_refl z)]
    by_cases hvz : v ≤ z
    · rw [if_pos hvz, if_neg hz, if_neg hz,
        weight_eq_zero_of_not_le (p := p) fun h' => hz (le_antisymm h' hvz)]
    · rw [if_neg hvz, if_neg hz, by_contra fun hq => hvz (q.mem z hq).1.le]
      simp
  simp only [upSum, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    sub_add_cancel]

open Classical in
theorem down_glue (hav : a < v) (hvb : v < b) (p : OrthoschemeCone N r a v)
    (q : OrthoschemeCone N r v b) (h : ∑ z, q.weight z ≤ p.weight v) :
    down hav (glue hav hvb p q h) hvb.le = p := by
  refine OrthoschemeCone.ext (funext fun z => ?_)
  show (if z = v then _ else _) = _
  split_ifs with h' h''
  · rw [upSum_glue, h']
  · simp [glue, h', weight_eq_zero_of_le (q := q) h''.le]
  · exact (weight_eq_zero_of_not_le fun hle => h'' (lt_of_le_of_ne hle h')).symm

open Classical in
theorem up_glue (hav : a < v) (hvb : v < b) (p : OrthoschemeCone N r a v)
    (q : OrthoschemeCone N r v b) (h : ∑ z, q.weight z ≤ p.weight v) :
    up v (glue hav hvb p q h) = q := by
  refine OrthoschemeCone.ext (funext fun z => ?_)
  show (if v < z then _ else _) = _
  split_ifs with h'
  · simp [glue, h'.ne', weight_eq_zero_of_not_le (p := p) h'.not_ge]
  · by_contra hc
    exact h' (q.mem z (Ne.symm hc)).1

omit [Fintype P] in
/-- An element with weight is comparable to an element with weight. -/
theorem le_or_lt_of_weight_ne_zero {p : OrthoschemeCone N r a b} (hv : p.weight v ≠ 0) {z : P}
    (hz : p.weight z ≠ 0) : z ≤ v ∨ v < z := by
  rcases eq_or_ne z v with e | hne
  · exact .inl e.le
  · exact (p.chain hz hv hne).imp_right fun h => lt_of_le_of_ne h hne.symm

/-- At a point with weight at `v` the coordinates are concatenated. -/
theorem vec_eq_down_add_up (hr : StrictMono r) (hav : a < v) (hvb : v ≤ b)
    {p : OrthoschemeCone N r a b} (hv : p.weight v ≠ 0) :
    vec p = vec (down hav p hvb) + vec (up v p) := by
  classical
  ext i
  simp only [vec, PiLp.add_apply]
  have hlt := hr hav
  by_cases hia : r a ≤ i
  swap
  · rw [if_neg hia, if_neg hia, if_neg (by omega), add_zero]
  rw [if_pos hia, if_pos hia]
  simp only [tail, down, up, upSum]
  by_cases hiv : r v ≤ i
  · rw [if_pos hiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : (i : ℕ) < r z
    · have hzv : ¬ z ≤ v := fun h => by have := hr.monotone h; omega
      simp only [if_pos hz, if_neg fun e : z = v => hzv e.le,
        if_neg fun h : z < v => hzv h.le, zero_add]
      split_ifs with hvz
      · rfl
      · exact by_contra fun hw => (le_or_lt_of_weight_ne_zero hv hw).elim hzv hvz
    · simp [hz]
  rw [if_neg hiv, add_zero]
  have e : ∀ z, (if (i : ℕ) < r z then
      (if z = v then ∑ y, (if v ≤ y then p.weight y else 0)
        else if z < v then p.weight z else 0) else 0) =
      (if z = v then ∑ y, (if v ≤ y then p.weight y else 0) else 0) +
        (if (i : ℕ) < r z ∧ z < v then p.weight z else 0) := fun z => by
    rcases eq_or_ne z v with rfl | hz
    · simp [show (i : ℕ) < r z by omega]
    · simp only [if_neg hz, zero_add, ite_and]
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ v), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hw : p.weight z = 0
  · simp [hw]
  rcases le_or_lt_of_weight_ne_zero hv hw with h | h
  · rcases h.eq_or_lt with rfl | h'
    · simp [show (i : ℕ) < r z by omega]
    · simp [h'.not_ge, h']
  · have := hr h
    simp [h.le, h.not_gt, show (i : ℕ) < r z by omega]

/-- The coordinates of the lower and of the upper cone are orthogonal. -/
theorem inner_vec_sub_eq_zero (hr : StrictMono r) (p p' : OrthoschemeCone N r a v)
    (q q' : OrthoschemeCone N r v b) :
    inner ℝ (vec p - vec p') (vec q - vec q') = 0 := by
  have hzero : ∀ (o : OrthoschemeCone N r a v) (i : ℕ), r v ≤ i → tail r i o.weight = 0 :=
    fun o i hi => Finset.sum_eq_zero fun z _ => by
      by_cases hz : o.weight z = 0
      · simp [hz]
      · have := hr.monotone (o.mem z hz).2
        rw [if_neg (by omega)]
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : r v ≤ (i : ℕ)
  · simp [vec, hzero _ _ hi]
  · simp [vec, hi]

/-- Two points with weight at `v` share a chamber when their parts do. -/
theorem joined_iff (hav : a < v) (hvb : v ≤ b) {p q : OrthoschemeCone N r a b}
    (hp : p.weight v ≠ 0) (hq : q.weight v ≠ 0) :
    Joined p q ↔ Joined (down hav p hvb) (down hav q hvb) ∧ Joined (up v p) (up v q) := by
  classical
  have hdown : ∀ (o : OrthoschemeCone N r a b) z,
      (down hav o hvb).weight z ≠ 0 → z = v ∨ z < v ∧ o.weight z ≠ 0 := fun o z hz => by
    simp only [down] at hz
    split_ifs at hz with h h'
    · exact .inl h
    · exact .inr ⟨h', hz⟩
    · exact absurd rfl hz
  have hup : ∀ (o : OrthoschemeCone N r a b) z,
      (up v o).weight z ≠ 0 → v < z ∧ o.weight z ≠ 0 := fun o z hz => by
    simp only [up] at hz
    split_ifs at hz with h
    · exact ⟨h, hz⟩
    · exact absurd rfl hz
  constructor
  · intro h
    refine ⟨fun x hx y hy hne => ?_, h.mono ?_⟩
    · rcases hx.imp (hdown p x) (hdown q x) with (rfl | ⟨hxv, hxw⟩) | (rfl | ⟨hxv, hxw⟩) <;>
        rcases hy.imp (hdown p y) (hdown q y) with (rfl | ⟨hyv, hyw⟩) | (rfl | ⟨hyv, hyw⟩) <;>
        first
        | exact absurd rfl hne
        | exact .inl hxv.le
        | exact .inr hyv.le
        | exact h (.inl hxw) (.inl hyw) hne
        | exact h (.inl hxw) (.inr hyw) hne
        | exact h (.inr hxw) (.inl hyw) hne
        | exact h (.inr hxw) (.inr hyw) hne
    · exact union_subset_union (fun z hz => (hup p z hz).2) fun z hz => (hup q z hz).2
  · rintro ⟨hd, hu⟩ x hx y hy hne
    have hd' : ∀ {o : OrthoschemeCone N r a b} {z}, o.weight z ≠ 0 → z < v →
        (down hav o hvb).weight z ≠ 0 := fun {o z} h hz => by
      simpa [down, hz.ne, hz] using h
    have hu' : ∀ {o : OrthoschemeCone N r a b} {z}, o.weight z ≠ 0 → v < z →
        (up v o).weight z ≠ 0 := fun {o z} h hz => by simpa [up, hz] using h
    rcases hx.elim (le_or_lt_of_weight_ne_zero hp) (le_or_lt_of_weight_ne_zero hq) with
        hx' | hx' <;>
      rcases hy.elim (le_or_lt_of_weight_ne_zero hp) (le_or_lt_of_weight_ne_zero hq) with
        hy' | hy'
    · rcases hx'.eq_or_lt with rfl | hxv
      · exact .inr hy'
      rcases hy'.eq_or_lt with rfl | hyv
      · exact .inl hx'
      exact hd (hx.imp (hd' · hxv) (hd' · hxv)) (hy.imp (hd' · hyv) (hd' · hyv)) hne
    · exact .inl (hx'.trans hy'.le)
    · exact .inr (hy'.trans hx'.le)
    · exact hu (hx.imp (hu' · hx') (hu' · hx')) (hy.imp (hu' · hy') (hu' · hy')) hne

end Geometry.OrthoschemeCone
