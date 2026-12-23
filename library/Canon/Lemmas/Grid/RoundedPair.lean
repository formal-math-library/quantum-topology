/-
The double points of a pair of rounded staircases.
-/
import Canon.Lemmas.Grid.RoundStair
import Mathlib.Topology.Order.IntermediateValue

/-!
# The double points of a pair of rounded staircases

Let `a` and `b` be periodic sequences whose terms of a period are at distance at least one.  The
pair `τ ↦ (stair a (shift c τ), stair b (shift c (τ + 1)))` runs, near the polygon with the corners
`(a q, b q)` and `(a q, b (q + 1))`, along vertical parts `[2q, 2q + 1]` and horizontal parts
`[2p + 1, 2p + 2]`.  It takes one value twice exactly where a vertical segment crosses a horizontal
one in the interiors of both.

## Main definitions and results

* `Grid.RoundStair.IsCorners`: the hypotheses on the two sequences.
* `Grid.RoundStair.Crosses`: the vertical segment `q` crosses the horizontal segment `p`.
* `Grid.RoundStair.same_or_crossing`: the double points.
* `Grid.RoundStair.exists_double_point`: every crossing of segments gives one.
* `Grid.RoundStair.lt_of_step`: the order of the points of one part.
-/

open Real Set

open scoped Real

namespace Grid.RoundStair

/-- Two sequences of period `n` that differ by at least one between different terms of a period,
and move by at most `K` in a step. -/
structure IsCorners (n : ℕ) (K : ℝ) (a b : ℤ → ℝ) : Prop where
  periodic_fst : ∀ q, a (q + n) = a q
  periodic_snd : ∀ q, b (q + n) = b q
  step_fst : ∀ q, 1 ≤ |a (q + 1) - a q| ∧ |a (q + 1) - a q| ≤ K
  step_snd : ∀ q, 1 ≤ |b (q + 1) - b q| ∧ |b (q + 1) - b q| ≤ K
  sep_fst : ∀ q q', |a q - a q'| < 1 → (n : ℤ) ∣ q - q'
  sep_snd : ∀ q q', |b q - b q'| < 1 → (n : ℤ) ∣ q - q'

/-- The value `x` lies strictly between `u` and `v`. -/
def Strictly (x u v : ℝ) : Prop := u < x ∧ x < v ∨ v < x ∧ x < u

/-- The vertical segment at `q` crosses the horizontal segment at `p`. -/
def Crosses (a b : ℤ → ℝ) (q p : ℤ) : Prop :=
  Strictly (a q) (a p) (a (p + 1)) ∧ Strictly (b (p + 1)) (b q) (b (q + 1))

variable {n : ℕ} {K c τ σ : ℝ} {a b : ℤ → ℝ} {q p : ℤ}

/-- A periodic sequence is periodic by the multiples of its period. -/
theorem add_mul_eq {f : ℤ → ℝ} (hf : ∀ q, f (q + n) = f q) (q j : ℤ) : f (q + n * j) = f q := by
  induction j using Int.induction_on generalizing q with
  | zero => simp
  | succ k ih => rw [← ih q, mul_add, mul_one, ← add_assoc, hf]
  | pred k ih =>
    rw [← ih q, ← hf (q + n * (-(k : ℤ) - 1))]
    congr 1
    ring

namespace IsCorners

/-- The staircases have period `2n`. -/
theorem stair_shift_eq (h : IsCorners n K a b) (c τ : ℝ) (j : ℤ) :
    stair a (shift c (τ + 2 * ((n * j : ℤ) : ℝ))) = stair a (shift c τ) ∧
      stair b (shift c (τ + 2 * ((n * j : ℤ) : ℝ) + 1)) = stair b (shift c (τ + 1)) := by
  constructor
  · rw [shift_add_two_mul, stair_add a fun q => add_mul_eq h.periodic_fst q j]
  · rw [add_right_comm, shift_add_two_mul, stair_add b fun q => add_mul_eq h.periodic_snd q j]

/-- The pair, the roles of the two coordinates exchanged. -/
theorem symm (h : IsCorners n K a b) : IsCorners n K b fun q => a (q - 1) where
  periodic_fst := h.periodic_snd
  periodic_snd q := by rw [← h.periodic_fst (q - 1)]; congr 1; ring
  step_fst := h.step_snd
  step_snd q := by simpa using h.step_fst (q - 1)
  sep_fst := h.sep_snd
  sep_snd q q' hq := by simpa using h.sep_fst _ _ hq

end IsCorners

/-- The staircase of the shifted sequence. -/
theorem stair_shift_pred (a : ℤ → ℝ) (c τ : ℝ) :
    stair (fun q => a (q - 1)) (shift c (τ + 2)) = stair a (shift c τ) := by
  have h := stair_shift a (-1) (shift c (τ + 2))
  have e := shift_add_two_mul c τ 1
  push_cast at h e
  rw [mul_one] at e
  rw [show (fun q => a (q - 1)) = fun q => a (q + -1) from rfl, h, e]
  congr 1
  ring

/-- A point near a value `A` on a segment whose ends are far from `A`: then `A` is inside. -/
theorem strictly_of_near {X A u v S : ℝ} (hX : X = u + (v - u) * S) (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (hA : |X - A| ≤ 1 / 4) (hu : 1 ≤ |A - u|) (hv : 1 ≤ |A - v|) :
    Strictly A u v ∧ 3 / 4 ≤ |X - u| ∧ 3 / 4 ≤ |X - v| := by
  have hA' := abs_le.1 hA
  refine ⟨?_, ?_, ?_⟩
  · rcases le_abs.1 hu with hu | hu <;> rcases le_abs.1 hv with hv | hv
    · exact absurd hX (by rcases le_total u v with h | h <;> nlinarith)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact absurd hX (by rcases le_total u v with h | h <;> nlinarith)
  · rcases le_abs.1 hu with hu | hu
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  · rcases le_abs.1 hv with hv | hv
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))

/-- A vertical part and a horizontal part: the same corner, or a crossing. -/
theorem same_or_crosses (h : IsCorners n K a b) (hc : IsSmall K c)
    (hz : 0 < c ∨ sin (π * τ) = sin (π * σ)) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (hσ : σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
    (hx : stair a (shift c τ) = stair a (shift c σ))
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) :
    (∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ)) ∨
      (Crosses a b q p ∧ τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧
        σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧ stair a (shift c σ) = a q ∧
        stair b (shift c (τ + 1)) = b (p + 1)) := by
  have ha := fun q => (h.step_fst q).2
  have hb := fun q => (h.step_snd q).2
  -- the two ways of meeting at a corner
  have corner1 : (n : ℤ) ∣ q - p → ∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ) := by
    rintro ⟨j, hj⟩
    obtain ⟨e1, e2⟩ := h.stair_shift_eq c σ j
    have hq : (q : ℝ) = p + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + n * j)
    refine ⟨j, ?_⟩
    have := eq_of_corner ha hb (h.step_fst q).1 (h.step_snd q).1 hc
      (σ := σ + 2 * ((n * j : ℤ) : ℝ)) ?_ hτ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      (e1.symm ▸ hx) (e2.symm ▸ hy)
    · linarith
    · refine hz.imp id fun e => ?_
      rw [e, mul_add, show π * (2 * ((n * j : ℤ) : ℝ)) = ((n * j : ℤ) : ℝ) * (2 * π) by ring,
        sin_add_int_mul_two_pi]
  have corner2 : (n : ℤ) ∣ q - (p + 1) → ∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ) := by
    rintro ⟨j, hj⟩
    obtain ⟨e1, e2⟩ := h.stair_shift_eq c σ j
    have hq : (q : ℝ) = p + 1 + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + 1 + n * j)
    refine ⟨j, ?_⟩
    have h' := h.symm
    have := eq_of_corner (a := b) (b := fun q => a (q - 1)) (fun q => (h'.step_fst q).2)
      (fun q => (h'.step_snd q).2)
      (h'.step_fst q).1 (h'.step_snd q).1 hc (τ := σ + 2 * ((n * j : ℤ) : ℝ) + 1) (σ := τ + 1) ?_
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (e2.trans hy.symm) ?_
    · linarith
    · refine hz.imp id fun e => ?_
      rw [mul_add π τ 1, mul_add π _ (1 : ℝ), mul_one, sin_add_pi, sin_add_pi, e, mul_add π σ,
        show π * (2 * ((n * j : ℤ) : ℝ)) = ((n * j : ℤ) : ℝ) * (2 * π) by ring,
        sin_add_int_mul_two_pi]
    · rw [add_assoc, add_assoc τ, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred,
        stair_shift_pred, e1, hx]
  obtain ⟨eσ, s1, s2⟩ := eq_moving (a := a) hc hσ
  obtain ⟨eτ, t1, t2⟩ := eq_moving (a := b) (q := q) hc
    (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  have hA : |stair a (shift c σ) - a q| ≤ 1 / 4 := hx ▸ abs_sub_le ha hc hτ
  have hσ' : σ + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ)) (2 * ((p + 1 : ℤ) : ℝ) + 1) :=
    ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
  have hB : |stair b (shift c (τ + 1)) - b (p + 1)| ≤ 1 / 4 := hy ▸ abs_sub_le hb hc hσ'
  by_cases d1 : |a q - a p| < 1
  · exact Or.inl (corner1 (h.sep_fst _ _ d1))
  by_cases d2 : |a q - a (p + 1)| < 1
  · exact Or.inl (corner2 (h.sep_fst _ _ d2))
  by_cases d3 : |b (p + 1) - b q| < 1
  · exact Or.inl (corner2 (dvd_sub_comm.1 (h.sep_snd _ _ d3)))
  by_cases d4 : |b (p + 1) - b (q + 1)| < 1
  · refine Or.inl (corner1 (dvd_sub_comm.1 ?_))
    simpa using h.sep_snd _ _ d4
  obtain ⟨cA, A1, A2⟩ := strictly_of_near eσ (smoothTransition.nonneg _)
    (smoothTransition.le_one _) hA (not_lt.1 d1) (not_lt.1 d2)
  obtain ⟨cB, B1, B2⟩ := strictly_of_near eτ (smoothTransition.nonneg _)
    (smoothTransition.le_one _) hB (not_lt.1 d3) (not_lt.1 d4)
  obtain ⟨rτ, -, iτ⟩ := eq_of_moving_near (a := a) hb hc hτ B1 B2
  obtain ⟨rσ, -, iσ⟩ := eq_of_moving_near (a := b) (b := fun q => a (q - 1)) (τ := σ + 1)
    (q := p + 1) (fun q => (h.symm.step_snd q).2) hc hσ'
    (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A1)
    (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A2)
  refine Or.inr ⟨⟨cA, cB⟩, iτ, ?_, hx.symm.trans rτ, hy.trans rσ⟩
  obtain ⟨i1, i2⟩ := iσ
  push_cast at i1 i2
  exact ⟨by linarith, by linarith⟩

/-- Every parameter lies on a vertical or on a horizontal part. -/
theorem exists_part (τ : ℝ) : ∃ q : ℤ, τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) ∨
    τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) := by
  refine ⟨⌊τ / 2⌋, ?_⟩
  have h1 := Int.floor_le (τ / 2)
  have h2 := Int.lt_floor_add_one (τ / 2)
  rcases le_total τ (2 * (⌊τ / 2⌋ : ℝ) + 1) with h | h
  · exact Or.inl ⟨by linarith, h⟩
  · exact Or.inr ⟨h, by linarith⟩

/-- **The double points.**  Two points with the same image are one point of the circle or the
two points over a crossing of a vertical and a horizontal segment. -/
theorem same_or_crossing (h : IsCorners n K a b) (hc : IsSmall K c) {s t : ℝ}
    (hz : 0 < c ∨ sin (π * s) = sin (π * t))
    (hx : stair a (shift c s) = stair a (shift c t))
    (hy : stair b (shift c (s + 1)) = stair b (shift c (t + 1))) :
    (∃ j : ℤ, s - t = 2 * ((n * j : ℤ) : ℝ)) ∨
      ∃ (q p : ℤ) (τ σ : ℝ), (s = τ ∧ t = σ ∨ t = τ ∧ s = σ) ∧ Crosses a b q p ∧
        τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧ σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧
        stair a (shift c σ) = a q ∧ stair b (shift c (τ + 1)) = b (p + 1) := by
  have ha := fun q => (h.step_fst q).2
  have hb := fun q => (h.step_snd q).2
  obtain ⟨q, hq | hq⟩ := exists_part s <;> obtain ⟨p, hp | hp⟩ := exists_part t
  · left
    have hd : |a q - a p| < 1 := by
      have e1 := abs_le.1 (abs_sub_le ha hc hq)
      have e2 := abs_le.1 (abs_sub_le ha hc hp)
      rw [hx] at e1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := h.sep_fst _ _ hd
    refine ⟨j, ?_⟩
    have hq' : (q : ℝ) = p + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + n * j)
    have := injOn_moving hc (q := q) (a := b)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1)))
      (x₁ := s + 1) ⟨by linarith [hq.1], by linarith [hq.2]⟩
      (x₂ := t + 2 * ((n * j : ℤ) : ℝ) + 1) ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (hy.trans (h.stair_shift_eq c t j).2.symm)
    linarith
  · exact (same_or_crosses h hc hz hq hp hx hy).imp_right fun hh =>
      ⟨q, p, s, t, Or.inl ⟨rfl, rfl⟩, hh⟩
  · refine (same_or_crosses h hc (hz.imp id Eq.symm) hp hq hx.symm hy.symm).imp ?_
      fun hh => ⟨p, q, t, s, Or.inr ⟨rfl, rfl⟩, hh⟩
    rintro ⟨j, hj⟩
    exact ⟨-j, by push_cast at hj ⊢; linarith⟩
  · left
    have hd : |b (q + 1) - b (p + 1)| < 1 := by
      have e1 := abs_le.1 (abs_sub_le hb hc (q := q + 1) (τ := s + 1)
        ⟨by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩)
      have e2 := abs_le.1 (abs_sub_le hb hc (q := p + 1) (τ := t + 1)
        ⟨by push_cast; linarith [hp.1], by push_cast; linarith [hp.2]⟩)
      rw [hy] at e1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := h.sep_snd _ _ hd
    refine ⟨j, ?_⟩
    have hq' : (q : ℝ) = p + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + n * j)
    have := injOn_moving hc (q := q) (a := a)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst q).1)))
      (x₁ := s) hq (x₂ := t + 2 * ((n * j : ℤ) : ℝ)) ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (hx.trans (h.stair_shift_eq c t j).1.symm)
    linarith

/-- A moving staircase runs over every value far from the ends of its step. -/
theorem exists_eq_moving (ha : ∀ q, |a (q + 1) - a q| ≤ K) (hc : IsSmall K c) {X : ℝ}
    (hX : Strictly X (a q) (a (q + 1))) (h1 : 1 ≤ |X - a q|) (h2 : 1 ≤ |X - a (q + 1)|) :
    ∃ τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2), stair a (shift c τ) = X := by
  have hcont : Continuous fun τ => stair a (shift c τ) :=
    (contDiff_stair a).continuous.comp
      (continuous_id.sub (continuous_const.mul (continuous_cos.comp (continuous_const.mul
        continuous_id))))
  have e1 := abs_le.1 (abs_sub_le ha hc (q := q) (τ := 2 * q + 1) ⟨by linarith, le_rfl⟩)
  have e2 := abs_le.1 (abs_sub_le ha hc (q := q + 1) (τ := 2 * q + 2)
    ⟨by push_cast; linarith, by push_cast; linarith⟩)
  have hle : 2 * (q : ℝ) + 1 ≤ 2 * q + 2 := by linarith
  rcases hX with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [abs_of_pos (by linarith)] at h1
    rw [abs_of_neg (by linarith)] at h2
    exact intermediate_value_Icc hle hcont.continuousOn ⟨by linarith, by linarith⟩
  · rw [abs_of_neg (by linarith)] at h1
    rw [abs_of_pos (by linarith)] at h2
    exact intermediate_value_Icc' hle hcont.continuousOn ⟨by linarith, by linarith⟩

/-- A vertical segment and a horizontal one that cross: the ends of either are a step away from
the other. -/
theorem IsCorners.one_le_abs (h : IsCorners n K a b) (hx : Crosses a b q p) :
    1 ≤ |a q - a p| ∧ 1 ≤ |a q - a (p + 1)| ∧ 1 ≤ |b (p + 1) - b q| ∧
      1 ≤ |b (p + 1) - b (q + 1)| := by
  have key : ∀ f : ℤ → ℝ, (∀ q, f (q + n) = f q) → (∀ q q', |f q - f q'| < 1 → (n : ℤ) ∣ q - q') →
      ∀ u v, f u ≠ f v → 1 ≤ |f u - f v| := by
    intro f hf hs u v huv
    by_contra hlt
    obtain ⟨j, hj⟩ := hs u v (not_le.1 hlt)
    exact huv (by rw [show u = v + n * j by omega, add_mul_eq hf])
  obtain ⟨hA, hB⟩ := hx
  have ne1 : a q ≠ a p ∧ a q ≠ a (p + 1) := by
    rcases hA with ⟨l, r⟩ | ⟨l, r⟩ <;> constructor <;> intro e <;> linarith
  have ne2 : b (p + 1) ≠ b q ∧ b (p + 1) ≠ b (q + 1) := by
    rcases hB with ⟨l, r⟩ | ⟨l, r⟩ <;> constructor <;> intro e <;> linarith
  exact ⟨key a h.periodic_fst h.sep_fst _ _ ne1.1, key a h.periodic_fst h.sep_fst _ _ ne1.2,
    key b h.periodic_snd h.sep_snd _ _ ne2.1, key b h.periodic_snd h.sep_snd _ _ ne2.2⟩

/-- **A crossing of segments gives a double point**, at which both velocities are along the
segments. -/
theorem exists_double_point (h : IsCorners n K a b) (hc : IsSmall K c) (hc' : 0 < c)
    (hx : Crosses a b q p) : ∃ τ σ, τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧
      σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧
      stair a (shift c τ) = a q ∧ stair a (shift c σ) = a q ∧
      stair b (shift c (τ + 1)) = b (p + 1) ∧ stair b (shift c (σ + 1)) = b (p + 1) ∧
      HasDerivAt (fun t => stair a (shift c t)) 0 τ ∧
      HasDerivAt (fun t => stair b (shift c (t + 1))) 0 σ ∧
      (∃ D, HasDerivAt (fun t => stair b (shift c (t + 1))) D τ ∧ 0 < (b (q + 1) - b q) * D) ∧
      ∃ D, HasDerivAt (fun t => stair a (shift c t)) D σ ∧ 0 < (a (p + 1) - a p) * D := by
  obtain ⟨h1, h2, h3, h4⟩ := h.one_le_abs hx
  obtain ⟨τ', hτ', eτ⟩ := exists_eq_moving (fun q => (h.step_snd q).2) hc hx.2 h3 h4
  obtain ⟨σ, hσ, eσ⟩ := exists_eq_moving (fun q => (h.step_fst q).2) hc hx.1 h1 h2
  obtain ⟨τ, rfl⟩ : ∃ τ, τ' = τ + 1 := ⟨τ' - 1, by ring⟩
  have hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) := ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  have hσ' : σ + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ)) (2 * ((p + 1 : ℤ) : ℝ) + 1) :=
    ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
  obtain ⟨rτ, dτ, iτ⟩ := eq_of_moving_near (a := a) (fun q => (h.step_snd q).2) hc hτ
    (by rw [eτ]; linarith) (by rw [eτ]; linarith)
  obtain ⟨rσ, dσ, iσ⟩ := eq_of_moving_near (a := b) (b := fun q => a (q - 1)) (τ := σ + 1)
    (q := p + 1) (fun q => (h.symm.step_snd q).2) hc hσ'
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, eσ]
      simp only [add_sub_cancel_right]
      linarith)
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, eσ]
      simp only [add_sub_cancel_right]
      linarith)
  obtain ⟨D1, hD1, hD1'⟩ := exists_hasDerivAt_moving hc hc'
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1))) hτ'
  obtain ⟨D2, hD2, hD2'⟩ := exists_hasDerivAt_moving hc hc'
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst p).1))) hσ
  obtain ⟨i1, i2⟩ := iσ
  push_cast at i1 i2
  exact ⟨τ, σ, iτ, ⟨by linarith, by linarith⟩, rτ, eσ, eτ, rσ, dτ, dσ.comp_add_const σ 1,
    ⟨D1, hD1.comp_add_const τ 1, hD1'⟩, D2, hD2, hD2'⟩

/-- The order of two points of one step is that of their values in the direction of the step. -/
theorem lt_of_step (hc : IsSmall K c) {τ τ' : ℝ} (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
    (hτ' : τ' ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
    (h : 0 < (a (q + 1) - a q) * (stair a (shift c τ') - stair a (shift c τ))) : τ < τ' := by
  by_contra hle
  obtain ⟨e, -, e2⟩ := eq_moving (a := a) hc hτ
  obtain ⟨e', -, -⟩ := eq_moving (a := a) hc hτ'
  have hS := smoothTransition_mono (u := shift c τ' - 2 * q - 1) (v := shift c τ - 2 * q - 1)
    (by linarith [(strictMono_shift hc).monotone (not_lt.1 hle)]) (by linarith [hc.1])
  rw [e, e'] at h
  nlinarith [mul_self_nonneg (a (q + 1) - a q), mul_le_mul_of_nonneg_left hS
    (mul_self_nonneg (a (q + 1) - a q))]

end Grid.RoundStair
