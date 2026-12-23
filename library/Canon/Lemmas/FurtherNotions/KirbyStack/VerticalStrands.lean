/-
The framed tangles of vertical strands above the standard feet.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardCable
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Tangle.FramedElementary

/-!
# Vertical strands in standard form

The framed tangle of `2 s` vertical strands fits between `s` handles on the floor and `s` handles on
the ceiling.  Together with the legs its ribbon forms `2 s` vertical strips.

## Main definitions

* `FurtherNotions.RelativeHandlebody.verticalStrips n w`: vertical strips over the first `n` feet.

## Main results

* `FurtherNotions.RelativeHandlebody.isPlaced_strands`, `FurtherNotions.RelativeHandlebody.isThin_strands`:
  vertical strands are in the position required by the standard form.
* `FurtherNotions.RelativeHandlebody.mem_legs_union_ribbon_iff`: the legs and the ribbon form strips.
-/

open Set Function

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Vertical strips over the first `n` standard feet, perpendicular to the picture, with the half
width `w z` at the height `z`. -/
def verticalStrips (n : ℕ) (w : ℝ → ℝ) : Set Space :=
  {p | |p 1| ≤ w (p 2) ∧ ∃ k < n, p 0 = k + 1 / 2}

/-- The numbers less than `2 * s` are the numbers `2 * i` and `2 * i + 1` with `i < s`. -/
theorem exists_lt_two_mul_iff {s : ℕ} {P : ℕ → Prop} :
    (∃ k < 2 * s, P k) ↔ ∃ i < s, ∃ b : Bool, P (2 * i + b.toNat) := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨i, rfl | rfl⟩ := k.even_or_odd'
    · exact ⟨i, by lia, false, h⟩
    · exact ⟨i, by lia, true, h⟩
  · rintro ⟨i, hi, b, h⟩
    exact ⟨_, by cases b <;> simp <;> lia, h⟩

variable {s : ℕ} {p : Space} {w : List Bool} {ε : ℝ}

/-! ### The ribbon of vertical strands -/

/-- The framed points of the vertical strands. -/
theorem mem_framing_strands {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ (FramedTangleB.strands w).framing ↔
      ∃ k < w.length, ∃ z ∈ Icc (0 : ℝ) 1, q = (((k : ℝ) + 1 / 2, 0, z), (0, -1, 0)) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, -⟩)
    · refine ⟨i, i.2, if w.get i then 1 - t else t, ?_, ?_⟩
      · split_ifs
        exacts [⟨by linarith [ht.2], by linarith [ht.1]⟩, ht]
      · rw [add_comm]
        exact Prod.ext (TangleB.strands_arc w i t) rfl
    · exact j.elim0
  · rintro ⟨k, hk, z, hz, rfl⟩
    refine Or.inl ⟨⟨k, hk⟩, if w.get ⟨k, hk⟩ then 1 - z else z, ?_, ?_⟩
    · split_ifs
      exacts [⟨by linarith [hz.2], by linarith [hz.1]⟩, hz]
    · refine Prod.ext (((TangleB.strands_arc w _ _).trans ?_).symm) rfl
      split_ifs <;> simp [add_comm]

/-- Every point of the vertical strands has the framing vector `(0, -1, 0)`. -/
theorem mem_carrier_strands {q : ℝ × ℝ × ℝ} : q ∈ (FramedTangleB.strands w).carrier ↔
    (q, (0, -1, 0)) ∈ (FramedTangleB.strands w).framing := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      exact Or.inl ⟨i, t, ht, rfl⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 h
      exact j.elim0
  · rintro (⟨i, t, ht, e⟩ | ⟨j, -⟩)
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, (Prod.ext_iff.1 e).1.symm⟩)
    · exact j.elim0

/-- The ribbon of the vertical strands. -/
theorem mem_ribbon_strands : p ∈ ribbon ε (FramedTangleB.strands w) ↔
    p 2 ∈ Icc (0 : ℝ) 1 ∧ p ∈ verticalStrips w.length fun _ => ε := by
  constructor
  · rintro ⟨q, hq, r, hr, e⟩
    obtain ⟨k, hk, z, hz, rfl⟩ := mem_framing_strands.1 hq
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq] at e
    obtain ⟨e0, e1, e2⟩ := e
    exact ⟨by simpa [e2] using hz, by simpa [e1] using hr, k, hk, by simpa using e0⟩
  · rintro ⟨h2, h1, k, hk, h0⟩
    refine ⟨_, mem_framing_strands.2 ⟨k, hk, p 2, h2, rfl⟩, -p 1, by simpa using h1, ?_⟩
    simp [h0]

/-- The strands run vertically, downwards where `w` is true and upwards elsewhere. -/
theorem deriv_arc_strands (i : Fin w.length) (t : ℝ) :
    deriv ((FramedTangleB.strands w).arc i) t = (0, 0, if w.get i then -1 else 1) :=
  TangleB.Curve.deriv_strand _ 1 _ t

/-- The ribbon of the vertical strands is embedded. -/
theorem isThin_strands (hε : 0 < ε) (hε1 : ε < 1) : IsThin ε (FramedTangleB.strands w) where
  pos := hε
  mem_box p hp := by
    obtain ⟨h2, h1, k, hk, h0⟩ := mem_ribbon_strands.1 hp
    have hk' : (k : ℝ) + 1 ≤ w.length := by exact_mod_cast hk
    refine ⟨by rw [h0]; positivity, ?_, h1.trans_lt hε1, h2⟩
    exact (show p 0 < w.length by linarith).trans_le (le_max_right _ _)
  injective q hq q' hq' r r' _ _ e := by
    obtain ⟨k, -, z, -, rfl⟩ := mem_framing_strands.1 hq
    obtain ⟨k', -, z', -, rfl⟩ := mem_framing_strands.1 hq'
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq] at e ⊢
    simp_all
  arc_immersed i t _ r _ x h := by
    have e := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    have e2 : deriv ((FramedTangleB.strands w).arcFrame i) t = 0 :=
      deriv_const t ((0, -1, 0) : ℝ × ℝ × ℝ)
    have e3 : (FramedTangleB.strands w).arcFrame i t = (0, -1, 0) := rfl
    rw [deriv_arc_strands, e2, e3] at e
    split_ifs at e <;> simp at e
  circle_immersed j := j.elim0

/-! ### Legs -/

/-- Without standing handles the lower legs are vertical strips. -/
theorem mem_lowerLegs {k : ℕ → ℕ} : p ∈ lowerLegs s 0 k ε ↔
    p 2 ∈ Ioc (0 : ℝ) 1 ∧ p ∈ verticalStrips (2 * s) fun z => ε * spread z := by
  have h0 : offset 1 0 = 0 := by norm_num [offset]
  rw [verticalStrips, mem_ofPred_eq, exists_lt_two_mul_iff]
  constructor
  · rintro ⟨h1, ⟨i, hi, h2, h3, j, hj, h⟩ | ⟨i, hi, -⟩⟩
    · obtain rfl : j = 0 := by lia
      rw [h0, zero_mul, add_zero, add_zero] at h
      refine ⟨⟨h2, h1⟩, h3, i, hi, ?_⟩
      obtain h | h := h
      · exact ⟨false, by simp [h]⟩
      · exact ⟨true, by simp [h]; ring⟩
    · exact absurd hi (Nat.not_lt_zero i)
  · rintro ⟨⟨h2, h1⟩, h3, i, hi, b, h⟩
    refine ⟨h1, Or.inl ⟨i, hi, h2, h3, 0, one_pos, ?_⟩⟩
    rw [h0, zero_mul, add_zero, add_zero, h]
    cases b
    · simp
    · right
      simp
      ring

/-- The upper legs are vertical strips. -/
theorem mem_upperLegs {h : ℝ} : p ∈ upperLegs s h ε ↔
    p 2 ∈ Ico (h - 1) h ∧ p ∈ verticalStrips (2 * s) fun z => ε * spread (h - z) := by
  have e : p ∈ upperLegs s h ε ↔ !₂[p 0, p 1, h - p 2] ∈ lowerLegs s 0 (fun _ => 0) ε := by
    refine and_congr ?_ (by simp)
    exact (sub_le_comm (a := h) (b := p 2) (c := 1)).symm
  rw [e, mem_lowerLegs]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun ⟨h1, h2⟩ => ⟨sub_le_comm.1 h2, sub_pos.1 h1⟩, fun ⟨h1, h2⟩ =>
    ⟨sub_pos.2 h2, sub_le_comm.1 h1⟩⟩

/-- The ends of `2 s` vertical strands are the ends of the legs on `s` standard handles. -/
theorem isPlaced_strands (hw : w.length = 2 * s) (k : ℕ → ℕ) :
    IsPlaced s s 0 k (FramedTangleB.strands w) where
  hasVerticalEnds i := ⟨1, one_pos, fun t _ => by
    rw [deriv_arc_strands]
    exact ⟨rfl, rfl⟩⟩
  hasBlackboardEnds i := ⟨1, one_pos, fun _ _ => rfl⟩
  bottom x := by
    have h1 : spread 1 = 1 := spread_of_ge (by norm_num)
    rw [mem_carrier_strands, mem_framing_strands, mem_lowerLegs, hw]
    constructor
    · rintro ⟨j, hj, z, -, e⟩
      exact ⟨by simp, by simp [h1], j, hj, congrArg (fun q => q.1.1) e⟩
    · rintro ⟨-, -, j, hj, e⟩
      exact ⟨j, hj, 0, by simp, by simpa using e⟩
  top x := by
    have h1 : spread 1 = 1 := spread_of_ge (by norm_num)
    have h2 : (FramedTangleB.strands w).height = 1 := rfl
    rw [mem_carrier_strands, mem_framing_strands, mem_upperLegs, h2, hw]
    constructor
    · rintro ⟨j, hj, z, -, e⟩
      refine ⟨?_, ?_, j, hj, congrArg (fun q => q.1.1) e⟩
      · show (1 + 1 : ℝ) ∈ Ico (1 + 2 - 1 : ℝ) (1 + 2)
        norm_num
      · show |(0 : ℝ)| ≤ 1 * spread (1 + 2 - (1 + 1))
        norm_num [h1]
    · rintro ⟨-, -, j, hj, e⟩
      exact ⟨j, hj, 1, by simp, by simpa using e⟩

/-- Whether a point lies in the strips depends only on the half width at its height. -/
theorem mem_verticalStrips_congr {n : ℕ} {a b : ℝ → ℝ} (h : a (p 2) = b (p 2)) :
    p ∈ verticalStrips n a ↔ p ∈ verticalStrips n b := by
  rw [verticalStrips, verticalStrips, mem_ofPred_eq, mem_ofPred_eq, h]

/-- The legs and the ribbon of vertical strands form vertical strips. -/
theorem mem_legs_union_ribbon_iff (hw : w.length = 2 * s) {k : ℕ → ℕ} (h0 : 0 < p 2)
    (h3 : p 2 < 3) :
    p ∈ lowerLegs s 0 k ε ∪ raise 1 '' ribbon ε (FramedTangleB.strands w) ∪ upperLegs s 3 ε ↔
      p ∈ verticalStrips (2 * s) fun z => ε * (spread z * spread (3 - z)) := by
  have h1 : p 2 ≤ 1 → spread (3 - p 2) = 1 := fun h => spread_of_ge (by linarith)
  have h2 : 1 ≤ p 2 → spread (p 2) = 1 := fun h => spread_of_ge (by linarith)
  have hr : p ∈ raise 1 '' ribbon ε (FramedTangleB.strands w) ↔ p 2 ∈ Icc (1 : ℝ) 2 ∧
      p ∈ verticalStrips (2 * s) fun _ => ε := by
    have e : p ∈ raise 1 '' ribbon ε (FramedTangleB.strands w) ↔
        raise (-1) p ∈ ribbon ε (FramedTangleB.strands w) := by
      refine ⟨?_, fun h => ⟨_, h, by rw [raise_raise, neg_add_cancel, raise_zero, id]⟩⟩
      rintro ⟨q, hq, rfl⟩
      rwa [raise_raise, add_neg_cancel, raise_zero, id]
    rw [e, mem_ribbon_strands, ← hw]
    refine and_congr ?_ (by simp [verticalStrips])
    rw [raise_apply_two, mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [mem_union, mem_union, mem_lowerLegs, hr, mem_upperLegs]
  constructor
  · rintro ((⟨h, hp⟩ | ⟨h, hp⟩) | ⟨h, hp⟩) <;> refine (mem_verticalStrips_congr ?_).1 hp
    · simp [h1 h.2]
    · simp [h2 h.1, spread_of_ge (show 3 / 8 ≤ 3 - p 2 by linarith [h.2])]
    · simp [h2 (show 1 ≤ p 2 by linarith [h.1])]
  · intro hp
    obtain h | h := le_total (p 2) 1
    · exact Or.inl (Or.inl ⟨⟨h0, h⟩, (mem_verticalStrips_congr (by simp [h1 h])).1 hp⟩)
    obtain h' | h' := le_total (p 2) 2
    · refine Or.inl (Or.inr ⟨⟨h, h'⟩, (mem_verticalStrips_congr ?_).1 hp⟩)
      simp [h2 h, spread_of_ge (show 3 / 8 ≤ 3 - p 2 by linarith)]
    · exact Or.inr ⟨⟨by linarith, h3⟩, (mem_verticalStrips_congr (by simp [h2 h])).1 hp⟩

end FurtherNotions.RelativeHandlebody

end
