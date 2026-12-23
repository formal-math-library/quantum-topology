/-
Slices of the round unknot.
-/
import Canon.Lemmas.Kontsevich.Slice.Sine
import Canon.Lemmas.Kontsevich.Slice.Next

/-!
# Slices of the round unknot

The round unknot is the unit circle of a vertical plane, run through once; its height at the
parameter `s` is `sin s`. Its slice between two heights `a < b` is made of the arc on which the
circle rises from the height `a`, if `-1 < a < 1`, and of the arc on which it falls from the height
`b`, if `-1 < b < 1`; when `b ≥ 1` the rising arc runs over the top of the circle.

* `Kontsevich.isStart_roundUnknot_iff`: an arc of a slice starts where the circle crosses
  the lower level upwards or the upper level downwards.
* `Kontsevich.roundUp`, `Kontsevich.roundDown`: the rising and the falling arc of a slice.
* `Kontsevich.mem_starts_roundUp_iff`, `Kontsevich.mem_starts_roundDown_iff`,
  `Kontsevich.mem_starts_roundUp_top_iff`: the parameters on an arc of a slice of the upper half
  of the circle at which the arcs of two smaller slices start.
-/

open scoped Manifold
open Set Filter Topology

noncomputable section

namespace Kontsevich

open SliceSpace (sliceSet IsStart Site kind)

/-! ### The arcs of a slice -/

/-- The slice of the round unknot between two heights, in terms of the sine. -/
theorem mem_sliceSet_roundUnknot {a b u : ℝ} :
    u ∈ sliceSet roundUnknot a b ↔ a ≤ Real.sin u ∧ Real.sin u ≤ b :=
  Iff.rfl

/-- An arc of the slice of the round unknot between the heights `a < b` starts where the circle
crosses the level `a` upwards or the level `b` downwards. -/
theorem isStart_roundUnknot_iff {a b s : ℝ} (hab : a < b) :
    IsStart roundUnknot a b s ↔
      (Real.sin s = a ∧ 0 < Real.cos s) ∨ (Real.sin s = b ∧ Real.cos s < 0) :=
  sin_start_iff hab

/-- The rising arc of the slice of the round unknot between the heights `a < b` starts at the
rising point of height `a`. -/
theorem isStart_upFoot {a b : ℝ} (h1 : -1 < a) (h2 : a < 1) (hab : a < b) :
    IsStart roundUnknot a b (upFoot a) :=
  (isStart_roundUnknot_iff hab).2
    (Or.inl ⟨sin_upFoot h1.le h2.le, by rw [cos_upFoot]; exact halfChord_pos h1 h2⟩)

/-- The falling arc of the slice of the round unknot between the heights `a < b` starts at the
falling point of height `b`. -/
theorem isStart_downFoot {a b : ℝ} (h1 : -1 < b) (h2 : b < 1) (hab : a < b) :
    IsStart roundUnknot a b (downFoot b) :=
  (isStart_roundUnknot_iff hab).2
    (Or.inr ⟨sin_downFoot h1.le h2.le, by
      rw [cos_downFoot]; exact neg_lt_zero.2 (halfChord_pos h1 h2)⟩)

/-- A slice of the round unknot between two heights `a < b` has no other arcs than the rising
arc from the height `a` and the falling arc from the height `b`. -/
theorem eq_upFoot_or_eq_downFoot_of_isStart {a b s : ℝ} (hab : a < b)
    (hs : s ∈ Ico 0 (2 * Real.pi)) (h : IsStart roundUnknot a b s) :
    (s = upFoot a ∧ -1 < a ∧ a < 1) ∨ (s = downFoot b ∧ -1 < b ∧ b < 1) := by
  have hsq := Real.sin_sq_add_cos_sq s
  rcases (isStart_roundUnknot_iff hab).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha1 : -1 < a := by rw [← h1]; nlinarith
    have ha2 : a < 1 := by rw [← h1]; nlinarith
    refine Or.inl ⟨?_, ha1, ha2⟩
    rcases eq_upFoot_or_eq_downFoot hs.1 hs.2 h1 with e | e
    · exact e
    · rw [e, cos_downFoot] at h2
      linarith [halfChord_pos ha1 ha2]
  · have hb1 : -1 < b := by rw [← h1]; nlinarith
    have hb2 : b < 1 := by rw [← h1]; nlinarith
    refine Or.inr ⟨?_, hb1, hb2⟩
    rcases eq_upFoot_or_eq_downFoot hs.1 hs.2 h1 with e | e
    · rw [e, cos_upFoot] at h2
      linarith [halfChord_pos hb1 hb2]
    · exact e

/-- The rising arc of the slice of the round unknot between the heights `a < b`, for
`-1 < a < 1`: the arc that starts at the rising point of height `a`. -/
def roundUp {a b : ℝ} (h1 : -1 < a) (h2 : a < 1) (hab : a < b) : Site roundUnknot a b :=
  ⟨upFoot a, Or.inl ⟨⟨upFoot_nonneg h1, upFoot_lt_two_pi h2⟩, isStart_upFoot h1 h2 hab⟩⟩

/-- The falling arc of the slice of the round unknot between the heights `a < b`, for
`-1 < b < 1`: the arc that starts at the falling point of height `b`. -/
def roundDown {a b : ℝ} (h1 : -1 < b) (h2 : b < 1) (hab : a < b) : Site roundUnknot a b :=
  ⟨downFoot b, Or.inl ⟨⟨(downFoot_pos h2).le, downFoot_lt_two_pi h1⟩,
    isStart_downFoot h1 h2 hab⟩⟩

/-! ### Intervals of parameters in a slice -/

/-- An interval of parameters of a slice below the height `c < 1` that starts on the rising half
of the circle, not after the point of height `c`, ends before this point. -/
theorem le_arcsin_of_Icc_subset {a c s u : ℝ} (h1 : -1 ≤ c) (h2 : c < 1)
    (hs : s ≤ Real.arcsin c) (hsub : Icc s u ⊆ sliceSet roundUnknot a c) :
    u ≤ Real.arcsin c := by
  by_contra hcon
  push Not at hcon
  have he := Real.arcsin_lt_pi_div_two.2 h2
  have hv : min u (Real.pi / 2) ∈ Icc s u :=
    ⟨le_min (hs.trans hcon.le) (hs.trans he.le), min_le_left _ _⟩
  have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin c)
    (min_le_right u (Real.pi / 2)) (lt_min hcon he)
  rw [Real.sin_arcsin h1 h2.le] at hlt
  exact absurd (mem_sliceSet_roundUnknot.1 (hsub hv)).2 (not_le.2 hlt)

/-- An interval of parameters of a slice above the height `a > -1` that starts before the
falling point of height `a`, ends before this point. -/
theorem le_pi_sub_arcsin_of_Icc_subset {a c s u : ℝ} (h1 : -1 < a) (h2 : a ≤ 1)
    (hs : s ≤ Real.pi - Real.arcsin a) (hsub : Icc s u ⊆ sliceSet roundUnknot a c) :
    u ≤ Real.pi - Real.arcsin a := by
  by_contra hcon
  push Not at hcon
  have he := Real.neg_pi_div_two_lt_arcsin.2 h1
  have hv : min u (3 * Real.pi / 2) ∈ Icc s u :=
    ⟨le_min (hs.trans hcon.le) (hs.trans (by linarith)), min_le_left _ _⟩
  have hm1 := min_le_right u (3 * Real.pi / 2)
  have hm2 : Real.pi - Real.arcsin a < min u (3 * Real.pi / 2) := lt_min hcon (by linarith)
  have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi - min u (3 * Real.pi / 2) by linarith)
    (Real.arcsin_le_pi_div_two a) (show Real.pi - min u (3 * Real.pi / 2) < Real.arcsin a by
      linarith)
  rw [Real.sin_arcsin h1.le h2, Real.sin_pi_sub] at hlt
  exact absurd (mem_sliceSet_roundUnknot.1 (hsub hv)).1 (not_le.2 hlt)

/-- The rising point of a height `t ≥ 0`. -/
theorem upFoot_of_nonneg {t : ℝ} (h : 0 ≤ t) : upFoot t = Real.arcsin t :=
  if_pos h

/-- A slice of the round unknot below a height `b < 1` is not the whole knot. -/
theorem sliceSet_roundUnknot_ne_univ_of_lt {a b : ℝ} (hb : b < 1) :
    sliceSet roundUnknot a b ≠ univ := fun h =>
  absurd (mem_sliceSet_roundUnknot.1 (h ▸ mem_univ (Real.pi / 2))).2
    (by rw [Real.sin_pi_div_two]; exact not_le.2 hb)

/-- A slice of the round unknot above a height `a > 0` is not the whole knot. -/
theorem sliceSet_roundUnknot_ne_univ_of_pos {a b : ℝ} (ha : 0 < a) :
    sliceSet roundUnknot a b ≠ univ := fun h =>
  absurd (mem_sliceSet_roundUnknot.1 (h ▸ mem_univ (0 : ℝ))).1
    (by rw [Real.sin_zero]; exact not_le.2 ha)

/-- The rising and the falling arc of a slice of the round unknot are different arcs. -/
theorem roundUp_ne_roundDown {a b : ℝ} (h1 : -1 < a) (hab : a < b) (h2 : b < 1) :
    roundUp h1 (hab.trans h2) hab ≠ roundDown (h1.trans hab) h2 hab := fun h => by
  have h' : upFoot a = downFoot b := congrArg Subtype.val h
  have h3 := cos_upFoot a
  rw [h', cos_downFoot] at h3
  linarith [halfChord_pos h1 (hab.trans h2), halfChord_pos (h1.trans hab) h2]

/-- The arcs of the slice of the round unknot between two heights `-1 < a < b < 1` are the rising
one and the falling one. -/
theorem eq_roundUp_or_eq_roundDown {a b : ℝ} (h1 : -1 < a) (hab : a < b) (h2 : b < 1)
    (s : Site roundUnknot a b) :
    s = roundUp h1 (hab.trans h2) hab ∨ s = roundDown (h1.trans hab) h2 hab := by
  rcases s.2 with ⟨hs, hstart⟩ | ⟨-, huniv⟩
  · rcases eq_upFoot_or_eq_downFoot_of_isStart hab hs hstart with ⟨e, -, -⟩ | ⟨e, -, -⟩
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
  · exact absurd huniv (sliceSet_roundUnknot_ne_univ_of_lt h2)

/-- The round unknot reaches every height `a ≥ 0` from below: its least height is at most
`a`. -/
theorem exists_height_roundUnknot_le {a : ℝ} (h0 : 0 ≤ a) :
    ∃ s, roundUnknot.height 0 s ≤ a :=
  ⟨0, by rw [height_roundUnknot, Real.sin_zero]; exact h0⟩

/-- The round unknot reaches every height `c ≤ 1` from above: its greatest height is at least
`c`. -/
theorem exists_le_height_roundUnknot {c : ℝ} (hc : c ≤ 1) :
    ∃ s, c ≤ roundUnknot.height 0 s :=
  ⟨Real.pi / 2, by rw [height_roundUnknot, Real.sin_pi_div_two]; exact hc⟩

/-! ### The starts of the smaller arcs on an arc -/

/-- On the rising arc of a slice of the upper half of the round unknot, below its top, the arcs
of the two smaller slices start at the rising points of the heights `a` and `b`. -/
theorem mem_starts_roundUp_iff {a b c : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < 1)
    (u : ℝ) :
    (u ∈ Ico (upFoot a) (upFoot a + 2 * Real.pi) ∧ Icc (upFoot a) u ⊆ sliceSet roundUnknot a c ∧
        (IsStart roundUnknot a b u ∨ IsStart roundUnknot b c u)) ↔
      u ∈ [upFoot a, upFoot b] := by
  have ha1 : a < 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hpi := Real.pi_pos
  have hAB : Real.arcsin a < Real.arcsin b :=
    Real.strictMonoOn_arcsin ⟨by linarith, ha1.le⟩ ⟨by linarith, hb1.le⟩ hab
  have hBC : Real.arcsin b < Real.arcsin c :=
    Real.strictMonoOn_arcsin ⟨by linarith, hb1.le⟩ ⟨by linarith, hc.le⟩ hbc
  have hA0 : 0 ≤ Real.arcsin a := Real.arcsin_nonneg.2 h0
  have hC : Real.arcsin c < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hc
  rw [upFoot_of_nonneg h0, upFoot_of_nonneg hb0.le]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨hu1, -⟩, hsub, hst⟩
    have hu2 := le_arcsin_of_Icc_subset (by linarith) hc (hAB.trans hBC).le hsub
    have hu : u ∈ Ico 0 (2 * Real.pi) := ⟨hA0.trans hu1, by linarith⟩
    rcases hst with hst | hst
    · rcases eq_upFoot_or_eq_downFoot_of_isStart hab hu hst with ⟨e, -, -⟩ | ⟨e, -, -⟩
      · exact Or.inl (e.trans (upFoot_of_nonneg h0))
      · unfold downFoot at e
        linarith [Real.arcsin_le_pi_div_two b]
    · rcases eq_upFoot_or_eq_downFoot_of_isStart hbc hu hst with ⟨e, -, -⟩ | ⟨e, -, -⟩
      · exact Or.inr (e.trans (upFoot_of_nonneg hb0.le))
      · unfold downFoot at e
        linarith [Real.arcsin_le_pi_div_two c]
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, by linarith⟩, fun v hv => ?_, Or.inl ?_⟩
      · rw [Icc_self] at hv
        rw [hv, mem_sliceSet_roundUnknot, Real.sin_arcsin (by linarith) ha1.le]
        exact ⟨le_rfl, (hab.trans hbc).le⟩
      · rw [← upFoot_of_nonneg h0]
        exact isStart_upFoot (by linarith) ha1 hab
    · refine ⟨⟨hAB.le, by linarith⟩, fun v hv => ?_, Or.inr ?_⟩
      · rw [mem_sliceSet_roundUnknot]
        exact ⟨le_sin_of_mem_Icc (by linarith) ha1.le hv.1 (by linarith [hv.2]),
          (sin_le_of_le_arcsin (by linarith) hb1.le (by linarith [hv.1]) hv.2).trans hbc.le⟩
      · rw [← upFoot_of_nonneg hb0.le]
        exact isStart_upFoot (by linarith) hb1 hbc

/-- On the falling arc of a slice of the upper half of the round unknot, below its top, the arcs
of the two smaller slices start at the falling points of the heights `c` and `b`. -/
theorem mem_starts_roundDown_iff {a b c : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < 1) (u : ℝ) :
    (u ∈ Ico (downFoot c) (downFoot c + 2 * Real.pi) ∧
        Icc (downFoot c) u ⊆ sliceSet roundUnknot a c ∧
        (IsStart roundUnknot a b u ∨ IsStart roundUnknot b c u)) ↔
      u ∈ [downFoot c, downFoot b] := by
  have ha1 : a < 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hpi := Real.pi_pos
  have hAB : Real.arcsin a < Real.arcsin b :=
    Real.strictMonoOn_arcsin ⟨by linarith, ha1.le⟩ ⟨by linarith, hb1.le⟩ hab
  have hBC : Real.arcsin b < Real.arcsin c :=
    Real.strictMonoOn_arcsin ⟨by linarith, hb1.le⟩ ⟨by linarith, hc.le⟩ hbc
  have hA0 : 0 ≤ Real.arcsin a := Real.arcsin_nonneg.2 h0
  have hC : Real.arcsin c < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hc
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  unfold downFoot
  constructor
  · rintro ⟨⟨hu1, -⟩, hsub, hst⟩
    have hu2 := le_pi_sub_arcsin_of_Icc_subset (by linarith) ha1.le (by linarith) hsub
    have hu : u ∈ Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    rcases hst with hst | hst
    · rcases eq_upFoot_or_eq_downFoot_of_isStart hab hu hst with ⟨e, -, -⟩ | ⟨e, -, -⟩
      · rw [upFoot_of_nonneg h0] at e
        linarith
      · exact Or.inr e
    · rcases eq_upFoot_or_eq_downFoot_of_isStart hbc hu hst with ⟨e, -, -⟩ | ⟨e, -, -⟩
      · rw [upFoot_of_nonneg hb0.le] at e
        linarith
      · exact Or.inl e
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, by linarith⟩, fun v hv => ?_, Or.inr ?_⟩
      · rw [Icc_self] at hv
        rw [hv, mem_sliceSet_roundUnknot, Real.sin_pi_sub,
          Real.sin_arcsin (by linarith) hc.le]
        exact ⟨(hab.trans hbc).le, le_rfl⟩
      · exact isStart_downFoot (by linarith) hc hbc
    · refine ⟨⟨by linarith, by linarith⟩, fun v hv => ?_, Or.inl ?_⟩
      · rw [mem_sliceSet_roundUnknot]
        exact ⟨le_sin_of_mem_Icc (by linarith) ha1.le (by linarith [hv.1]) (by linarith [hv.2]),
          sin_le_of_pi_sub_arcsin_le (by linarith) hc.le hv.1 (by linarith [hv.2])⟩
      · exact isStart_downFoot (by linarith) hb1 hab

/-- On the arc of a slice of the upper half of the round unknot that runs over the top of the
circle, the arcs of the two smaller slices start at the rising points of the heights `a` and `b`
and at the falling point of the height `b`. -/
theorem mem_starts_roundUp_top_iff {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b < 1) (u : ℝ) :
    (u ∈ Ico (upFoot a) (upFoot a + 2 * Real.pi) ∧ Icc (upFoot a) u ⊆ sliceSet roundUnknot a 1 ∧
        (IsStart roundUnknot a b u ∨ IsStart roundUnknot b 1 u)) ↔
      u ∈ [upFoot a, upFoot b, downFoot b] := by
  have ha1 : a < 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hpi := Real.pi_pos
  have hAB : Real.arcsin a < Real.arcsin b :=
    Real.strictMonoOn_arcsin ⟨by linarith, ha1.le⟩ ⟨by linarith, hb.le⟩ hab
  have hA0 : 0 ≤ Real.arcsin a := Real.arcsin_nonneg.2 h0
  have hB : Real.arcsin b < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hb
  rw [upFoot_of_nonneg h0, upFoot_of_nonneg hb0.le]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  unfold downFoot
  constructor
  · rintro ⟨⟨hu1, -⟩, hsub, hst⟩
    have hu2 := le_pi_sub_arcsin_of_Icc_subset (by linarith) ha1.le (by linarith) hsub
    have hu : u ∈ Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    rcases hst with hst | hst
    · rcases eq_upFoot_or_eq_downFoot_of_isStart hab hu hst with ⟨e, -, -⟩ | ⟨e, -, -⟩
      · exact Or.inl (e.trans (upFoot_of_nonneg h0))
      · exact Or.inr (Or.inr e)
    · rcases eq_upFoot_or_eq_downFoot_of_isStart hb hu hst with ⟨e, -, -⟩ | ⟨-, -, e⟩
      · exact Or.inr (Or.inl (e.trans (upFoot_of_nonneg hb0.le)))
      · exact absurd e (lt_irrefl 1)
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨le_rfl, by linarith⟩, fun v hv => ?_, Or.inl ?_⟩
      · rw [Icc_self] at hv
        rw [hv, mem_sliceSet_roundUnknot, Real.sin_arcsin (by linarith) ha1.le]
        exact ⟨le_rfl, ha1.le⟩
      · rw [← upFoot_of_nonneg h0]
        exact isStart_upFoot (by linarith) ha1 hab
    · refine ⟨⟨hAB.le, by linarith⟩, fun v hv => ?_, Or.inr ?_⟩
      · rw [mem_sliceSet_roundUnknot]
        exact ⟨le_sin_of_mem_Icc (by linarith) ha1.le hv.1 (by linarith [hv.2]),
          Real.sin_le_one v⟩
      · rw [← upFoot_of_nonneg hb0.le]
        exact isStart_upFoot (by linarith) hb hb
    · refine ⟨⟨by linarith, by linarith⟩, fun v hv => ?_, Or.inl ?_⟩
      · rw [mem_sliceSet_roundUnknot]
        exact ⟨le_sin_of_mem_Icc (by linarith) ha1.le hv.1 (by linarith [hv.2]),
          Real.sin_le_one v⟩
      · exact isStart_downFoot (by linarith) hb hab

end Kontsevich

end
