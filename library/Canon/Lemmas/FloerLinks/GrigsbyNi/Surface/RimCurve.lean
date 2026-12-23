/-
Lemmas only: the rounded rim is where height and level of a square complex vanish.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.RoundedLoop
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.SquareFrame

/-!
# The rounded rim

In the quarter of a corner of a square the level vanishes on the rim rounded at the inner point of
the corner, and near an inner side on the rim rounded at its point on the side, where the height
bends.  So the zero set of height and level is the rounded rim, and at the middle of every edge of
the rim both are coordinates normal to it.

## Main results

* `FloerLinks.GrigsbyNi.SquareComplex.mem_roundedCurve_iff`
* `FloerLinks.GrigsbyNi.SquareComplex.exists_normal_frame`
-/

noncomputable section

open Set Filter Grid.Cubical
open scoped RealInnerProductSpace Topology

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

variable {δ : ℝ}

/-- Up to one half the rounded absolute value is at most one half. -/
theorem roundAbs_le_half (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    roundAbs δ t ≤ 1 / 2 := by
  rcases le_or_gt δ |t| with h | h
  · rwa [roundAbs_of_abs hδ h]
  · linarith [roundAbs_le hδ t]

namespace SquareComplex

variable {κ : Type*} (C : SquareComplex κ)

/-- The drawing of the rim at the inner point of a corner. -/
theorem latticePoint_rimPoint_false (t : κ) (k : Fin 4) (h) :
    latticePoint (C.rimPoint ⟨(t, k, false), h⟩) =
      (3 : ℝ) • latticePoint (C.corner t k) + C.along t k + C.inward t k := by
  ext a
  fin_cases a <;> simp [rimPoint, along, inward, latticePoint] <;> ring

/-- The drawing of the rim across a side. -/
theorem latticePoint_rimPoint_true (t : κ) (k : Fin 4) (h) :
    latticePoint (C.rimPoint ⟨(t, k, true), h⟩) =
      (3 : ℝ) • latticePoint (C.corner t k) + C.along t k := by
  ext a
  fin_cases a <;> simp [rimPoint, along, latticePoint] <;> ring

/-- From an inner point towards an inner side the rim goes to the point on the side. -/
theorem rimStep_of_isInner {t : κ} {k : Fin 4} (hi : C.IsInner t k) (h) :
    C.rimStep ⟨(t, k, false), h⟩ = ⟨(t, k, true), fun _ => hi⟩ := by
  simp [rimStep, hi]
  rfl

/-- Along an outer side the rim goes to the next inner point. -/
theorem rimStep_of_not_isInner {t : κ} {k : Fin 4} (hi : ¬C.IsInner t k) (h) :
    C.rimStep ⟨(t, k, false), h⟩ = ⟨(t, k + 1, false), by simp⟩ := by
  simp [rimStep, hi]
  rfl

/-- Across a side the rim goes to the inner point of the square there. -/
theorem rimStep_of_side (t : κ) (k : Fin 4) (h) :
    C.rimStep ⟨(t, k, true), h⟩ =
      ⟨((C.partner t k).1, (C.partner t k).2 + 1, false), by simp⟩ := by
  simp [rimStep]
  rfl

/-- The edge of the rim that leaves the inner point of a corner. -/
theorem rimStep_false (t : κ) (k : Fin 4) (h) :
    latticePoint (C.rimPoint (C.rimStep ⟨(t, k, false), h⟩)) -
        latticePoint (C.rimPoint ⟨(t, k, false), h⟩) =
      if C.IsInner t k then -C.inward t k else C.along t k := by
  by_cases hi : C.IsInner t k
  · rw [C.rimStep_of_isInner hi, if_pos hi, latticePoint_rimPoint_true,
      latticePoint_rimPoint_false]
    abel
  · obtain ⟨e₁, -, -, e₄, -⟩ := C.frame_turn t k
    rw [C.rimStep_of_not_isInner hi, if_neg hi, latticePoint_rimPoint_false,
      latticePoint_rimPoint_false, e₁, e₄,
      show latticePoint (C.corner t (k + 1)) = latticePoint (C.corner t k) + C.along t k by
        simp [along]]
    module

/-- The edge of the rim that leaves a point across a side. -/
theorem rimStep_true {t : κ} {k : Fin 4} (hi : C.IsInner t k) (h) :
    latticePoint (C.rimPoint (C.rimStep ⟨(t, k, true), h⟩)) -
        latticePoint (C.rimPoint ⟨(t, k, true), h⟩) =
      C.inward (C.partner t k).1 (C.partner t k).2 := by
  obtain ⟨-, -, hc⟩ := C.partner_spec hi
  obtain ⟨e₁, -, -, e₄, -⟩ := C.frame_turn (C.partner t k).1 (C.partner t k).2
  rw [C.rimStep_of_side, latticePoint_rimPoint_false, latticePoint_rimPoint_true, e₁, e₄, hc,
    C.along_partner hi]
  abel

/-- The edge of the rim that ends at the inner point of a corner. -/
theorem exists_rimStep_eq (t : κ) (k : Fin 4) :
    ∃ q, C.rimStep q = ⟨(t, k, false), by simp⟩ ∧
      latticePoint (C.rimPoint ⟨(t, k, false), by simp⟩) - latticePoint (C.rimPoint q) =
        if C.IsInner t (k + 3) then C.along t k else -C.inward t k := by
  have hk := (fin_four_add k).2.2.2.1
  obtain ⟨-, -, e₃, -, -⟩ := C.frame_turn t k
  by_cases hi : C.IsInner t (k + 3)
  · refine ⟨⟨((C.partner t (k + 3)).1, (C.partner t (k + 3)).2, true),
      fun _ => C.isInner_partner hi⟩, ?_, ?_⟩
    · apply Subtype.ext
      simp [rimStep, C.partner_partner hi, hk]
    · obtain ⟨-, hc, -⟩ := C.partner_spec hi
      rw [hk] at hc
      rw [if_pos hi, latticePoint_rimPoint_false, latticePoint_rimPoint_true, hc,
        C.along_partner hi, show C.along t (k + 3) = -C.inward t k by simp [along, inward, hk]]
      abel
  · refine ⟨⟨(t, k + 3, false), by simp⟩, ?_, ?_⟩
    · rw [C.rimStep_of_not_isInner hi]
      exact Subtype.ext (by simp [hk])
    · rw [if_neg hi, latticePoint_rimPoint_false, latticePoint_rimPoint_false, e₃,
        show C.along t (k + 3) = -C.inward t k by simp [along, inward, hk],
        show latticePoint (C.corner t (k + 3)) = latticePoint (C.corner t k) + C.inward t k by
          simp [inward]]
      module

/-- The rim rounded at the inner point of a corner, in the coordinates there less one. -/
def cornerCoord (δ : ℝ) (A B : Bool) (t : ℝ) : ℝ × ℝ :=
  (bif A then (bif B then ((t - roundAbs δ t) / 2) else 0) else
      (bif B then t else (t + roundAbs δ t) / 2),
    bif A then (bif B then -((t + roundAbs δ t) / 2) else -t) else
      (bif B then 0 else (roundAbs δ t - t) / 2))

variable [Fintype κ]

/-- A point of the rounded rim is given by a state and a time. -/
theorem mem_roundedCurve_rim {x : PolyLink.R3} :
    x ∈ roundedCurve δ C.rim C.rimNext ↔ ∃ q : C.RimState, ∃ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      x = roundedCorner δ (latticePoint (C.rimPoint q)) (latticePoint (C.rimPoint (C.rimStep q)))
        (latticePoint (C.rimPoint (C.rimStep (C.rimStep q)))) s := by
  have hsymm : ∀ q, C.rimNext.symm (C.rimPoint (C.rimStep q)) = C.rimPoint q := fun q => by
    rw [Equiv.symm_apply_eq, C.rimNext_rimPoint]
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    obtain ⟨p, rfl⟩ := C.mem_rim.1 hv
    obtain ⟨q, rfl⟩ := (Finite.injective_iff_surjective.1 C.rimStep_injective) p
    exact ⟨q, s, hs, by rw [hsymm, C.rimNext_rimPoint]⟩
  · rintro ⟨q, s, hs, rfl⟩
    exact ⟨_, C.mem_rim.2 ⟨_, rfl⟩, s, hs, by rw [hsymm, C.rimNext_rimPoint]⟩

omit [Fintype κ] in
/-- The rim rounded at the inner point of a corner. -/
theorem exists_rounded_false (δ : ℝ) (t : κ) (k : Fin 4) :
    ∃ q, C.rimStep q = ⟨(t, k, false), by simp⟩ ∧
    ∀ s, roundedCorner δ (latticePoint (C.rimPoint q)) (latticePoint (C.rimPoint (C.rimStep q)))
      (latticePoint (C.rimPoint (C.rimStep (C.rimStep q)))) s =
        (3 : ℝ) • latticePoint (C.corner t k) +
          (1 + (cornerCoord δ (decide (C.IsInner t k)) (decide (C.IsInner t (k + 3))) s).1) •
            C.along t k +
          (1 + (cornerCoord δ (decide (C.IsInner t k)) (decide (C.IsInner t (k + 3))) s).2) •
            C.inward t k + (0 : ℝ) • C.normal t := by
  obtain ⟨q, hq, hin⟩ := C.exists_rimStep_eq t k
  refine ⟨q, hq, fun s => ?_⟩
  rw [roundedCorner, hq, hin, C.rimStep_false, latticePoint_rimPoint_false]
  by_cases hA : C.IsInner t k <;> by_cases hB : C.IsInner t (k + 3) <;>
    simp only [cornerCoord, hA, hB, decide_true, decide_false, cond_true, cond_false, if_true,
      if_false] <;> module

omit [Fintype κ] in
/-- The rim rounded at a point across an inner side. -/
theorem rounded_true {t : κ} {k : Fin 4} (hi : C.IsInner t k) (δ : ℝ) :
    ∃ q, C.rimStep q = ⟨(t, k, true), fun _ => hi⟩ ∧
    ∀ s, roundedCorner δ (latticePoint (C.rimPoint q)) (latticePoint (C.rimPoint (C.rimStep q)))
      (latticePoint (C.rimPoint (C.rimStep (C.rimStep q)))) (-s) =
        (3 : ℝ) • latticePoint (C.corner t k) + (1 : ℝ) • C.along t k +
          (s + C.bend t k ^ 2 * bendProfile δ s) • C.inward t k +
          (C.bend t k * bendProfile δ s) • C.normal t := by
  have ho := C.rimStep_of_isInner hi (by simp)
  refine ⟨⟨(t, k, false), by simp⟩, ho, fun s => ?_⟩
  rw [roundedCorner, C.rimStep_false, if_pos hi, ho, C.rimStep_true hi, (C.bend_spec hi).2.1,
    latticePoint_rimPoint_true, roundAbs_neg, bendProfile]
  module

variable {x : PolyLink.R3}

/-- The rounded corner is where the level of the corner vanishes. -/
theorem cornerCoord_spec (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (A B : Bool) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(cornerCoord δ A B s).1| ≤ 1 / 2 ∧ |(cornerCoord δ A B s).2| ≤ 1 / 2 ∧
      cornerValue δ A B (cornerCoord δ A B s).1 (cornerCoord δ A B s).2 = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  have h₃ := roundAbs_le_half hδ hδ' hs
  have h₄ := abs_le.1 (abs_le_roundAbs hδ s)
  cases A <;> cases B <;>
    simp only [cornerCoord, cornerValue, roundMax, roundMin, cond_true, cond_false, abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    first
      | trivial
      | linarith
      | (rw [show (s - roundAbs δ s) / 2 - -((s + roundAbs δ s) / 2) = s by ring]; ring)
      | (rw [show (s + roundAbs δ s) / 2 - (roundAbs δ s - s) / 2 = s by ring]; ring)

/-- A vanishing level of a corner is on the rounded corner. -/
theorem exists_cornerCoord (hδ : 0 < δ) {A B : Bool} {p q : ℝ} (hp : |p| ≤ 1 / 2) (hq : |q| ≤ 1 / 2)
    (h : cornerValue δ A B p q = 0) :
    ∃ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2), cornerCoord δ A B s = (p, q) := by
  obtain ⟨p₁, p₂⟩ := abs_le.1 hp
  obtain ⟨q₁, q₂⟩ := abs_le.1 hq
  cases A <;> cases B <;>
    simp only [cornerValue, roundMax, roundMin, cond_true, cond_false] at h
  · obtain ⟨r₁, r₂⟩ := abs_le.1 (abs_le_roundAbs hδ (p - q))
    refine ⟨p - q, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [cornerCoord, cond_false, Prod.mk.injEq]
    constructor <;> linarith
  · exact ⟨p, ⟨p₁, p₂⟩, by simp [cornerCoord, h]⟩
  · exact ⟨-q, ⟨by linarith, by linarith⟩, by simp [cornerCoord, h]⟩
  · obtain ⟨r₁, r₂⟩ := abs_le.1 (abs_le_roundAbs hδ (p - q))
    refine ⟨p - q, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [cornerCoord, cond_true, Prod.mk.injEq]
    constructor <;> linarith

omit [Fintype κ] in
/-- Bends are at most one in size. -/
theorem abs_mul_bend_le {t : κ} {k : Fin 4} (hi : C.IsInner t k) (z : ℝ) :
    |C.bend t k * z| ≤ |z| := by
  rcases (C.bend_spec hi).1 with e | e | e <;> simp [e]

omit [Fintype κ] in
/-- Away from the sides the height is the height over the square. -/
theorem height_eq_squareHeight (hδ : 0 < δ) {t : κ}
    (h : ∀ i, C.IsInner t i → δ + |C.squareHeight t x| ≤ C.sideDist t i x) :
    C.height δ t x = C.squareHeight t x := by
  refine sheetHeight_eq_self hδ fun i hi => ?_
  rw [decide_eq_true_iff] at hi
  have := h i hi
  linarith [(abs_le.1 (C.abs_mul_bend_le hi (C.squareHeight t x))).2]

/-- A point on an inner side one step from a corner, bent, is on the rounded rim. -/
theorem mem_of_bent {t : κ} {k : Fin 4} (hi : C.IsInner t k) (ha : C.sideDist t (k + 3) x = 1)
    (hs : |C.sideDist t k x - C.bend t k * C.squareHeight t x| ≤ 1 / 2)
    (hz : C.squareHeight t x =
      C.bend t k * bendProfile δ (C.sideDist t k x - C.bend t k * C.squareHeight t x)) :
    x ∈ roundedCurve δ C.rim C.rimNext := by
  set s := C.sideDist t k x - C.bend t k * C.squareHeight t x with hsd
  obtain ⟨q, -, hq⟩ := C.rounded_true hi δ
  refine C.mem_roundedCurve_rim.2 ⟨q, -s, ⟨by linarith [(abs_le.1 hs).2],
    by linarith [(abs_le.1 hs).1]⟩, ?_⟩
  rw [hq]
  conv_lhs => rw [C.eq_coordinates t k x, ha, hz]
  congr 3
  linear_combination -hsd + C.bend t k * hz

/-- **The rounded rim is where height and level vanish.** -/
theorem mem_roundedCurve_iff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) :
    x ∈ roundedCurve δ C.rim C.rimNext ↔
      ∃ t, x ∈ C.box t ∧ C.height δ t x = 0 ∧ C.level δ t x = 0 := by
  have hzero : ∀ t i, C.IsInner t i → C.sideDist t i x ≤ 1 / 2 → |C.squareHeight t x| ≤ 1 / 3 →
      C.level δ t x = 0 → C.height δ t x = C.squareHeight t x -
        C.bend t i * bendProfile δ (C.sideDist t i x - C.bend t i * C.squareHeight t x) := by
    intro t i hi hy hz hl
    have e : sheetHeight δ (fun k => decide (C.IsInner t k))
        (fun k => bif decide (C.IsInner t k) then C.bend t k else 0) (fun k => C.sideDist t k x)
          (C.squareHeight t x) = C.height δ t x := by
      refine congrArg (C.squareHeight t x - ·) (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hj : C.IsInner t j <;> simp [hj]
    have := sheetHeight_eq_side (A := fun k => decide (C.IsInner t k))
      (ε := fun k => bif decide (C.IsInner t k) then C.bend t k else 0) hδ hδ'
      (C.isSideDistances t x) (fun j => by
        by_cases hj : C.IsInner t j
        · simpa [hj] using C.abs_mul_bend_le hj 1
        · simp [hj]) hz (k := i) (decide_eq_true hi) hy (by
          show -(1 / 8) ≤ C.level δ t x
          rw [hl]
          norm_num)
    rw [e] at this
    simpa [hi] using this
  constructor
  · intro hx
    obtain ⟨q, s, hs, rfl⟩ := C.mem_roundedCurve_rim.1 hx
    rw [mem_Icc, ← abs_le] at hs
    set x := roundedCorner δ (latticePoint (C.rimPoint q))
      (latticePoint (C.rimPoint (C.rimStep q)))
      (latticePoint (C.rimPoint (C.rimStep (C.rimStep q)))) s with hx'
    rcases hr : C.rimStep q with ⟨⟨t, k, b⟩, hb⟩
    cases b
    · -- at the inner point of a corner
      obtain ⟨q', hq', hpt⟩ := C.exists_rounded_false δ t k
      obtain rfl := C.rimStep_injective (hq'.trans hr.symm)
      obtain ⟨ha, hb', hz⟩ := C.coordinates_eq t k (hx'.trans (hpt s))
      obtain ⟨c₁, c₂, c₀⟩ := cornerCoord_spec hδ hδ' (decide (C.IsInner t k))
        (decide (C.IsInner t (k + 3))) hs
      obtain ⟨p₁, p₂⟩ := abs_le.1 c₁
      obtain ⟨q₁, q₂⟩ := abs_le.1 c₂
      obtain ⟨h₁, h₂⟩ := (C.isSideDistances t x).around k
      have hfar : ∀ i, 1 / 2 ≤ C.sideDist t i x := fun i => by
        obtain rfl | rfl | rfl | rfl := fin_four_cases k i <;> linarith
      refine ⟨t, ⟨fun i => by linarith [hfar i], by rw [hz]; norm_num⟩, ?_, ?_⟩
      · rw [C.height_eq_squareHeight hδ fun i _ => by
          rw [hz, abs_zero]
          linarith [hfar i], hz]
      · rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances t x) (k := k) (by linarith)
            (by linarith),
          ha, hb', add_sub_cancel_left, add_sub_cancel_left, c₀, levelCap_of_le (by norm_num)]
    · -- across an inner side
      have hi : C.IsInner t k := hb rfl
      obtain ⟨q', hq', hpt⟩ := C.rounded_true hi δ
      obtain rfl := C.rimStep_injective (hq'.trans hr.symm)
      obtain ⟨ha, hb', hz⟩ := C.coordinates_eq t k
        (hx'.trans ((congrArg _ (neg_neg s).symm).trans (hpt (-s))))
      obtain ⟨s₁, s₂⟩ := abs_le.1 hs
      obtain ⟨c₀, c₁, c₂⟩ := bendProfile_bounds hδ (-s)
      obtain ⟨h₁, h₂⟩ := (C.isSideDistances t x).around k
      have hcase := (C.bend_spec hi).1
      have harg : C.sideDist t k x - C.bend t k * C.squareHeight t x = -s := by
        rw [hb', hz]; ring
      rcases le_or_gt s (1 / 4) with hs' | hs'
      · have hp : bendProfile δ (-s) ≤ 9 / 32 ∧ -s + bendProfile δ (-s) ≤ 1 / 2 := by
          rcases le_or_gt δ (-s) with h | h
          · rw [bendProfile_of_le hδ h]
            constructor <;> linarith
          · rcases le_total 0 s with h' | h'
            · rw [abs_neg, abs_of_nonneg h'] at c₂
              constructor <;> linarith
            · rw [abs_neg, abs_of_nonpos h'] at c₂
              constructor <;> linarith
        have hbnd : -(1 / 4) ≤ C.sideDist t k x ∧ C.sideDist t k x ≤ 1 / 2 := by
          rw [hb']
          rcases hcase with e | e | e <;> rw [e] <;> constructor <;> linarith
        have hz' : |C.squareHeight t x| < 1 / 3 := by
          rw [hz, abs_lt]
          rcases hcase with e | e | e <;> rw [e] <;> constructor <;> linarith
        have hl : C.level δ t x = 0 := by
          rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances t x) (k := k) (by linarith)
              (by linarith),
            decide_eq_true hi, cornerValue_true_of_add_le hδ _ (by linarith), ha, sub_self,
            levelCap_of_le (by norm_num)]
        refine ⟨t, ⟨fun i => ?_, hz'⟩, ?_, hl⟩
        · obtain rfl | rfl | rfl | rfl := fin_four_cases k i <;> linarith
        · rw [hzero t k hi hbnd.2 hz'.le hl, harg, hz, sub_self]
      · -- seen from across
        obtain ⟨e₁, e₂, e₃⟩ := C.coordinates_partner hi x
        set r := (C.partner t k).1
        set l := (C.partner t k).2
        have hbp : bendProfile δ (-s) = s := by
          rw [bendProfile_of_le_neg hδ (by linarith), neg_neg]
        rw [hb', hz, hbp] at e₁ e₂
        have e₁' : C.sideDist r l x = s := by
          rw [e₁]; rcases hcase with e | e | e <;> rw [e] <;> ring
        have e₂' : C.squareHeight r x = 0 := by
          rw [e₂]; rcases hcase with e | e | e <;> rw [e] <;> ring
        obtain ⟨g₁, g₂⟩ := (C.isSideDistances r x).around l
        rw [ha] at e₃
        have hl : C.level δ r x = 0 := by
          rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances r x) (k := l + 1)
            (by rw [(fin_four_add l).1]; linarith) (by linarith), (fin_four_add l).1,
            cornerValue_comm,
            decide_eq_true (C.isInner_partner hi), cornerValue_true_of_add_le hδ _ (by linarith),
            g₁, e₃, show (3 : ℝ) - (3 - 1) - 1 = 0 by norm_num, levelCap_of_le (by norm_num)]
        refine ⟨r, ⟨fun i => ?_, by rw [e₂']; norm_num⟩, ?_, hl⟩
        · obtain rfl | rfl | rfl | rfl := fin_four_cases l i <;> linarith
        · rw [C.height_eq_squareHeight hδ fun i _ => ?_, e₂']
          rw [e₂', abs_zero]
          obtain rfl | rfl | rfl | rfl := fin_four_cases l i <;> linarith
  · rintro ⟨t, ⟨hy, hz⟩, hh, hl⟩
    have hl' : sheetLevel δ (fun i => decide (C.IsInner t i)) (fun i => C.sideDist t i x) = 0 := hl
    by_cases hnear : ∃ i, C.sideDist t i x < 1 / 2
    · -- near a side
      obtain ⟨k, hk⟩ := hnear
      obtain ⟨hA, hlo, hhi⟩ := side_of_level hδ hδ' (C.isSideDistances t x) (k := k)
        (by rw [hl']; norm_num) hk.le
      have hi : C.IsInner t k := by simpa using hA
      rw [hzero t k hi hk.le hz.le hl, sub_eq_zero] at hh
      set s := C.sideDist t k x - C.bend t k * C.squareHeight t x with hsd
      have hs : |s| ≤ 1 / 2 := by
        have hbz := abs_le.1 ((C.abs_mul_bend_le hi _).trans hz.le)
        obtain ⟨z₁, z₂⟩ := abs_lt.1 hz
        have hlow := hy k
        rw [abs_le]
        constructor
        · by_contra hlt
          rw [bendProfile_of_le_neg hδ (by linarith)] at hh
          rcases (C.bend_spec hi).1 with e | e | e <;> rw [e] at hh hsd <;> linarith
        · by_contra hgt
          rw [bendProfile_of_le hδ (by linarith), mul_zero] at hh
          rw [hh, mul_zero, sub_zero] at hsd
          linarith
      obtain ⟨h₁, -⟩ := (C.isSideDistances t x).around k
      have hone : ∀ (B : Bool) (p : ℝ), -(1 / 2) < p →
          cornerValue δ true B p (C.sideDist t k x - 1) = 0 → p = 0 := fun B p hp h => by
        rcases le_or_gt (C.sideDist t k x - 1 + δ) p with h' | h'
        · rwa [cornerValue_true_of_add_le hδ _ h'] at h
        · have := (cornerValue_bounds hδ true B p (C.sideDist t k x - 1)).1
          rcases max_choice p (C.sideDist t k x - 1) with e | e <;> rw [e] at this <;> linarith
      rcases le_or_gt (C.sideDist t (k + 3) x) (3 / 2) with hle | hgt
      · rw [sheetLevel_eq hδ hδ' (C.isSideDistances t x) (k := k) hle (by linarith)] at hl'
        have h := hone _ (C.sideDist t (k + 3) x - 1) (by linarith) (by
          rw [← decide_eq_true hi]; exact eq_zero_of_levelCap_eq_zero hl')
        exact C.mem_of_bent hi (by linarith) hs hh
      · rw [sheetLevel_eq hδ hδ' (C.isSideDistances t x) (k := k + 1)
          (by rw [(fin_four_add k).1]; linarith) (by linarith), (fin_four_add k).1,
          cornerValue_comm] at hl'
        have h := hone _ (C.sideDist t (k + 1) x - 1) (by linarith) (by
          rw [← decide_eq_true hi]; exact eq_zero_of_levelCap_eq_zero hl')
        obtain ⟨e₁, e₂, e₃⟩ := C.coordinates_partner hi x
        have he := C.bend_partner hi
        have harg : C.sideDist (C.partner t k).1 (C.partner t k).2 x - C.bend t k *
            C.squareHeight (C.partner t k).1 x = -s := by
          rw [e₁, e₂, hsd]
          rcases (C.bend_spec hi).1 with e | e | e <;> rw [e] <;> ring
        refine C.mem_of_bent (C.isInner_partner hi) (by rw [e₃]; linarith) ?_ ?_
        · rwa [he, harg, abs_neg]
        · rw [he, harg, e₂, bendProfile_neg]
          rcases (C.bend_spec hi).1 with e | e | e <;> rw [e] at hh hsd ⊢ <;> linarith
    · -- in the quarter of a corner
      push Not at hnear
      obtain ⟨k, ha, hb⟩ := (C.isSideDistances t x).exists_corner
      rw [C.height_eq_squareHeight hδ fun i _ => by linarith [hnear i]] at hh
      rw [sheetLevel_eq hδ hδ' (C.isSideDistances t x) ha hb] at hl'
      obtain ⟨s, hs, hsc⟩ := exists_cornerCoord hδ
        (abs_le.2 ⟨by linarith [hnear (k + 3)], by linarith⟩)
        (abs_le.2 ⟨by linarith [hnear k], by linarith⟩) (eq_zero_of_levelCap_eq_zero hl')
      obtain ⟨q, -, hq⟩ := C.exists_rounded_false δ t k
      refine C.mem_roundedCurve_rim.2 ⟨q, s, hs, ?_⟩
      rw [hq, hsc]
      conv_lhs => rw [C.eq_coordinates t k x, hh]
      simp

omit [Fintype κ] in
/-- Where all sides are two fifths away and the height is small, the height is the height over
the square, also nearby. -/
theorem eventually_height_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ}
    (hy : ∀ i, 2 / 5 < C.sideDist t i x) (hz : C.squareHeight t x = 0) :
    ∀ᶠ y in 𝓝 x, C.height δ t y = ⟪y - x, C.normal t⟫ := by
  have hc : ∀ i, Continuous fun y => C.sideDist t i y := fun i => by unfold sideDist; fun_prop
  have hc' : Continuous fun y => C.squareHeight t y := by unfold squareHeight; fun_prop
  filter_upwards [eventually_all.2 fun i => (hc i).continuousAt.eventually (lt_mem_nhds (hy i)),
    hc'.abs.continuousAt.eventually (gt_mem_nhds (show |C.squareHeight t x| < 1 / 4 by
      rw [hz]; norm_num))] with y h₁ h₂
  rw [C.height_eq_squareHeight hδ fun i _ => by linarith [h₁ i], ← sub_zero (C.squareHeight t y),
    ← hz, squareHeight, squareHeight, ← inner_sub_left, sub_sub_sub_cancel_right]

omit [Fintype κ] in
/-- The change of a distance from a side. -/
theorem sideDist_sub (t : κ) (k : Fin 4) (y : PolyLink.R3) :
    C.sideDist t k y - C.sideDist t k x = ⟪y - x, C.inward t k⟫ := by
  rw [sideDist, sideDist, ← inner_sub_left, sub_sub_sub_cancel_right]

/-- **At the middle of an edge of the rim height and level are coordinates normal to it.** -/
theorem exists_normal_frame (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {v : Vertex} (hv : v ∈ C.rim) :
    let b := latticePoint (C.rimNext v) - latticePoint v
    let x := latticePoint v + (1 / 2 : ℝ) • b
    ∃ t w n, x ∈ C.box t ∧
      (n 0 = b 1 * w 2 - b 2 * w 1 ∧ n 1 = b 2 * w 0 - b 0 * w 2 ∧
        n 2 = b 0 * w 1 - b 1 * w 0) ∧
      ⟪w, w⟫ = 1 ∧ ⟪b, w⟫ = 0 ∧
      ∀ᶠ y in 𝓝 x, C.height δ t y = ⟪y - x, n⟫ ∧ C.level δ t y = ⟪y - x, w⟫ := by
  intro b x
  obtain ⟨⟨⟨t, k, β⟩, hβ⟩, rfl⟩ := C.mem_rim.1 hv
  have hb : b = latticePoint (C.rimPoint (C.rimStep ⟨(t, k, β), hβ⟩)) -
      latticePoint (C.rimPoint ⟨(t, k, β), hβ⟩) := by
    exact congrArg (fun w => latticePoint w - _) (C.rimNext_rimPoint _)
  have hcont : ∀ r i, Continuous fun y => C.sideDist r i y := fun r i => by
    unfold sideDist; fun_prop
  have hlt : ∀ r i x (c : ℝ), C.sideDist r i x < c → ∀ᶠ y in 𝓝 x, C.sideDist r i y < c :=
    fun r i x c h => (hcont r i).continuousAt.eventually (gt_mem_nhds h)
  have hgt : ∀ r i x (c : ℝ), c < C.sideDist r i x → ∀ᶠ y in 𝓝 x, c < C.sideDist r i y :=
    fun r i x c h => (hcont r i).continuousAt.eventually (lt_mem_nhds h)
  -- a point half a step from the inner point towards the side before, along that side
  have hside : ∀ r l, C.IsInner r l → ∀ x : PolyLink.R3,
      C.sideDist r l x = 1 / 2 →
      (C.sideDist r (l + 3) x = 1 → ∀ᶠ y in 𝓝 x,
        C.level δ r y = ⟪y - x, C.inward r (l + 3)⟫) ∧
      (C.sideDist r (l + 1) x = 1 → ∀ᶠ y in 𝓝 x,
        C.level δ r y = ⟪y - x, C.inward r (l + 1)⟫) := by
    intro r l hl x h₀
    obtain ⟨f₁, -, -, -, -, -, -, -⟩ := fin_four_add l
    constructor <;> intro h₁
    · filter_upwards [hlt r l x (3 / 4) (by linarith),
        hgt r (l + 3) x (15 / 16) (by linarith),
        hlt r (l + 3) x (17 / 16) (by linarith)]
        with y g₀ g₁ g₂
      rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances r y) (k := l) (by linarith) (by linarith),
        decide_eq_true hl, cornerValue_true_of_add_le hδ _ (by linarith),
        levelCap_of_le (by linarith), ← C.sideDist_sub, h₁]
    · filter_upwards [hlt r l x (3 / 4) (by linarith),
        hgt r (l + 1) x (15 / 16) (by linarith),
        hlt r (l + 1) x (17 / 16) (by linarith)]
        with y g₀ g₁ g₂
      rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances r y) (k := l + 1)
        (by rw [f₁]; linarith) (by linarith), f₁, cornerValue_comm, decide_eq_true hl,
        cornerValue_true_of_add_le hδ _ (by linarith), levelCap_of_le (by linarith),
        ← C.sideDist_sub, h₁]
  cases β
  · obtain ⟨hii, hjj, -, hij, -, -⟩ := C.frame t k
    obtain ⟨n₀, n₁, n₂⟩ := C.normal_apply t k
    rw [C.rimStep_false] at hb
    by_cases hi : C.IsInner t k
    · -- towards an inner side
      rw [if_pos hi] at hb
      have hx : x = (3 : ℝ) • latticePoint (C.corner t k) + (1 : ℝ) • C.along t k +
          (1 / 2 : ℝ) • C.inward t k + (0 : ℝ) • C.normal t := by
        simp only [x, hb, latticePoint_rimPoint_false]
        module
      obtain ⟨ha, hb', hz⟩ := C.coordinates_eq t k hx
      obtain ⟨h₁, h₂⟩ := (C.isSideDistances t x).around k
      have hfar : ∀ i, 2 / 5 < C.sideDist t i x := fun i => by
        obtain rfl | rfl | rfl | rfl := fin_four_cases k i <;> linarith
      obtain ⟨-, -, e₃, -, -⟩ := C.frame_turn t k
      refine ⟨t, C.along t k, C.normal t, ⟨fun i => by linarith [hfar i], by rw [hz]; norm_num⟩,
        ?_, hii, by rw [hb, inner_neg_left, real_inner_comm, hij, neg_zero],
        (C.eventually_height_eq hδ hδ' hfar hz).and
          (by simpa only [e₃] using (hside t k hi x hb').1 ha)⟩
      simp only [hb, n₀, n₁, n₂, PiLp.neg_apply]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · -- along an outer side
      rw [if_neg hi] at hb
      have hx : x = (3 : ℝ) • latticePoint (C.corner t k) + (3 / 2 : ℝ) • C.along t k +
          (1 : ℝ) • C.inward t k + (0 : ℝ) • C.normal t := by
        simp only [x, hb, latticePoint_rimPoint_false]
        module
      obtain ⟨ha, hb', hz⟩ := C.coordinates_eq t k hx
      obtain ⟨h₁, h₂⟩ := (C.isSideDistances t x).around k
      have hfar : ∀ i, 2 / 5 < C.sideDist t i x := fun i => by
        obtain rfl | rfl | rfl | rfl := fin_four_cases k i <;> linarith
      refine ⟨t, C.inward t k, C.normal t, ⟨fun i => by linarith [hfar i], by rw [hz]; norm_num⟩,
        by simp only [hb]; exact ⟨n₀, n₁, n₂⟩, hjj, by rw [hb, hij],
        (C.eventually_height_eq hδ hδ' hfar hz).and ?_⟩
      filter_upwards [hgt t k x (15 / 16) (by linarith),
        hlt t k x (17 / 16) (by linarith),
        hgt t (k + 3) x (47 / 32) (by linarith),
        hlt t (k + 3) x (49 / 32) (by linarith)]
        with y g₀ g₁ g₂ g₃
      obtain ⟨f₁, -, -, -, -, -, -, -⟩ := fin_four_add k
      obtain ⟨j₁, -⟩ := (C.isSideDistances t y).around k
      rcases le_total (C.sideDist t (k + 3) y) (3 / 2) with hle | hge
      · rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances t y) (k := k) hle (by linarith),
          levelCap_cornerValue_middle hδ hδ' _ _ (by linarith), decide_eq_false hi, cond_false,
          levelCap_of_le (by linarith), ← C.sideDist_sub, hb']
      · rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances t y) (k := k + 1)
          (by rw [f₁]; linarith) (by linarith), f₁, cornerValue_comm,
          levelCap_cornerValue_middle hδ hδ' _ _ (by linarith), decide_eq_false hi, cond_false,
          levelCap_of_le (by linarith), ← C.sideDist_sub, hb']
  · -- leaving an inner side, seen from across
    have hi : C.IsInner t k := hβ rfl
    rw [C.rimStep_true hi] at hb
    obtain ⟨-, -, hc⟩ := C.partner_spec hi
    set r := (C.partner t k).1
    set l := (C.partner t k).2
    obtain ⟨e₁, -, -, e₄, -⟩ := C.frame_turn r l
    obtain ⟨f₁, -, -, -, f₅, -, f₇, -⟩ := fin_four_add l
    have hx : x = (3 : ℝ) • latticePoint (C.corner r (l + 1)) + (1 / 2 : ℝ) • C.along r (l + 1) +
        (1 : ℝ) • C.inward r (l + 1) + (0 : ℝ) • C.normal r := by
      simp only [x, hb, latticePoint_rimPoint_true]
      rw [e₁, e₄, hc, C.along_partner hi]
      module
    obtain ⟨ha, hb', hz⟩ := C.coordinates_eq r (l + 1) hx
    rw [f₁] at ha
    obtain ⟨hii, hjj, -, hij, -, -⟩ := C.frame r (l + 1)
    obtain ⟨n₀, n₁, n₂⟩ := C.normal_apply r (l + 1)
    obtain ⟨h₁, h₂⟩ := (C.isSideDistances r x).around l
    have hfar : ∀ i, 2 / 5 < C.sideDist r i x := fun i => by
      obtain rfl | rfl | rfl | rfl := fin_four_cases l i <;> linarith
    rw [← e₄] at hb
    exact ⟨r, C.inward r (l + 1), C.normal r,
      ⟨fun i => by linarith [hfar i], by rw [hz]; norm_num⟩,
      by simp only [hb]; exact ⟨n₀, n₁, n₂⟩, hjj, by rw [hb, hij],
      (C.eventually_height_eq hδ hδ' hfar hz).and
        ((hside r l (C.isInner_partner hi) x ha).2 hb')⟩

end SquareComplex

end FloerLinks.GrigsbyNi

end
