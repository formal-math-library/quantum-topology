/-
The regions of a code away from the base point are discs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Regions

/-!
# The regions are discs

A face that is not marked is star shaped about its middle in its big squares, so its region
shrinks radially onto the disc of the chart at the middle.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.descend`: what respects the gluing, on the points.
* `FloerTheory.BorderedUniqueness.Realise.squeeze`, `unsqueeze`: the square and the quarter disc.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.continuousOn_of_bigPt`: continuity on the glued squares.
* `FloerTheory.BorderedUniqueness.Realise.nonempty_regionSet_homeomorph`: the discs.
-/

noncomputable section

open Set Function Equiv Metric Complex HeegaardFloer Topology Filter

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

section Descend

variable {ν σ : Perm (Fin m × ZMod 4)} {α : Type*}

/-- A function of corner and coordinate as a function of the point. -/
def descend (f : Fin m × ZMod 4 → ℂ → α) (x : (squares ν σ).Space) : α :=
  f (exists_bigPt x).choose (exists_bigPt x).choose_spec.choose

theorem descend_bigPt {f : Fin m × ZMod 4 → ℂ → α}
    (haxis : ∀ d, ∀ v ∈ Icc (0 : ℝ) 2, f d (v * I) = f (d.1, d.2 + 1) v)
    (hnear : ∀ d, ∀ v ∈ Icc (0 : ℝ) 1, f d (2 + v * I) = f (ν d) (v + 2 * I))
    (hfar : ∀ d, ∀ v ∈ Icc (1 : ℝ) 2, f d (2 + v * I) = f (σ d) (v + 2 * I))
    (d : Fin m × ZMod 4) {z : ℂ} (hz : z ∈ bigSquare) :
    descend f (bigPt ν σ d z) = f d z := by
  obtain ⟨h1, h2⟩ := (exists_bigPt (bigPt ν σ d z)).choose_spec.choose_spec
  exact bigPt_congr f haxis hnear hfar h1 hz h2

end Descend

variable {he : Involutive edge} {σ : Perm (Fin m × ZMod 4)}

/-- A map is continuous on an open set of the glued squares when it is so in the big squares. -/
theorem continuousOn_of_bigPt {Y : Type*} [TopologicalSpace Y]
    {U : Set (codeSquares he σ).Space} (hU : IsOpen U) {F : (codeSquares he σ).Space → Y}
    (hF : ∀ d, ContinuousOn (fun z => F (bigPt (facePerm edge he) σ d z))
      {z | z ∈ bigSquare ∧ bigPt (facePerm edge he) σ d z ∈ U}) : ContinuousOn F U := by
  rw [continuousOn_open_iff hU]
  refine fun V hV => isOpen_of_bigPt fun d => ?_
  have hd : IsOpen {z : bigSquare | bigPt (facePerm edge he) σ d z ∈ U} :=
    hU.preimage ((continuous_bigPt d).comp continuous_subtype_val)
  exact ((hF d).comp continuous_subtype_val.continuousOn fun z hz => ⟨z.2, hz⟩).isOpen_inter_preimage
    hd hV

/-- The closed quadrant. -/
def quadrant : Set ℂ :=
  {u | 0 ≤ u.re ∧ 0 ≤ u.im}

/-- A point of the quadrant other than `0` has a positive coordinate. -/
theorem max_pos_of_mem_quadrant {u : ℂ} (hu : u ∈ quadrant) (h0 : u ≠ 0) :
    0 < max u.re u.im := by
  refine lt_of_le_of_ne (hu.1.trans (le_max_left _ _)) fun e => h0 (Complex.ext ?_ ?_)
  · exact le_antisymm ((le_max_left _ _).trans e.symm.le) hu.1
  · exact le_antisymm ((le_max_right _ _).trans e.symm.le) hu.2

/-- The square `[0, 2)²` onto the quarter of the unit disc along the rays. -/
def squeeze (u : ℂ) : ℂ :=
  ((max u.re u.im / (2 * ‖u‖) : ℝ) : ℂ) * u

/-- The quarter of the unit disc onto the square `[0, 2)²` along the rays. -/
def unsqueeze (w : ℂ) : ℂ :=
  ((2 * ‖w‖ / max w.re w.im : ℝ) : ℂ) * w

theorem norm_le_two_mul_max {u : ℂ} (hu : u ∈ quadrant) : ‖u‖ ≤ 2 * max u.re u.im := by
  have h := norm_le_abs_re_add_abs_im u
  rw [abs_of_nonneg hu.1, abs_of_nonneg hu.2] at h
  linarith [le_max_left u.re u.im, le_max_right u.re u.im]

theorem squeeze_spec {u : ℂ} (hu : u ∈ quadrant) : squeeze u ∈ quadrant ∧
    ‖squeeze u‖ = max u.re u.im / 2 ∧ unsqueeze (squeeze u) = u := by
  rcases eq_or_ne u 0 with rfl | h0
  · simp [squeeze, unsqueeze, quadrant]
  have hmax := max_pos_of_mem_quadrant hu h0
  have hn : 0 < ‖u‖ := norm_pos_iff.2 h0
  set s : ℝ := max u.re u.im / (2 * ‖u‖) with hs
  have hs0 : 0 < s := by positivity
  have hre : (squeeze u).re = s * u.re := by simp only [squeeze, s, re_ofReal_mul]
  have him : (squeeze u).im = s * u.im := by simp only [squeeze, s, im_ofReal_mul]
  have hnorm : ‖squeeze u‖ = s * ‖u‖ := by
    rw [show squeeze u = (s : ℂ) * u from rfl, norm_mul, norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨⟨hre ▸ mul_nonneg hs0.le hu.1, him ▸ mul_nonneg hs0.le hu.2⟩, ?_, ?_⟩
  · rw [hnorm, hs]
    field_simp
  · rw [unsqueeze, hnorm, hre, him, ← mul_max_of_nonneg _ _ hs0.le,
      show squeeze u = (s : ℂ) * u from rfl, ← mul_assoc, ← ofReal_mul]
    have e : 2 * (s * ‖u‖) / (s * max u.re u.im) * s = 1 := by
      rw [hs]
      field_simp
    rw [e, ofReal_one, one_mul]

theorem unsqueeze_spec {w : ℂ} (hw : w ∈ quadrant) : unsqueeze w ∈ quadrant ∧
    max (unsqueeze w).re (unsqueeze w).im = 2 * ‖w‖ ∧ squeeze (unsqueeze w) = w := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [squeeze, unsqueeze, quadrant]
  have hmax := max_pos_of_mem_quadrant hw h0
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  set s : ℝ := 2 * ‖w‖ / max w.re w.im with hs
  have hs0 : 0 < s := by positivity
  have hre : (unsqueeze w).re = s * w.re := by simp only [unsqueeze, s, re_ofReal_mul]
  have him : (unsqueeze w).im = s * w.im := by simp only [unsqueeze, s, im_ofReal_mul]
  have hmax' : max (unsqueeze w).re (unsqueeze w).im = 2 * ‖w‖ := by
    rw [hre, him, ← mul_max_of_nonneg _ _ hs0.le, hs]
    field_simp
  have hnorm : ‖unsqueeze w‖ = s * ‖w‖ := by
    rw [show unsqueeze w = (s : ℂ) * w from rfl, norm_mul, norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨⟨hre ▸ mul_nonneg hs0.le hw.1, him ▸ mul_nonneg hs0.le hw.2⟩, hmax', ?_⟩
  rw [squeeze, hmax', hnorm, show unsqueeze w = (s : ℂ) * w from rfl, ← mul_assoc, ← ofReal_mul]
  have e : 2 * ‖w‖ / (2 * (s * ‖w‖)) * s = 1 := by field_simp
  rw [e, ofReal_one, one_mul]

theorem continuousOn_squeeze_unsqueeze :
    ContinuousOn squeeze quadrant ∧ ContinuousOn unsqueeze quadrant := by
  have key : ∀ (c : ℂ → ℝ) (K : ℝ), (∀ u ∈ quadrant, |c u| ≤ K) →
      (∀ u ∈ quadrant, u ≠ 0 → ContinuousAt c u) →
      ContinuousOn (fun u => (c u : ℂ) * u) quadrant := by
    intro c K hK hc u hu
    rcases eq_or_ne u 0 with rfl | h0
    · rw [ContinuousWithinAt, mul_zero]
      refine squeeze_zero_norm' (a := fun u => K * ‖u‖) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with v hv
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hK v hv) (norm_nonneg v)
      · exact ((continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
    · exact ((continuous_ofReal.continuousAt.comp (hc u hu h0)).mul continuousAt_id).continuousWithinAt
  have hm : Continuous fun u : ℂ => max u.re u.im := continuous_re.max continuous_im
  refine ⟨key _ (1 / 2) (fun u hu => ?_) fun u _ h0 => hm.continuousAt.div
      (continuousAt_const.mul continuous_norm.continuousAt) (by simpa using h0),
    key _ 4 (fun u hu => ?_) fun u hu h0 => (continuousAt_const.mul
      continuous_norm.continuousAt).div hm.continuousAt (max_pos_of_mem_quadrant hu h0).ne'⟩
  · rcases eq_or_ne u 0 with rfl | h0
    · simp
    have hn : 0 < ‖u‖ := norm_pos_iff.2 h0
    rw [abs_of_nonneg (div_nonneg (hu.1.trans (le_max_left _ _)) (by positivity)),
      div_le_iff₀ (by positivity)]
    linarith [max_le ((le_abs_self _).trans (abs_re_le_norm u))
      ((le_abs_self _).trans (abs_im_le_norm u))]
  · rcases eq_or_ne u 0 with rfl | h0
    · simp
    have hmax := max_pos_of_mem_quadrant hu h0
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hmax]
    linarith [norm_le_two_mul_max hu]

/-- The coordinate seen from the middle of the face. -/
def fromMiddle (u : ℂ) : ℂ :=
  2 + 2 * I - u

theorem fromMiddle_fromMiddle (z : ℂ) : fromMiddle (fromMiddle z) = z :=
  sub_sub_cancel _ _

theorem fromMiddle_mem_quadrant {z : ℂ} (hz : z ∈ bigSquare) : fromMiddle z ∈ quadrant :=
  ⟨by simp [fromMiddle]; linarith [hz.1.2], by simp [fromMiddle]; linarith [hz.2.2]⟩

theorem max_fromMiddle_lt {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    max (fromMiddle z).re (fromMiddle z).im < 2 :=
  max_lt (by simp [fromMiddle]; linarith) (by simp [fromMiddle]; linarith)

theorem fromMiddle_mem_bigSquare {u : ℂ} (hu : u ∈ quadrant) (h : max u.re u.im ≤ 2) :
    fromMiddle u ∈ bigSquare :=
  ⟨⟨by simp [fromMiddle]; linarith [le_max_left u.re u.im],
    by simp [fromMiddle]; linarith [hu.1]⟩,
    by simp [fromMiddle]; linarith [le_max_right u.re u.im],
    by simp [fromMiddle]; linarith [hu.2]⟩

theorem squeeze_axes {t : ℝ} (ht : 0 ≤ t) :
    squeeze t = ((t / 2 : ℝ) : ℂ) ∧ squeeze (t * I) = ((t / 2 : ℝ) : ℂ) * I ∧
      unsqueeze t = ((2 * t : ℝ) : ℂ) ∧ unsqueeze (t * I) = ((2 * t : ℝ) : ℂ) * I := by
  rcases ht.eq_or_lt with rfl | h
  · simp [squeeze, unsqueeze]
  simp only [squeeze, unsqueeze, norm_mul, norm_real, norm_I, mul_one, Real.norm_of_nonneg ht,
    mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_self, add_zero,
    max_eq_left ht, max_eq_right ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals push_cast; field_simp

variable {ρ : Perm (Fin m × ZMod 4)} {r : ℕ}

/-- **The region of a face away from the base point is a disc.** -/
theorem nonempty_regionSet_homeomorph (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P r) {d₀ : Fin m × ZMod 4} (hd₀ : d₀ ∉ P) :
    Nonempty (regionSet he ρ P d₀ ≃ₜ ball (0 : ℂ) 1) := by
  classical
  set σ := facePerm edge he * ρ with hσ
  set ν := facePerm edge he
  set S := codeSquares he σ
  let InFace : Fin m × ZMod 4 → Prop := fun d => faceKey edge P d = faceKey edge P d₀
  have hkey : ∀ d, InFace d → σ d = ν d := fun d hd => by
    have hdP : d ∉ P := fun hP => by simp [InFace, faceKey, hP, hd₀] at hd
    show ν (ρ d) = ν d
    rw [hρ.apply_eq d hdP]
  have hstep : ∀ d, (InFace (ν d) ↔ InFace d) ∧ (InFace (σ d) ↔ InFace d) := fun d => by
    simp only [InFace, ν, σ, (faceKey_step h hρ d).1, (faceKey_step h hρ d).2, and_self]
  -- in the big squares of the face the two halves of the far side are glued alike
  have hside : ∀ d, InFace d → ∀ v ∈ Icc (0 : ℝ) 2,
      bigPt ν σ d (2 + v * I) = bigPt ν σ (ν d) (v + 2 * I) := fun d hd v hv => by
    rcases le_total v 1 with h1 | h1
    · exact bigPt_near d ⟨hv.1, h1⟩
    · rw [bigPt_far d ⟨h1, hv.2⟩, hkey d hd]
  let small : Set ℂ := {z | ‖fromMiddle z‖ < 1 / 4}
  let big : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}
  let inMap : ℂ → ℂ := fun z => fromMiddle ((1 / 4 : ℝ) * squeeze (fromMiddle z))
  let outMap : ℂ → ℂ := fun z => fromMiddle (unsqueeze ((4 : ℝ) * fromMiddle z))
  let o := bigPt ν σ d₀ (2 + 2 * I)
  let f : Fin m × ZMod 4 → ℂ → S.Space := fun d z =>
    if InFace d ∧ z ∈ big then bigPt ν σ d (inMap z) else o
  let k : Fin m × ZMod 4 → ℂ → S.Space := fun d z =>
    if InFace d ∧ z ∈ small then bigPt ν σ d (outMap z) else o
  have hf : ∀ d, ∀ z ∈ bigSquare, descend f (bigPt ν σ d z) = f d z := by
    refine fun d z hz => descend_bigPt (fun d v hv => by simp [f, big]) ?_ ?_ d hz
    all_goals intro d v hv
    all_goals
      by_cases hd : InFace d
      swap
      · have hd' : ¬InFace (σ d) ∧ ¬InFace (ν d) :=
          ⟨mt (hstep d).2.1 hd, mt (hstep d).1.1 hd⟩
        simp [f, hd, hd']
      rcases (show 0 ≤ v by linarith [hv.1]).eq_or_lt with rfl | hv0
      · simp [f, big]
      have e1 : fromMiddle (2 + v * I) = ((2 - v : ℝ) : ℂ) * I := by
        rw [fromMiddle]; push_cast; ring
      have e2 : fromMiddle (v + 2 * I) = ((2 - v : ℝ) : ℂ) := by rw [fromMiddle]; push_cast; ring
      have hb : (2 + v * I : ℂ) ∈ big ∧ (v + 2 * I : ℂ) ∈ big := by simp [big, hv0]
      have i1 : inMap (2 + v * I) = 2 + ((2 - (2 - v) / 8 : ℝ) : ℂ) * I := by
        simp only [inMap, e1, (squeeze_axes (show 0 ≤ 2 - v by linarith [hv.2])).2.1]
        simp [fromMiddle]; ring
      have i2 : inMap (v + 2 * I) = ((2 - (2 - v) / 8 : ℝ) : ℂ) + 2 * I := by
        simp only [inMap, e2, (squeeze_axes (show 0 ≤ 2 - v by linarith [hv.2])).1]
        simp [fromMiddle]; ring
      simp only [f, hd, (hstep d).1.2 hd, hb.1, hb.2, and_self, if_true, i1, i2,
        hkey d hd]
      exact hside d hd _ ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hk : ∀ d, ∀ z ∈ bigSquare, descend k (bigPt ν σ d z) = k d z := by
    refine fun d z hz => descend_bigPt (fun d v hv => ?_) ?_ ?_ d hz
    · have h1 : (v * I : ℂ) ∉ small := fun hs => by
        have := (abs_re_le_norm _).trans_lt hs
        simp [fromMiddle] at this
        norm_num at this
      have h2 : (v : ℂ) ∉ small := fun hs => by
        have := (abs_im_le_norm _).trans_lt hs
        simp [fromMiddle] at this
        norm_num at this
      simp [k, h1, h2]
    all_goals intro d v hv
    all_goals
      by_cases hd : InFace d
      swap
      · have hd' : ¬InFace (σ d) ∧ ¬InFace (ν d) :=
          ⟨mt (hstep d).2.1 hd, mt (hstep d).1.1 hd⟩
        simp [k, hd, hd']
      have e1 : fromMiddle (2 + v * I) = ((2 - v : ℝ) : ℂ) * I := by
        rw [fromMiddle]; push_cast; ring
      have e2 : fromMiddle (v + 2 * I) = ((2 - v : ℝ) : ℂ) := by rw [fromMiddle]; push_cast; ring
      have hn : ((2 + v * I : ℂ) ∈ small ↔ 2 - v < 1 / 4) ∧
          ((v + 2 * I : ℂ) ∈ small ↔ 2 - v < 1 / 4) := by
        simp only [small, mem_ofPred_eq, e1, e2, norm_mul, norm_real, norm_I, mul_one,
          Real.norm_of_nonneg (show 0 ≤ 2 - v by linarith [hv.2]), and_self]
      by_cases hs : 2 - v < 1 / 4
      swap
      · simp only [k, hn.1, hn.2, hs, and_false, if_false]
      have i1 : outMap (2 + v * I) = 2 + ((2 - 8 * (2 - v) : ℝ) : ℂ) * I := by
        simp only [outMap, e1, ← mul_assoc, ← ofReal_mul,
          (squeeze_axes (show 0 ≤ 4 * (2 - v) by linarith [hv.2])).2.2.2]
        simp [fromMiddle]; ring
      have i2 : outMap (v + 2 * I) = ((2 - 8 * (2 - v) : ℝ) : ℂ) + 2 * I := by
        simp only [outMap, e2, ← ofReal_mul,
          (squeeze_axes (show 0 ≤ 4 * (2 - v) by linarith [hv.2])).2.2.1]
        simp [fromMiddle]; ring
      simp only [k, hd, (hstep d).1.2 hd, hn.1.2 hs, hn.2.2 hs, and_self, if_true,
        i1, i2, hkey d hd]
      exact hside d hd _ ⟨by linarith, by linarith [hv.2]⟩
  -- the chart at the middle
  obtain ⟨N, -, hNs, hNt, -⟩ := S.exists_vert_chart (((d₀, 2), 0) : Sub m × ZMod 4)
    (r := 1 / 4) (by norm_num) (by norm_num)
  set c : Sub m × ZMod 4 := ((d₀, 2), 0)
  have hrot : ∀ i : ℕ, S.rot^[i] c = (((σ ^ i) d₀, 2), 0) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih, rot_zero, sideMap_symm_two, pow_succ']
      rfl
  have hsrc : ∀ x, x ∈ N.source ↔ ∃ d z, InFace d ∧ z ∈ bigSquare ∧ z ∈ small ∧
      x = bigPt ν σ d z := by
    intro x
    rw [hNs]
    constructor
    · rintro ⟨⟨a, w⟩, hp, rfl⟩
      obtain ⟨i, ha, hw⟩ := mem_iUnion.1 hp
      rw [SquareGluing.cornerAt, hrot] at ha hw
      obtain rfl : a = ((σ ^ (i : ℕ)) d₀, 2) := ha
      have hin : InFace ((σ ^ (i : ℕ)) d₀) :=
        ((faceKey_eq_iff h hρ d₀ ((σ ^ (i : ℕ)) d₀)).2
          (Perm.sameCycle_pow_right.2 (.refl _ _))).symm
      refine ⟨_, toBig 2 w, hin, toBig_mem w.2, ?_, (bigPt_toBig _ 2 w.2).symm⟩
      rw [Complex.dist_eq] at hw
      show ‖fromMiddle (toBig 2 w)‖ < _
      convert hw using 2
      simp [fromMiddle, toBig, vertex, sidePoint, turn_zero, turn_two]
      ring
    · rintro ⟨d, z, hd, hz, hs, rfl⟩
      obtain ⟨i, hi, hc⟩ := S.exists_iterate_eq (c := c) (c' := ((d, 2), 0))
        ((sameCycle_map (f := σ) (fun d => (((d, 2), 0) : Sub m × ZMod 4)) (fun a => ⟨1, by
          rw [zpow_one, rot_zero, sideMap_symm_two]⟩)) ((faceKey_eq_iff h hρ d₀ d).1 hd.symm))
      have hre := (abs_re_le_norm _).trans_lt hs
      have him := (abs_im_le_norm _).trans_lt hs
      simp only [fromMiddle, sub_re, sub_im, add_re, add_im, mul_re, mul_im, re_ofNat, im_ofNat,
        I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add, abs_lt] at hre him
      have hq : z ∈ quarter 2 :=
        mem_quarter.2 (by
          simp +decide only [if_false]
          exact ⟨⟨by linarith, hz.1.2⟩, by linarith, hz.2.2⟩)
      refine ⟨⟨(d, 2), ⟨toLocal 2 z, hq⟩⟩, mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩, ?_⟩
      · rw [SquareGluing.cornerAt, hc]
        refine ⟨rfl, ?_⟩
        rw [Complex.dist_eq]
        show ‖toLocal 2 z - vertex 0‖ < _
        rw [show toLocal 2 z - vertex 0 = fromMiddle z by
          simp [fromMiddle, toLocal, vertex, sidePoint, turn_zero, turn_two]; ring]
        exact hs
      · rw [← bigPt_toBig d 2 hq, toBig_toLocal]
  have hopen : IsOpen (regionSet he ρ P d₀) := isOpen_regionSet h hρ d₀
  have hmemS : ∀ d, ∀ z ∈ bigSquare, (bigPt ν σ d z ∈ N.source → InFace d ∧ z ∈ small) := by
    intro d z hz hx
    obtain ⟨e, w, he', hw, hws, hew⟩ := (hsrc _).1 hx
    let f0 : Fin m × ZMod 4 → ℂ → Prop := fun d z => InFace d ∧ z ∈ small
    refine (bigPt_congr f0 ?_ ?_ ?_ hz hw hew).mpr ⟨he', hws⟩
    · intro d v hv
      refine propext (iff_of_false (fun hh => ?_) fun hh => ?_)
      · have := (abs_re_le_norm _).trans_lt hh.2
        simp [fromMiddle] at this
        norm_num at this
      · have := (abs_im_le_norm _).trans_lt hh.2
        simp [fromMiddle] at this
        norm_num at this
    all_goals intro d v hv
    all_goals
      have e1 : fromMiddle (2 + v * I) = ((2 - v : ℝ) : ℂ) * I := by rw [fromMiddle]; push_cast; ring
      have e2 : fromMiddle (v + 2 * I) = ((2 - v : ℝ) : ℂ) := by rw [fromMiddle]; push_cast; ring
      simp only [f0, small, mem_ofPred_eq, e1, e2, norm_mul, norm_I, mul_one, hstep d]
  -- the two maps
  have hin : ∀ z ∈ bigSquare, z ∈ big → inMap z ∈ bigSquare ∧ inMap z ∈ small ∧
      outMap (inMap z) = z := by
    intro z hz hb
    obtain ⟨hq, hn, hinv⟩ := squeeze_spec (fromMiddle_mem_quadrant hz)
    have hlt := max_fromMiddle_lt hb.1 hb.2
    have hq' : ((1 / 4 : ℝ) : ℂ) * squeeze (fromMiddle z) ∈ quadrant :=
      ⟨by simpa using hq.1, by simpa using hq.2⟩
    have hn' : ‖((1 / 4 : ℝ) : ℂ) * squeeze (fromMiddle z)‖ < 1 / 4 := by
      rw [norm_mul, norm_real, hn, Real.norm_of_nonneg (by norm_num)]
      linarith
    refine ⟨fromMiddle_mem_bigSquare hq' ?_, ?_, ?_⟩
    · exact (max_le ((le_abs_self _).trans (abs_re_le_norm _))
        ((le_abs_self _).trans (abs_im_le_norm _))).trans (by linarith)
    · show ‖fromMiddle (inMap z)‖ < _
      rwa [fromMiddle_fromMiddle]
    · simp only [outMap, inMap, fromMiddle_fromMiddle, ← mul_assoc, ← ofReal_mul]
      rw [show (4 * (1 / 4) : ℝ) = 1 by norm_num, ofReal_one, one_mul, hinv, fromMiddle_fromMiddle]
  have hout : ∀ z ∈ bigSquare, z ∈ small → outMap z ∈ bigSquare ∧ outMap z ∈ big ∧
      inMap (outMap z) = z := by
    intro z hz hs
    have hs' : ‖((4 : ℝ) : ℂ) * fromMiddle z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      have h4 : ‖fromMiddle z‖ < 1 / 4 := hs
      linarith
    have hq : ((4 : ℝ) : ℂ) * fromMiddle z ∈ quadrant := by
      obtain ⟨a, b⟩ := fromMiddle_mem_quadrant hz
      exact ⟨by simpa using a, by simpa using b⟩
    obtain ⟨hq', hmax, hinv⟩ := unsqueeze_spec hq
    have h1 := le_max_left (unsqueeze (((4 : ℝ) : ℂ) * fromMiddle z)).re
      (unsqueeze (((4 : ℝ) : ℂ) * fromMiddle z)).im
    have h2 := le_max_right (unsqueeze (((4 : ℝ) : ℂ) * fromMiddle z)).re
      (unsqueeze (((4 : ℝ) : ℂ) * fromMiddle z)).im
    refine ⟨fromMiddle_mem_bigSquare hq' (by linarith), ⟨?_, ?_⟩, ?_⟩
    · show 0 < (fromMiddle _).re
      generalize unsqueeze (((4 : ℝ) : ℂ) * fromMiddle z) = X at *
      simp [fromMiddle]
      linarith
    · show 0 < (fromMiddle _).im
      generalize unsqueeze (((4 : ℝ) : ℂ) * fromMiddle z) = X at *
      simp [fromMiddle]
      linarith
    · simp only [outMap, inMap, fromMiddle_fromMiddle, hinv, ← mul_assoc, ← ofReal_mul]
      rw [show (1 / 4 * 4 : ℝ) = 1 by norm_num, ofReal_one, one_mul, fromMiddle_fromMiddle]
  have hcontF : ContinuousOn (descend f) (regionSet he ρ P d₀) := by
    refine continuousOn_of_bigPt hopen fun d => ?_
    refine ContinuousOn.congr (f := fun z => bigPt ν σ d (inMap z)) ?_ fun z hz => ?_
    · refine (continuous_bigPt d).comp_continuousOn ?_
      exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_squeeze_unsqueeze.1.comp
        (continuous_const.sub continuous_id).continuousOn fun z hz =>
          fromMiddle_mem_quadrant hz.1))
    · show descend f (bigPt ν σ d z) = _
      rw [hf d z hz.1]
      exact if_pos ((mem_regionSet_iff h hρ hz.1).1 hz.2)
  have hcontK : ContinuousOn (descend k) N.source := by
    refine continuousOn_of_bigPt N.open_source fun d => ?_
    refine ContinuousOn.congr (f := fun z => bigPt ν σ d (outMap z)) ?_ fun z hz => ?_
    · refine (continuous_bigPt d).comp_continuousOn ?_
      exact continuousOn_const.sub (continuousOn_squeeze_unsqueeze.2.comp
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn fun z hz => by
          obtain ⟨a, b⟩ := fromMiddle_mem_quadrant hz.1
          exact ⟨by simpa [fromMiddle] using a, by simpa [fromMiddle] using b⟩)
    · show descend k (bigPt ν σ d z) = _
      rw [hk d z hz.1]
      exact if_pos (hmemS d z hz.1 hz.2)
  have hFmem : ∀ x ∈ regionSet he ρ P d₀,
      descend f x ∈ N.source ∧ descend k (descend f x) = x := by
    intro x hx
    obtain ⟨d, z, hz, rfl⟩ := exists_bigPt x
    obtain ⟨hd, hb⟩ := (mem_regionSet_iff h hρ hz).1 hx
    obtain ⟨h1, h2, h3⟩ := hin z hz hb
    rw [hf d z hz, show f d z = bigPt ν σ d (inMap z) from if_pos ⟨hd, hb⟩]
    refine ⟨(hsrc _).2 ⟨d, _, hd, h1, h2, rfl⟩, ?_⟩
    rw [hk d _ h1, show k d (inMap z) = bigPt ν σ d (outMap (inMap z)) from if_pos ⟨hd, h2⟩, h3]
  have hKmem : ∀ x ∈ N.source,
      descend k x ∈ regionSet he ρ P d₀ ∧ descend f (descend k x) = x := by
    intro x hx
    obtain ⟨d, z, hd, hz, hs, rfl⟩ := (hsrc _).1 hx
    obtain ⟨h1, h2, h3⟩ := hout z hz hs
    rw [hk d z hz, show k d z = bigPt ν σ d (outMap z) from if_pos ⟨hd, hs⟩]
    refine ⟨(mem_regionSet_iff h hρ h1).2 ⟨hd, h2⟩, ?_⟩
    rw [hf d _ h1, show f d (outMap z) = bigPt ν σ d (inMap (outMap z)) from if_pos ⟨hd, h2⟩, h3]
  set R := (1 / 4 : ℝ) ^ (4 / S.order c : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  let e₁ : regionSet he ρ P d₀ ≃ₜ N.source :=
    { toFun := fun x => ⟨_, (hFmem x x.2).1⟩
      invFun := fun x => ⟨_, (hKmem x x.2).1⟩
      left_inv := fun x => Subtype.ext (hFmem x x.2).2
      right_inv := fun x => Subtype.ext (hKmem x x.2).2
      continuous_toFun := hcontF.domRestrict.subtype_mk _
      continuous_invFun := hcontK.domRestrict.subtype_mk _ }
  refine ⟨e₁.trans (N.toHomeomorphSourceTarget.trans ?_)⟩
  refine (Homeomorph.setCongr hNt).trans (((Homeomorph.mulLeft₀ ((R : ℂ)⁻¹)
    (inv_ne_zero (ofReal_ne_zero.2 hR.ne'))).image _).trans (Homeomorph.setCongr ?_))
  ext z
  simp only [mem_image, mem_ball_zero_iff, Homeomorph.coe_mulLeft₀]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR, mul_one]
    exact hw
  · intro hz
    refine ⟨R * z, ?_, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hR.ne') z⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hz

end FloerTheory.BorderedUniqueness.Realise

end
