/-
Standard spheres with holes: any boundary circle may be the outer one.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Inversion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StandardRow

/-!
# Any hole may be put outside

The standard spheres with holes are discs with a row of holes.  The inversion about the centre of a
hole puts this hole outside and keeps the lower half.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isRowMap_inversion`: the homeomorphism, with the new holes.
* `FurtherTheorems.MaximalMarkings.exists_isRowMap_turn`: the homeomorphism.  A given round circle
  stays round.
-/

open Metric Set BordismPresentation Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {R b r x : ℝ} {a : Finset ℂ}

/-- The circles of a disc with holes other than the one about `x`, by their centres and radii. -/
def otherCircles (R : ℝ) (a : Finset ℂ) (x : ℝ) : Finset (ℝ × ℝ) :=
  insert (0, R) ((a.erase x).image fun z => (z.re, 1 / 2))

/-- A statement about these circles. -/
theorem IsRowDisc.forall_otherCircles (hR : IsRowDisc R a) {p : ℝ × ℝ → Prop} :
    (∀ C ∈ otherCircles R a x, p C) ↔ p (0, R) ∧ ∀ y : ℝ, (y : ℂ) ∈ a → y ≠ x → p (y, 1 / 2) := by
  rw [otherCircles, Finset.forall_mem_insert, Finset.forall_mem_image]
  refine and_congr_right fun _ => ⟨fun h y hy hne => ?_, fun h z hz => ?_⟩
  · exact h (Finset.mem_erase.2 ⟨fun e => hne (Complex.ofReal_injective e), hy⟩)
  · obtain ⟨hne, hz⟩ := Finset.mem_erase.1 hz
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [(hR.mem z hz).1])
    exact h z.re (e.symm ▸ hz) fun h' => hne (by rw [← e, h'])

/-- The signs of the powers of `x`. -/
theorem IsRowDisc.power_otherCircles (hR : IsRowDisc R a) (hx : (x : ℂ) ∈ a) :
    power x (0, R) < 0 ∧ ∀ y : ℝ, (y : ℂ) ∈ a → y ≠ x → 0 < power x (y, 1 / 2) := by
  constructor
  · have := (hR.mem x hx).2
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    rw [power, sub_neg, sub_zero]
    exact sq_lt_sq' (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  · intro y hy hne
    have := hR.pairwise hx hy fun e => hne (Complex.ofReal_injective e).symm
    simp only [dist_ofReal] at this
    rw [power, sub_pos, ← sq_abs (x - y)]
    nlinarith

/-- **The inversion about the centre of a hole** carries the disc with the inverted holes onto the
disc with holes. -/
theorem IsRowDisc.inversion_mem_iff (hR : IsRowDisc R a) (hx : (x : ℂ) ∈ a) {v : ℂ} (hv : v ≠ 0) :
    (inversion x v ∈ holedDisc R a ↔ ‖v‖ ≤ 2 ∧ ∀ C ∈ otherCircles R a x,
      (invertedCircle x C).2 ≤ dist v (invertedCircle x C).1) ∧
    (inversion x v ∈ openHoledDisc R a ↔ ‖v‖ < 2 ∧ ∀ C ∈ otherCircles R a x,
      (invertedCircle x C).2 < dist v (invertedCircle x C).1) := by
  have hP := hR.power_otherCircles hx
  have hR₀ : 0 < R := one_half_pos.trans hR.half_lt
  have hmem : ∀ {p : ℂ → Prop}, (∀ z ∈ a, p z) ↔ p x ∧ ∀ y : ℝ, (y : ℂ) ∈ a → y ≠ x → p y := by
    refine fun {p} => ⟨fun h => ⟨h x hx, fun y hy _ => h y hy⟩, fun h z hz => ?_⟩
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [(hR.mem z hz).1])
    rw [← e] at hz ⊢
    rcases eq_or_ne z.re x with h' | h'
    exacts [h' ▸ h.1, h.2 _ hz h']
  have hn := norm_pos_iff.2 hv
  have h₀ := dist_inversion_of_neg hv hP.1 hR₀
  have h₁ := fun y hy hne => dist_inversion_of_pos hv (hP.2 y hy hne) one_half_pos
  simp only [Complex.ofReal_zero] at h₀
  have h₂ : (1 / 2 ≤ dist (inversion x v) x ↔ ‖v‖ ≤ 2) ∧
      (1 / 2 < dist (inversion x v) x ↔ ‖v‖ < 2) := by
    rw [dist_inversion, le_inv_comm₀ one_half_pos hn, lt_inv_comm₀ one_half_pos hn, one_div,
      inv_inv]
    exact ⟨.rfl, .rfl⟩
  constructor
  · rw [hR.forall_otherCircles, holedDisc, mem_sdiff, mem_closedBall, h₀.1]
    simp only [mem_iUnion, mem_ball, exists_prop, not_exists, not_and, not_lt]
    rw [hmem, h₂.1, and_left_comm]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₃_congr fun y hy hne => ?_
    rw [← not_lt, ← not_lt]
    exact not_congr (h₁ y hy hne).2
  · rw [hR.forall_otherCircles, openHoledDisc, mem_sdiff, mem_ball, h₀.2]
    simp only [mem_iUnion, mem_closedBall, exists_prop, not_exists, not_and, not_le]
    rw [hmem, h₂.2, and_left_comm]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₃_congr fun y hy hne => ?_
    rw [← not_le, ← not_le]
    exact not_congr (h₁ y hy hne).1

/-- The lowest point of a circle comes from a point of the lower half of a circle. -/
theorem inversion_lowest {C : ℝ × ℝ} (hC : power x C ≠ 0) (hr : 0 < C.2) :
    dist (x - (C.1 - C.2 * Complex.I) : ℂ)⁻¹ (invertedCircle x C).1 = (invertedCircle x C).2 ∧
      ((x - (C.1 - C.2 * Complex.I) : ℂ)⁻¹).im < 0 := by
  have h : (C.1 - C.2 * Complex.I : ℂ) ∈ sphere (C.1 : ℂ) C.2 := by simp [abs_of_pos hr]
  constructor
  · rw [← image_inversion_sphere hC hr] at h
    obtain ⟨w, hw, hwC⟩ := h
    rwa [← inversion_injective x (hwC.trans (inversion_inv_sub x _).symm)]
  · have := sign_im_inversion x (x - (C.1 - C.2 * Complex.I) : ℂ)⁻¹
    rw [inversion_inv_sub, sign_neg (by simpa using hr)] at this
    exact sign_eq_neg_one_iff.1 this.symm

/-- The centres of the inverted holes, scaled by `κ`. -/
def turnedHoles (R : ℝ) (a : Finset ℂ) (x κ : ℝ) : Finset ℂ :=
  (otherCircles R a x).image fun C => ((κ * (invertedCircle x C).1 : ℝ) : ℂ)

/-- **The inversion about a hole** puts this hole outside, after a homeomorphism which makes the
inverted holes equally large.  A given round circle becomes the scaled inverted one.  If the hole
was the first one to the right of the circle, then in the new row no hole is to the right of it. -/
theorem exists_isRowMap_inversion (hR : IsRowDisc R a) (h : IsRoundCut R a b r)
    (hq : (x : ℂ) ∈ a) :
    ∃ (κ : ℝ) (ρ : ℂ → ℂ), 0 < κ ∧ IsRowDisc (κ * 2) (turnedHoles R a x κ) ∧
      IsRoundCut (κ * 2) (turnedHoles R a x κ) (κ * (invertedCircle x (b, r)).1)
        (κ * (invertedCircle x (b, r)).2) ∧
      IsRowMap (κ * 2) (turnedHoles R a x κ) R a ρ ∧
      ρ (-(κ * 2 : ℝ) * Complex.I) = x - Complex.I / 2 ∧
      ρ '' sphere ((κ * (invertedCircle x (b, r)).1 : ℝ) : ℂ) (κ * (invertedCircle x (b, r)).2) =
        sphere (b : ℂ) r ∧
      ρ ((κ * (invertedCircle x (b, r)).1 : ℝ) -
        (κ * (invertedCircle x (b, r)).2 : ℝ) * Complex.I) = b - r * Complex.I ∧
      (b < x → r < |x - b| → (∀ z ∈ a, ‖z - b‖ < r ∨ z.re < b ∨ x ≤ z.re) →
        ∀ z ∈ turnedHoles R a x κ, ‖z - (κ * (invertedCircle x (b, r)).1 : ℝ)‖ <
          κ * (invertedCircle x (b, r)).2 ∨ z.re < κ * (invertedCircle x (b, r)).1) := by
  have hP := hR.power_otherCircles hq
  have hR₀ : 0 < R := one_half_pos.trans hR.half_lt
  have hxR : |x| + 1 / 2 < R := by simpa using (hR.mem x hq).2
  have hne : ∀ C ∈ otherCircles R a x, power x C ≠ 0 :=
    hR.forall_otherCircles.2 ⟨hP.1.ne, fun y hy hne => (hP.2 y hy hne).ne'⟩
  have hpos : ∀ C ∈ otherCircles R a x, 0 < C.2 :=
    hR.forall_otherCircles.2 ⟨hR₀, fun _ _ _ => one_half_pos⟩
  have hpos' : ∀ {C : ℝ × ℝ}, power x C ≠ 0 → 0 < C.2 → 0 < (invertedCircle x C).2 :=
    fun hC hr => div_pos hr (abs_pos.2 hC)
  have hE : power x (b, r) ≠ 0 := by
    have := h.bounds.2 x hq
    have hr := h.pos
    rw [power, sub_ne_zero, Ne, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hr]
    intro e
    rcases this with h | h <;> linarith
  -- the inverted holes and the inverted circle
  have hhole : ∀ (y : ℝ), (y : ℂ) ∈ a → y ≠ x → ∀ v ∈ closedBall
      ((invertedCircle x (y, 1 / 2)).1 : ℂ) (invertedCircle x (y, 1 / 2)).2,
      v ≠ 0 ∧ dist (inversion x v) y ≤ 1 / 2 := fun y hy hyx v hv => by
    have hp := hP.2 y hy hyx
    have hv₀ : v ≠ 0 := by
      rintro rfl
      exact ((dist_zero_invertedCircle hp.ne' one_half_pos).1 hp).not_ge hv
    exact ⟨hv₀, (dist_inversion_of_pos hv₀ hp one_half_pos).1.2 hv⟩
  have hout : ∀ v ∈ closedBall ((invertedCircle x (0, R)).1 : ℂ) (invertedCircle x (0, R)).2,
      v ≠ 0 → R ≤ ‖inversion x v‖ := fun v hv hv₀ => by
    have := (dist_inversion_of_neg hv₀ hP.1 hR₀).2
    rw [Complex.ofReal_zero, dist_zero_right] at this
    exact not_lt.1 fun h => (this.1 h).not_ge hv
  have hnorm : ∀ {v : ℂ} {y : ℝ}, (y : ℂ) ∈ a → dist v y ≤ 1 / 2 → ‖v‖ < R := fun {v y} hy hv => by
    have := dist_triangle v y 0
    rw [dist_zero_right, dist_zero_right] at this
    linarith [(hR.mem y hy).2]
  have hapart : ∀ {v : ℂ} {y z : ℝ}, (y : ℂ) ∈ a → (z : ℂ) ∈ a → y ≠ z → dist v y ≤ 1 / 2 →
      1 / 2 < dist v z := fun {v y z} hy hz hne hv => by
    have := dist_triangle_left (y : ℂ) z v
    have : 1 < dist (y : ℂ) z := hR.pairwise hy hz fun e => hne (Complex.ofReal_injective e)
    linarith
  have hin : ∀ C ∈ otherCircles R a x,
      closedBall ((invertedCircle x C).1 : ℂ) (invertedCircle x C).2 ⊆ ball 0 2 := by
    intro C hC v hv
    by_contra hv₂
    rw [mem_ball_zero_iff, not_lt] at hv₂
    have hv₀ : v ≠ 0 := norm_pos_iff.1 (two_pos.trans_le hv₂)
    have hd : dist (inversion x v) x ≤ 1 / 2 := by
      rw [dist_inversion, one_div]
      exact inv_anti₀ two_pos hv₂
    revert C
    refine hR.forall_otherCircles.2 ⟨fun hv => ?_, fun y hy hne hv => ?_⟩
    · exact (hout v hv hv₀).not_gt (hnorm hq hd)
    · exact (hapart hq hy hne.symm hd).not_ge (hhole y hy hne v hv).2
  have hcirc : ∀ v ∈ sphere ((invertedCircle x (b, r)).1 : ℂ) (invertedCircle x (b, r)).2,
      ‖v‖ < 2 ∧ ∀ C ∈ otherCircles R a x,
        (invertedCircle x C).2 < dist v (invertedCircle x C).1 := by
    intro v hv
    have hv₀ : v ≠ 0 := by
      rintro rfl
      have := dist_zero_invertedCircle hE h.pos
      rcases lt_or_gt_of_ne hE with h | h
      exacts [(this.2 h).ne hv, (this.1 h).ne' hv]
    have := mem_image_of_mem (inversion x) hv
    rw [image_inversion_sphere hE h.pos] at this
    exact (hR.inversion_mem_iff hq hv₀).2.1 (h.subset this)
  have hdis : (otherCircles R a x : Set (ℝ × ℝ)).PairwiseDisjoint fun C =>
      closedBall ((invertedCircle x C).1 : ℂ) (invertedCircle x C).2 := by
    refine hR.forall_otherCircles.2 ⟨hR.forall_otherCircles.2 ⟨fun h => absurd rfl h,
      fun y hy hyx _ => disjoint_left.2 fun v hv hv' => ?_⟩, fun y hy hyx =>
      hR.forall_otherCircles.2 ⟨fun _ => disjoint_left.2 fun v hv hv' => ?_,
        fun z hz hzx hne => disjoint_left.2 fun v hv hv' => ?_⟩⟩
    · obtain ⟨hv₀, hvy⟩ := hhole y hy hyx v hv'
      exact (hout v hv hv₀).not_gt (hnorm hy hvy)
    · obtain ⟨hv₀, hvy⟩ := hhole y hy hyx v hv
      exact (hout v hv' hv₀).not_gt (hnorm hy hvy)
    · exact (hapart hy hz (fun e => hne (by rw [e])) (hhole y hy hyx v hv).2).not_ge
        (hhole z hz hzx v hv').2
  obtain ⟨κ, T, hκ, hT, hR', h', hTR, hTR', hTC, hTE, hTE'⟩ := exists_axial_standard
    (fun C hC => hpos' (hne C hC) (hpos C hC)) (hpos' hE h.pos) hin
    (fun v hv => mem_ball_zero_iff.2 (hcirc v hv).1) hdis
    (fun C hC => disjoint_left.2 fun v hv hvC => ((hcirc v hv).2 C hC).not_ge hvC)
    (fun C hC => inversion_lowest (hne C hC) (hpos C hC)) (inversion_lowest hE h.pos)
  set a' := (otherCircles R a x).image fun C => ((κ * (invertedCircle x C).1 : ℝ) : ℂ)
  have hmem : ∀ z, (z ∈ holedDisc (κ * 2) a' ↔ ‖T z‖ ≤ 2 ∧ ∀ C ∈ otherCircles R a x,
      (invertedCircle x C).2 ≤ dist (T z) (invertedCircle x C).1) ∧
      (z ∈ openHoledDisc (κ * 2) a' ↔ ‖T z‖ < 2 ∧ ∀ C ∈ otherCircles R a x,
        (invertedCircle x C).2 < dist (T z) (invertedCircle x C).1) := fun z => by
    constructor
    · rw [holedDisc, mem_sdiff, mem_closedBall_zero_iff, ← (hTR z).1]
      simp only [mem_iUnion, mem_ball, exists_prop, not_exists, not_and, a',
        Finset.forall_mem_image]
      refine and_congr_right fun _ => forall₂_congr fun C hC => ?_
      rw [← ((hTC C hC).1 z).2, not_lt]
    · rw [openHoledDisc, mem_sdiff, mem_ball_zero_iff, ← (hTR z).2]
      simp only [mem_iUnion, mem_closedBall, exists_prop, not_exists, not_and, a',
        Finset.forall_mem_image]
      refine and_congr_right fun _ => forall₂_congr fun C hC => ?_
      rw [← ((hTC C hC).1 z).1, not_le]
  have hT₀ : ∀ z ∈ holedDisc (κ * 2) a', T z ≠ 0 := fun z hz e => by
    have := ((hmem z).1.1 hz).2 _ (Finset.mem_insert_self _ _)
    rw [e] at this
    exact ((dist_zero_invertedCircle hP.1.ne hR₀).2 hP.1).not_ge this
  have hT₁ : ∀ z ∈ openHoledDisc (κ * 2) a', T z ≠ 0 := fun z hz => hT₀ z <| by
    obtain ⟨h₁, h₂⟩ := (hmem z).2.1 hz
    exact (hmem z).1.2 ⟨h₁.le, fun C hC => (h₂ C hC).le⟩
  have hsph : ∀ {c c' : ℂ} {s s' : ℝ}, (∀ z, dist (T z) c = s ↔ dist z c' = s') →
      T '' sphere c' s' = sphere c s := fun h => by
    ext w
    obtain ⟨z, rfl⟩ := T.surjective w
    rw [T.injective.mem_set_image, mem_sphere, mem_sphere, h]
  have hlow : inversion x (T (-(κ * 2 : ℝ) * Complex.I)) = x - Complex.I / 2 := by
    rw [hTR', inversion]
    push_cast
    rw [mul_inv, Complex.inv_I]
    ring
  have hsurj : ∀ z ∈ holedDisc R a, ∃ w, T w ≠ 0 ∧ inversion x (T w) = z := fun z hz => by
    obtain ⟨w, hw⟩ := T.surjective (x - z)⁻¹
    refine ⟨w, ?_, by rw [hw, inversion_inv_sub]⟩
    rw [hw]
    refine inv_ne_zero (sub_ne_zero.2 ?_)
    rintro rfl
    exact hz.2 (mem_iUnion₂.2 ⟨x, hq, mem_ball_self one_half_pos⟩)
  refine ⟨κ, inversion x ∘ T, hκ, hR', h', ⟨fun z hz => ?_,
    ⟨fun z hz => ?_, ?_, fun z hz => ?_⟩, ⟨fun z hz => ?_, ?_, fun z hz => ?_⟩, fun z hz => ?_,
    ?_, ?_, fun z hz => ?_⟩, hlow, ?_, ?_, ?_⟩
  · exact ((continuousAt_const.sub (continuousAt_inv₀ (hT₀ z hz))).comp
      T.continuous.continuousAt).continuousWithinAt
  · exact (hR.inversion_mem_iff hq (hT₀ z hz)).1.2 ((hmem z).1.1 hz)
  · exact ((inversion_injective x).comp T.injective).injOn
  · obtain ⟨w, hw, rfl⟩ := hsurj z hz
    exact ⟨w, (hmem w).1.2 ((hR.inversion_mem_iff hq hw).1.1 hz), rfl⟩
  · exact (hR.inversion_mem_iff hq (hT₁ z hz)).2.2 ((hmem z).2.1 hz)
  · exact ((inversion_injective x).comp T.injective).injOn
  · obtain ⟨w, hw, rfl⟩ := hsurj z (openHoledDisc_subset R a hz)
    exact ⟨w, (hmem w).2.2 ((hR.inversion_mem_iff hq hw).2.1 hz), rfl⟩
  · exact (isOrientationPreservingAt_inversion x (hT₁ z hz)).comp (hT.orientation z)
  · rintro _ (rfl | ⟨z, hz, rfl⟩)
    · have h₂ : ∀ z, dist (T z) 0 = 2 ↔ dist z 0 = κ * 2 := fun z => by
        rw [dist_zero_right, dist_zero_right, eq_iff_le_not_lt, (hTR z).1, (hTR z).2,
          ← eq_iff_le_not_lt]
      have h₃ := image_inversion_sphere_zero x (1 / 2)
      rw [one_div, inv_inv] at h₃
      rw [image_comp, hsph h₂, h₃]
      exact Or.inr ⟨x, hq, by rw [one_div]⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hz
      have h₂ : ∀ z, dist (T z) (invertedCircle x C).1 = (invertedCircle x C).2 ↔
          dist z (κ * (invertedCircle x C).1 : ℝ) = 1 / 2 := fun z => by
        rw [eq_iff_le_not_lt, ((hTC C hC).1 z).1, ((hTC C hC).1 z).2, ← eq_iff_le_not_lt]
      rw [image_comp, hsph h₂, image_inversion_sphere (hne C hC) (hpos C hC)]
      clear h₂
      revert C
      exact hR.forall_otherCircles.2
        ⟨fun _ => Or.inl (by simp), fun y hy _ _ => Or.inr ⟨y, hy, rfl⟩⟩
  · rintro _ (rfl | ⟨z, hz, rfl⟩)
    · exact Or.inr ⟨x, hq, hlow.symm⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hz
      rw [Function.comp_apply, (hTC C hC).2, inversion_inv_sub]
      revert C
      exact hR.forall_otherCircles.2 ⟨fun _ => Or.inl (by simp), fun y hy _ _ => Or.inr ⟨y, hy, by
        push_cast
        ring⟩⟩
  · rw [← sign_nonpos_iff, Function.comp_apply, sign_im_inversion, hT.sign_im, sign_nonpos_iff]
  · rw [image_comp, hsph hTE, image_inversion_sphere hE h.pos]
  · rw [Function.comp_apply, hTE', inversion_inv_sub]
  · intro hbx hrx hz
    have hr := h.pos
    rw [abs_of_pos (sub_pos.2 hbx)] at hrx
    have hp : 0 < power x (b, r) := by
      rw [power, sub_pos]
      exact pow_lt_pow_left₀ hrx hr.le two_ne_zero
    refine Finset.forall_mem_image.2 fun C hC => ?_
    rw [← dist_eq_norm, dist_ofReal, ← mul_sub, abs_mul, abs_of_pos hκ, Complex.ofReal_re,
      mul_lt_mul_iff_right₀ hκ, mul_lt_mul_iff_right₀ hκ]
    by_contra! hc
    obtain ⟨hc₁, hc₂⟩ := hc
    obtain ⟨c, hcC⟩ : ∃ c, c = (invertedCircle x C).1 := ⟨_, rfl⟩
    rw [← hcC] at hc₁ hc₂
    -- the inverted centre of the hole lies between the circle and the hole which was put outside
    have he : 0 < (invertedCircle x (b, r)).1 := div_pos (sub_pos.2 hbx) hp
    have hc₀ : 0 < c := he.trans_le hc₂
    have hu : inversion x c = (x - c⁻¹ : ℝ) := by rw [inversion]; push_cast; rfl
    have hu₁ : b < x - c⁻¹ := by
      have h₁ : c⁻¹ ≤ power x (b, r) / (x - b) := by
        have := inv_anti₀ he hc₂
        rwa [invertedCircle, inv_div] at this
      have h₂ : power x (b, r) / (x - b) < x - b := by
        rw [div_lt_iff₀ (sub_pos.2 hbx), power]
        nlinarith
      linarith
    have hu₂ : b + r ≤ x - c⁻¹ := by
      have := (dist_inversion_of_pos (w := c) (Complex.ofReal_ne_zero.2 hc₀.ne') hp hr).2
      rw [hu, dist_ofReal, dist_ofReal, abs_of_pos (sub_pos.2 hu₁)] at this
      linarith [not_lt.1 (mt this.1 hc₁.not_gt)]
    have hu₃ : x - c⁻¹ < x := sub_lt_self _ (inv_pos.2 hc₀)
    have hcm : (c : ℂ) ∈ closedBall ((invertedCircle x C).1 : ℂ) (invertedCircle x C).2 :=
      hcC ▸ mem_closedBall_self (hpos' (hne C hC) (hpos C hC)).le
    clear hcC
    revert C
    refine hR.forall_otherCircles.2 ⟨fun hcm => ?_, fun y hy hyx hcm => ?_⟩
    · have := hout c hcm (Complex.ofReal_ne_zero.2 hc₀.ne')
      rw [hu, Complex.norm_real, Real.norm_eq_abs] at this
      refine this.not_gt (abs_lt.2 ⟨?_, ?_⟩)
      · linarith [h.bounds.1, neg_abs_le b]
      · linarith [le_abs_self x]
    · have h₁ := (hhole y hy hyx c hcm).2
      have h₂ : 1 < dist (x : ℂ) y :=
        hR.pairwise hq hy fun e => hyx (Complex.ofReal_injective e).symm
      have h₃ := h.bounds.2 y hy
      have h₄ := hz y hy
      rw [hu, dist_ofReal, abs_le] at h₁
      rw [← dist_eq_norm, dist_ofReal, Complex.ofReal_re] at h₄
      rw [dist_ofReal, lt_abs] at h₂
      rcases h₄ with h₄ | h₄ | h₄
      · linarith [h₃.resolve_right fun h => by linarith, le_abs_self (y - b)]
      · rw [abs_of_neg (sub_neg.2 h₄)] at h₃
        rcases h₃ with h₃ | h₃ <;> linarith
      · rcases h₂ with h₂ | h₂ <;> linarith

/-- **Any hole may be put outside**, and a given round circle stays round.  If the hole was the
first one to the right of the circle, then in the new row no hole is to the right of it. -/
theorem exists_isRowMap_turn (hR : IsRowDisc R a) (h : IsRoundCut R a b r) {q : ℂ} (hq : q ∈ a) :
    ∃ R' a' b' r' ρ, IsRowDisc R' a' ∧ IsRoundCut R' a' b' r' ∧ IsRowMap R' a' R a ρ ∧
      ρ (-R' * Complex.I) = q - Complex.I / 2 ∧ ρ '' sphere (b' : ℂ) r' = sphere (b : ℂ) r ∧
      ρ (b' - r' * Complex.I) = b - r * Complex.I ∧
      (b < q.re → r < ‖q - b‖ → (∀ z ∈ a, ‖z - b‖ < r ∨ z.re < b ∨ q.re ≤ z.re) →
        ∀ z ∈ a', ‖z - b'‖ < r' ∨ z.re < b') := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = q := ⟨q.re, Complex.ext rfl (by simp [(hR.mem q hq).1])⟩
  obtain ⟨κ, ρ, -, hR', h', hρ, h₁, h₂, h₃, h₄⟩ := exists_isRowMap_inversion hR h hq
  rw [← dist_eq_norm, dist_ofReal]
  exact ⟨_, _, _, _, ρ, hR', h', hρ, h₁, h₂, h₃, h₄⟩

end FurtherTheorems.MaximalMarkings
