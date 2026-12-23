/-
The annulus of a slide of an arc in the coordinates of the plane model.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.ArcProfile
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.SlidePlane
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# The plane of a slide of an arc

The model annulus is read in the plane model by bending, after the reflection `v ↦ 3 + P x - v`
when the slide goes from the profile `P` to the line.  The circle stays round, the slid arc
becomes the level curve of a linear function and the new one that of the bent profile's level
function; the region between them and the circle is a compact set inside the annulus.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.arcCoord`, `planeCoord`: the change of coordinates.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_arcPlane`: the model.
-/

open Set Function Metric Complex
open FloerTheory.BorderedMoves (slideAnnulus slideProfile)
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- How much the line is raised: by one when the slide is read backwards. -/
def arcShift (b : Bool) : ℝ :=
  if b then 1 else 0

/-- The reflection that interchanges the profile with the line and fixes the circle. -/
def arcFlip (b : Bool) (w : ℂ) : ℂ :=
  ⟨w.re, if b then 3 + slideProfile w.re - w.im else w.im⟩

/-- The plane coordinates of a point of the annulus. -/
def planeCoord (b : Bool) (w : ℂ) : ℂ :=
  ⟨bentAxis (w.re ^ 2) (arcFlip b w).im, w.re⟩

/-- The part of the plane that the coordinates reach. -/
def bentDomain : Set ℂ :=
  {z | 0 < 26 - 10 * z.re - z.im ^ 2}

/-- The point of the annulus at plane coordinates. -/
def arcCoord (b : Bool) (z : ℂ) : ℂ :=
  arcFlip b ⟨z.im, -5 + √(26 - 10 * z.re - z.im ^ 2)⟩

variable (b : Bool)

/-- The shift is zero or one. -/
theorem arcShift_mem : arcShift b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [arcShift]

/-- The profile as a function of the point is smooth. -/
theorem contDiff_slideProfile : ContDiff ℝ ∞ slideProfile :=
  contDiff_const.sub (contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))))

/-- A point of the plane with smooth coordinates varies smoothly. -/
theorem contDiffOn_mk {S : Set ℂ} {f g : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ (fun z => (⟨f z, g z⟩ : ℂ)) S :=
  (((Complex.ofRealCLM.contDiff.comp_contDiffOn hf).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hg).mul contDiffOn_const)).congr
      fun z _ => Complex.mk_eq_add_mul_I (f z) (g z))

/-- The reflection is an involution. -/
theorem arcFlip_arcFlip (w : ℂ) : arcFlip b (arcFlip b w) = w := by
  cases b <;> simp [arcFlip]

/-- The reflection is smooth. -/
theorem contDiff_arcFlip : ContDiff ℝ ∞ (arcFlip b) := by
  refine contDiffOn_univ.1 (contDiffOn_mk Complex.reCLM.contDiff.contDiffOn ?_)
  cases b
  · simp only [Bool.false_eq_true, if_false]
    exact Complex.imCLM.contDiff.contDiffOn
  · simpa using ((contDiff_const.add (contDiff_slideProfile.comp Complex.reCLM.contDiff)).sub
      Complex.imCLM.contDiff).contDiffOn

/-- The domain is open. -/
theorem isOpen_bentDomain : IsOpen bentDomain :=
  isOpen_lt continuous_const
    ((continuous_const.sub (continuous_const.mul Complex.continuous_re)).sub
      (Complex.continuous_im.pow 2))

/-- The coordinates in the annulus are smooth on the domain. -/
theorem contDiffOn_arcCoord : ContDiffOn ℝ ∞ (arcCoord b) bentDomain := by
  refine (contDiff_arcFlip b).comp_contDiffOn (contDiffOn_mk Complex.imCLM.contDiff.contDiffOn ?_)
  refine contDiffOn_const.add (ContDiffOn.sqrt ?_ fun z (hz : 0 < _) => hz.ne')
  exact ((contDiff_const.sub (contDiff_const.mul Complex.reCLM.contDiff)).sub
    (Complex.imCLM.contDiff.pow 2)).contDiffOn

/-- The plane coordinates are smooth. -/
theorem contDiff_planeCoord : ContDiff ℝ ∞ (planeCoord b) := by
  refine contDiffOn_univ.1 (contDiffOn_mk ?_ Complex.reCLM.contDiff.contDiffOn)
  have hv : ContDiff ℝ ∞ fun w => (arcFlip b w).im :=
    Complex.imCLM.contDiff.comp (contDiff_arcFlip b)
  simp only [bentAxis]
  exact (hv.add ((((Complex.reCLM.contDiff.pow 2).add (hv.pow 2)).sub contDiff_const).div_const
    _)).neg.contDiffOn

/-- In the plane the height over the axis is the bent height. -/
theorem bentAxis_arcCoord {z : ℂ} (hz : z ∈ bentDomain) :
    -5 < (arcFlip b (arcCoord b z)).im ∧ (arcCoord b z).re = z.im ∧
      bentAxis (z.im ^ 2) (arcFlip b (arcCoord b z)).im = z.re := by
  have hs := Real.sq_sqrt (le_of_lt (show (0 : ℝ) < 26 - 10 * z.re - z.im ^ 2 from hz))
  simp only [arcCoord, arcFlip_arcFlip]
  refine ⟨by linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 26 - 10 * z.re - z.im ^ 2 from hz)], rfl, ?_⟩
  rw [bentAxis]
  nlinarith

/-- The plane coordinates undo the coordinates in the annulus. -/
theorem planeCoord_arcCoord {z : ℂ} (hz : z ∈ bentDomain) : planeCoord b (arcCoord b z) = z := by
  obtain ⟨-, h1, h2⟩ := bentAxis_arcCoord b hz
  refine Complex.ext ?_ h1
  show bentAxis ((arcCoord b z).re ^ 2) _ = _
  rw [h1]
  exact h2

/-- Where the height is more than minus five the coordinates in the annulus undo the plane ones. -/
theorem arcCoord_planeCoord {w : ℂ} (hw : -5 < (arcFlip b w).im) :
    planeCoord b w ∈ bentDomain ∧ arcCoord b (planeCoord b w) = w := by
  set v := (arcFlip b w).im
  have he : 26 - 10 * (planeCoord b w).re - (planeCoord b w).im ^ 2 = (v + 5) ^ 2 := by
    show 26 - 10 * bentAxis (w.re ^ 2) v - w.re ^ 2 = _
    rw [bentAxis]
    ring
  refine ⟨?_, ?_⟩
  · show 0 < 26 - 10 * (planeCoord b w).re - (planeCoord b w).im ^ 2
    rw [he]
    exact pow_pos (by linarith) 2
  rw [arcCoord, he, Real.sqrt_sq (by linarith)]
  show arcFlip b ⟨w.re, -5 + (v + 5)⟩ = w
  rw [show -5 + (v + 5) = v by ring,
    show (⟨w.re, v⟩ : ℂ) = arcFlip b w from Complex.ext rfl rfl, arcFlip_arcFlip]

/-- In the ball of radius four the height is more than minus five. -/
theorem height_gt {w : ℂ} (hw : ‖w‖ ≤ 4) : -5 < (arcFlip b w).im := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have h3 := (bentHeight_mem 0 (w.re ^ 2)).1
  rw [bentHeight_sq] at h3
  cases b <;> simp [arcFlip] <;> linarith

/-- Heights of the slid and the new arc. -/
theorem height_eq_iff (w : ℂ) :
    ((arcFlip b w).im = 2 + arcShift b ↔ w.im = if b then slideProfile w.re else 2) ∧
      ((arcFlip b w).im = bentHeight (arcShift b) (w.re ^ 2) ↔
        w.im = if b then 2 else slideProfile w.re) := by
  rw [bentHeight_sq]
  cases b
  · simp [arcFlip, arcShift]
  · simp [arcFlip, arcShift]
    constructor <;> constructor <;> intro h <;> linarith

/-- The middle of the annulus under the profile. -/
theorem norm_lt_four {x v : ℝ} (hx : x ^ 2 ≤ 9) (h1 : slideProfile x ≤ v) (h2 : v ≤ 2) :
    ‖(⟨x, v⟩ : ℂ)‖ < 4 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [Complex.sq_norm, Complex.normSq_mk]
  rw [show slideProfile x = bentHeight 0 (x ^ 2) by rw [bentHeight_sq, add_zero]] at h1
  obtain ⟨h3, -⟩ := bentHeight_mem 0 (x ^ 2)
  rcases le_total (x ^ 2) (25 / 4) with hx' | hx'
  · nlinarith
  · have hs : 5 / 2 ≤ √(x ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h4 : Real.smoothTransition (3 - √(x ^ 2)) ≤ 1 / 2 :=
      (Real.smoothTransition.monotone (show 3 - √(x ^ 2) ≤ 1 / 2 by linarith)).trans
        (le_of_eq (by
          simp only [Real.smoothTransition]
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul, div_mul_eq_div_div,
            div_right_comm, div_self (expNegInvGlue.pos_of_pos (by norm_num)).ne']))
    rw [bentHeight] at h1
    nlinarith

/-- **The plane model of a slide of an arc.**  The compact region lies in the annulus, holds the
circle and the middles of both arcs, and in every open set round it makes a slide plane. -/
theorem exists_arcPlane :
    ∃ (q : ℝ → ℝ) (C : Set ℂ), C ⊆ bentDomain ∧ sphere (0 : ℂ) 1 ⊆ C ∧
      (∀ z ∈ C, 1 ≤ ‖arcCoord b z‖ ∧ ‖arcCoord b z‖ < 4) ∧
      (∀ w ∈ slideAnnulus, w.re ^ 2 ≤ 9 →
        (w.im = (if b then slideProfile w.re else 2) ∨ w.im = if b then 2 else slideProfile w.re) →
          planeCoord b w ∈ C) ∧
      (∀ z ∈ bentDomain, (z.im ^ 2 = arcLeft (arcShift b) z.re ↔
          (arcCoord b z).im = if b then slideProfile (arcCoord b z).re else 2) ∧
        (z.im ^ 2 = q z.re ↔
          (arcCoord b z).im = if b then 2 else slideProfile (arcCoord b z).re)) ∧
      arcCoord b '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 ∧
      (∀ z ∈ C, conj z ∈ C) ∧
      ∀ O, IsOpen O → C ⊆ O →
        IsSlidePlane (arcLeft (arcShift b)) q 0 1 (arcRoot (arcShift b)) O C := by
  set h := arcShift b with hh'
  have hh : h ∈ Icc (0 : ℝ) 1 := arcShift_mem b
  obtain ⟨q, hq, hanti, hq', hinv, hinv'⟩ := exists_arcLevel hh
  have hle : ∀ {u X : ℝ}, u ≤ q X ↔ X ≤ bentAxis u (bentHeight h u) := fun {u X} => by
    conv_lhs => rw [← hinv u]
    exact hanti.le_iff_ge
  have hroot : arcRoot h ≤ -2 := by rw [arcRoot, bentAxis]; nlinarith [hh.1, hh.2]
  have hqX : ∀ {X : ℝ}, X ≤ 1 → 1 < q X := fun {X} hX => by
    by_contra hn
    have h1 := hinv' X
    rw [bentHeight_of_le (by linarith [not_lt.1 hn] : q X ≤ 4), bentAxis] at h1
    nlinarith [hh.1, hh.2, not_lt.1 hn]
  set C : Set ℂ := {z | z.im ^ 2 ≤ 9 ∧ arcLeft h z.re ≤ z.im ^ 2 ∧
    1 ≤ z.re ^ 2 + z.im ^ 2 ∧ z.im ^ 2 ≤ q z.re}
  have hCdom : C ⊆ bentDomain := fun z ⟨_, _, _, hz⟩ => by
    have h1 := hle.1 hz
    obtain ⟨h2, h3⟩ := bentHeight_mem h (z.im ^ 2)
    rw [bentAxis] at h1
    show 0 < 26 - 10 * z.re - z.im ^ 2
    nlinarith [hh.1]
  -- the height of a point of the region is between those of the two arcs
  have hband : ∀ z ∈ bentDomain,
      (arcLeft h z.re ≤ z.im ^ 2 ↔ (arcFlip b (arcCoord b z)).im ≤ 2 + h) ∧
      (z.im ^ 2 ≤ q z.re ↔ bentHeight h (z.im ^ 2) ≤ (arcFlip b (arcCoord b z)).im) ∧
      (z.im ^ 2 = arcLeft h z.re ↔ (arcFlip b (arcCoord b z)).im = 2 + h) ∧
      (z.im ^ 2 = q z.re ↔ (arcFlip b (arcCoord b z)).im = bentHeight h (z.im ^ 2)) := by
    intro z hz
    obtain ⟨hv, -, hX⟩ := bentAxis_arcCoord b hz
    have h2 : (-5 : ℝ) < 2 + h := by linarith [hh.1]
    have h3 : -5 < bentHeight h (z.im ^ 2) := by linarith [hh.1, (bentHeight_mem h (z.im ^ 2)).1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← bentAxis_le_iff h2 hv (u := z.im ^ 2), hX, bentAxis_line, arcLeft]
      constructor <;> intro e <;> linarith
    · rw [hle, ← bentAxis_le_iff hv h3 (u := z.im ^ 2), hX]
    · rw [arcLeft_eq_iff, ← hX, bentAxis_eq_iff hv h2]
    · conv_lhs => rw [← hinv (z.im ^ 2), hanti.injective.eq_iff, ← hX]
      rw [bentAxis_eq_iff h3 hv]
      exact eq_comm
  refine ⟨q, C, hCdom, fun z hz => ?_, fun z hz => ?_, fun w hw hx hwe => ?_, fun z hz => ?_,
    ?_, fun z hz => ?_, fun O hO hCO => ?_⟩
  · have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
      rw [← one_pow 2, ← mem_sphere_zero_iff_norm.1 hz, Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 : z.re ≤ 1 := by nlinarith
    refine ⟨by nlinarith, ?_, hn.ge, by nlinarith [hqX h1]⟩
    rw [arcLeft]
    nlinarith
  · obtain ⟨hu, hl, ho, hr⟩ := hz
    have hzd := hCdom ⟨hu, hl, ho, hr⟩
    obtain ⟨hv, hre, hX⟩ := bentAxis_arcCoord b hzd
    obtain ⟨h1, h2, -, -⟩ := hband z hzd
    have hv1 := h1.1 hl
    have hv2 := h2.1 hr
    set v := (arcFlip b (arcCoord b z)).im
    obtain ⟨hp, -⟩ := bentHeight_mem h (z.im ^ 2)
    -- outside the unit disc before the reflection
    have hs : 1 ≤ z.im ^ 2 + v ^ 2 := by
      by_contra hn
      rw [bentAxis] at hX
      have hsv : v ^ 2 < 1 := by nlinarith [sq_nonneg z.im]
      have hfac : (z.re ^ 2 + z.im ^ 2 - 1) =
          (z.im ^ 2 + v ^ 2 - 1) * (1 + v / 5 + (z.im ^ 2 + v ^ 2 - 1) / 100) := by
        rw [← hX]; ring
      have hpos : 0 < 1 + v / 5 + (z.im ^ 2 + v ^ 2 - 1) / 100 := by
        nlinarith [sq_nonneg z.im, sq_nonneg v, sq_nonneg (v + 1)]
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) hpos]
    have hw : arcCoord b z = ⟨z.im, (arcFlip b ⟨z.im, v⟩).im⟩ := by
      conv_lhs => rw [← arcFlip_arcFlip b (arcCoord b z)]
      refine Complex.ext ?_ ?_
      · exact hre
      · show _ = (arcFlip b ⟨z.im, v⟩).im
        rw [show (⟨z.im, v⟩ : ℂ) = arcFlip b (arcCoord b z) from Complex.ext hre.symm rfl]
    rw [bentHeight_sq] at hv2
    have hvmem : slideProfile z.im ≤ (arcFlip b ⟨z.im, v⟩).im ∧ (arcFlip b ⟨z.im, v⟩).im ≤ 2 := by
      rw [hh'] at hv1 hv2
      cases b <;> simp [arcFlip, arcShift] at hv1 hv2 ⊢ <;> constructor <;> linarith
    refine ⟨?_, hw ▸ norm_lt_four hu hvmem.1 hvmem.2⟩
    refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
    rw [hw, Complex.sq_norm, Complex.normSq_mk]
    rcases le_or_gt 1 (z.im ^ 2) with h' | h'
    · nlinarith [mul_self_nonneg (arcFlip b ⟨z.im, v⟩).im]
    · have hP : slideProfile z.im = -3 := by
        rw [← add_zero (slideProfile z.im), ← bentHeight_sq, bentHeight_of_le (by linarith)]
        ring
      cases b <;> simp [arcFlip, hP] <;> nlinarith
  · have hn : ‖w‖ ≤ 4 := hw.2
    obtain ⟨hdom, hback⟩ := arcCoord_planeCoord b (height_gt b hn)
    obtain ⟨h1, h2, h3, h4⟩ := hband _ hdom
    rw [hback] at h1 h2 h3 h4
    have him : (planeCoord b w).im = w.re := rfl
    obtain ⟨hp1, hp2⟩ := bentHeight_mem h (w.re ^ 2)
    refine ⟨by rw [him]; exact hx, h1.2 ?_, ?_, h2.2 ?_⟩
    · rcases hwe with e | e
      · exact ((height_eq_iff b w).1.2 e).le
      · rw [(height_eq_iff b w).2.2 e]; linarith
    · set v := (arcFlip b w).im
      have hs : 1 ≤ w.re ^ 2 + v ^ 2 := by
        rcases le_or_gt 1 (w.re ^ 2) with h' | h'
        · nlinarith
        · rcases hwe with e | e
          · rw [show v = 2 + h from (height_eq_iff b w).1.2 e]; nlinarith [hh.1]
          · rw [show v = bentHeight h (w.re ^ 2) from (height_eq_iff b w).2.2 e,
              bentHeight_of_le (by linarith)]
            nlinarith [hh.1, hh.2]
      show 1 ≤ bentAxis (w.re ^ 2) v ^ 2 + w.re ^ 2
      have hv : -3 ≤ v := by
        rcases hwe with e | e
        · linarith [hh.1, (height_eq_iff b w).1.2 e]
        · linarith [hh.1, hp1, (height_eq_iff b w).2.2 e]
      have hfac : bentAxis (w.re ^ 2) v ^ 2 + w.re ^ 2 - 1 =
          (w.re ^ 2 + v ^ 2 - 1) * (1 + v / 5 + (w.re ^ 2 + v ^ 2 - 1) / 100) := by
        rw [bentAxis]; ring
      nlinarith
    · rw [him]
      rcases hwe with e | e
      · rw [(height_eq_iff b w).1.2 e]; linarith
      · rw [(height_eq_iff b w).2.2 e]
  · obtain ⟨-, hre, -⟩ := bentAxis_arcCoord b hz
    obtain ⟨-, -, h3, h4⟩ := hband z hz
    refine ⟨h3.trans (height_eq_iff b _).1, h4.trans ?_⟩
    have := (height_eq_iff b (arcCoord b z)).2
    rwa [hre] at this ⊢
  · have hP : ∀ {w : ℂ}, ‖w‖ = 1 → slideProfile w.re = -3 ∧ w.re ^ 2 + w.im ^ 2 = 1 := by
      intro w hw
      have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [← one_pow 2, ← hw, Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [← add_zero (slideProfile w.re), ← bentHeight_sq, bentHeight_of_le (by nlinarith)]
      exact ⟨by ring, hn⟩
    refine Subset.antisymm (image_subset_iff.2 fun z hs => ?_) fun w hw => ?_
    · obtain ⟨-, hn⟩ := hP (mem_sphere_zero_iff_norm.1 hs)
      have hsqrt : √(26 - 10 * z.re - z.im ^ 2) = 5 - z.re := by
        rw [show 26 - 10 * z.re - z.im ^ 2 = (5 - z.re) ^ 2 by linarith,
          Real.sqrt_sq (by nlinarith)]
      have hP' : slideProfile z.im = -3 := by
        rw [← add_zero (slideProfile z.im), ← bentHeight_sq, bentHeight_of_le (by nlinarith)]
        ring
      rw [mem_preimage, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        Complex.sq_norm, arcCoord, hsqrt, show (-5 : ℝ) + (5 - z.re) = -z.re by ring]
      cases b <;> simp [arcFlip, Complex.normSq_mk, hP'] <;> linarith
    · obtain ⟨hPw, hn⟩ := hP (mem_sphere_zero_iff_norm.1 hw)
      have hv : (arcFlip b w).im ^ 2 = w.im ^ 2 := by cases b <;> simp [arcFlip, hPw]
      refine ⟨planeCoord b w, ?_,
        (arcCoord_planeCoord b (height_gt b (by
          rw [mem_sphere_zero_iff_norm.1 hw]; norm_num))).2⟩
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        planeCoord, Complex.normSq_mk, bentAxis, hv,
        show w.re ^ 2 + w.im ^ 2 - 1 = 0 by linarith]
      nlinarith
  · simpa [C] using hz
  · refine ⟨contDiff_const.mul (contDiff_const.sub contDiff_id), hq, one_pos, by linarith,
      by simp [arcLeft], ?_, fun X hX => by rw [arcLeft]; linarith, fun X hX => ?_, fun X hX => ?_,
      fun X hX _ => ?_, fun X hX t ht he => ?_, fun X hX d hd t ht he => ?_, hO, ?_, hCO,
      fun z hl ho hr => ?_⟩
    · show deriv (fun X => 10 * (arcRoot h - X)) (arcRoot h) < 0
      rw [(((hasDerivAt_id' _).const_sub (arcRoot h)).const_mul 10).deriv]
      norm_num
    · linarith [hqX (show X ≤ 1 by linarith [hX.2])]
    · have := hqX (show X ≤ 1 by linarith [hX.2])
      nlinarith
    · obtain ⟨h1, h2⟩ := bentHeight_mem h (arcLeft h X)
      exact hle.2 ((arcLeft_eq_iff.1 rfl).le.trans ((bentAxis_le_iff (by linarith [hh.1])
        (by linarith [hh.1])).2 (by linarith)))
    · have ha : 0 < arcLeft h X := by rw [arcLeft]; linarith
      have hqa : 1 < q X := hqX (by linarith)
      exfalso
      rcases ht.2.eq_or_lt with rfl | ht1
      · simp only [sub_self, zero_mul, one_mul, zero_add] at he
        linarith
      · nlinarith [mul_pos (sub_pos.2 ht1) (one_pos.trans hqa), mul_nonneg ht.1 ha.le]
    · have := hq' X
      rcases ht.1.eq_or_lt with rfl | ht0
      · simpa using this
      · nlinarith [ht.2, mul_pos ht0 hX]
    · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have hre := Complex.continuous_re
        have him := Complex.continuous_im
        exact (isClosed_le (him.pow 2) continuous_const).inter ((isClosed_le
          (continuous_const.mul (continuous_const.sub hre)) (him.pow 2)).inter ((isClosed_le
          continuous_const ((hre.pow 2).add (him.pow 2))).inter
            (isClosed_le (him.pow 2) (hq.continuous.comp hre))))
      · refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 20))
          fun z hz => ?_
        obtain ⟨hu, hl, -, hr⟩ := hz
        have h1 := hle.1 hr
        obtain ⟨h2, -⟩ := bentHeight_mem h (z.im ^ 2)
        rw [bentAxis] at h1
        rw [arcLeft, arcRoot, bentAxis] at hl
        rw [mem_closedBall_zero_iff]
        have him : |z.im| ≤ 3 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        have hre : |z.re| ≤ 17 := abs_le.2 ⟨by nlinarith [hh.1, hh.2], by nlinarith [hh.1, hh.2]⟩
        linarith [Complex.norm_le_abs_re_add_abs_im z]
    · by_cases hu : z.im ^ 2 ≤ 9
      · exact Or.inl ⟨hu, hl, by linarith [sub_zero z.re ▸ ho], hr⟩
      · refine Or.inr ?_
        have hd : z ∈ bentDomain := by
          have h1 := hle.1 hr
          rw [bentHeight_of_ge (le_of_not_ge hu), bentAxis] at h1
          show 0 < 26 - 10 * z.re - z.im ^ 2
          nlinarith [hh.1]
        obtain ⟨h1, h2, h3, h4⟩ := hband z hd
        have hv1 := h1.1 hl
        have hv2 := h2.1 hr
        rw [bentHeight_of_ge (le_of_not_ge hu)] at hv2
        rw [← h4.2 (by rw [bentHeight_of_ge (le_of_not_ge hu)]; linarith),
          ← h3.2 (by linarith)]

end FloerTheory.BorderedUniqueness.Lower

end
