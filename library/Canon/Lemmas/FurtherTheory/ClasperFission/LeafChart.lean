/-
The chart of a new leaf in the band of an edge.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Clasper.RadialTurn
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Lemmas.FurtherTheory.ClasperFission.EdgeBall

/-!
# A leaf in the band of an edge

An edge between two nodes is replaced by two linked leaves.  Seen from a node, the standard annulus
with its band is drawn into the first part of the band of the edge.

## Main definitions and results

* `FurtherTheory.ClasperFission.leafChart`: the chart of the new leaf.
-/

open Set Clasper FiniteTypeFoundations
open scoped ContDiff Topology
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one monotone_step
  hasDerivAt_step deriv_step_nonneg)

noncomputable section

namespace FurtherTheory.ClasperFission

/-! ### The plane of the leaf -/

/-- The band of the leaf, stretched a little at its far end. -/
def stretch (x : ℝ) : ℝ := x + step 3 (63 / 20) x / 20

theorem contDiff_stretch : ContDiff ℝ ∞ stretch := contDiff_id.add ((contDiff_step _ _).div_const _)

theorem hasDerivAt_stretch (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt stretch d x :=
  ⟨1 + deriv (step 3 (63 / 20)) x / 20, by
    have := deriv_step_nonneg (a := 3) (b := 63 / 20) (by norm_num) x
    positivity, (hasDerivAt_id x).add ((hasDerivAt_step _ _ x).div_const _)⟩

theorem strictMono_stretch : StrictMono stretch :=
  strictMono_of_hasDerivAt_pos (fun x => (hasDerivAt_stretch x).choose_spec.2)
    fun x => (hasDerivAt_stretch x).choose_spec.1

theorem stretch_of_le {x : ℝ} (h : x ≤ 3) : stretch x = x := by
  rw [stretch, step_of_le (by norm_num) h, zero_div, add_zero]

theorem stretch_of_ge {x : ℝ} (h : 63 / 20 ≤ x) : stretch x = x + 1 / 20 := by
  rw [stretch, step_of_ge (by norm_num) h]

/-- The angle between the band and the starting point of the circle of the Hopf link. -/
def loopAngle (b : Bool) : ℝ := if b then 0 else Real.pi

/-- The leaf in the plane, drawn together near the unit circle. -/
def loopPoint (b : Bool) (ζ : ℂ) : ℂ :=
  LeafSqueeze.radialTurn (loopAngle b) ((stretch ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I)

/-- The scale of the heights and widths. -/
def loopWidth (x : ℝ) : ℝ := 21 / 40 + 19 / 40 * step (3 / 2) (16 / 5) x

theorem loopWidth_mem (x : ℝ) : loopWidth x ∈ Icc (21 / 40 : ℝ) 1 := by
  have h0 := step_nonneg (3 / 2) (16 / 5) x
  have h1 := step_le_one (3 / 2) (16 / 5) x
  exact ⟨by rw [loopWidth]; linarith, by rw [loopWidth]; linarith⟩

theorem loopWidth_of_le {x : ℝ} (h : x ≤ 3 / 2) : loopWidth x = 21 / 40 := by
  rw [loopWidth, step_of_le (by norm_num) h, mul_zero, add_zero]

theorem loopWidth_of_ge {x : ℝ} (h : 16 / 5 ≤ x) : loopWidth x = 1 := by
  rw [loopWidth, step_of_ge (by norm_num) h]
  norm_num

theorem exists_axisProfile : ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ t, deriv P t < 0) ∧
    (∀ t ≤ 3 / 2, P t = 99 / 40 - t / 4) ∧ ∀ t, 16 / 5 ≤ t → P t = 21 / 4 - t := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 3 / 2)
    (b := 16 / 5) (α₀ := 1 / 4) (α₁ := 1) (β₀ := -(99 / 40)) (β₁ := -(21 / 4)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨-φ, h1.neg, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [deriv.neg]
    exact neg_neg_of_pos (h2 t)
  · rw [Pi.neg_apply, h3 t ht]
    ring
  · rw [Pi.neg_apply, h4 t ht]
    ring

/-- The place along the band of the edge. -/
def axisProfile : ℝ → ℝ := exists_axisProfile.choose

theorem contDiff_axisProfile : ContDiff ℝ ∞ axisProfile := exists_axisProfile.choose_spec.1

theorem deriv_axisProfile_neg (t : ℝ) : deriv axisProfile t < 0 :=
  exists_axisProfile.choose_spec.2.1 t

theorem axisProfile_of_le {t : ℝ} (h : t ≤ 3 / 2) : axisProfile t = 99 / 40 - t / 4 :=
  exists_axisProfile.choose_spec.2.2.1 t h

theorem axisProfile_of_ge {t : ℝ} (h : 16 / 5 ≤ t) : axisProfile t = 21 / 4 - t :=
  exists_axisProfile.choose_spec.2.2.2 t h

theorem strictAnti_axisProfile : StrictAnti axisProfile :=
  strictAnti_of_deriv_neg deriv_axisProfile_neg

/-! ### The chart -/

/-- The chart of the leaf, seen from the node: the annulus with its band in the band of the edge. -/
def leafChart (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  quarterTurn axisProfile (p.1, ((loopPoint b p.2).re : ℂ) +
    ((loopWidth (loopPoint b p.2).re * (loopPoint b p.2).im : ℝ) : ℂ) * Complex.I)

theorem leafChart_eq (b : Bool) : leafChart b =
    quarterTurn axisProfile ∘ updIm (fun p => loopWidth p.2.re * p.2.im) ∘
      Prod.map id (LeafSqueeze.radialTurn (loopAngle b)) ∘ updRe fun p => stretch p.2.re := rfl

/-- The chart is smooth with positive Jacobian. -/
theorem smoothPosAt_leafChart (b : Bool) (p : ℝ × ℂ) : SmoothPosAt (leafChart b) p := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := contDiff_complex_re.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := contDiff_complex_im.comp contDiff_snd
  have h1 : ∀ p : ℝ × ℂ, SmoothPosAt (updRe fun p => stretch p.2.re) p := fun p => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_stretch p.2.re
    exact smoothPosAt_updRe_of_hasDerivAt hd (contDiff_stretch.comp hre).contDiffAt (by simpa)
  have h2 : ∀ p : ℝ × ℂ, SmoothPosAt (Prod.map id (LeafSqueeze.radialTurn (loopAngle b))) p :=
    fun p => smoothPosAt_productMap contDiff_id (by simp) (LeafSqueeze.contDiff_radialTurn _)
      (LeafSqueeze.det_fderiv_radialTurn_pos _ _)
  have h3 : ∀ p : ℝ × ℂ, SmoothPosAt (updIm fun p => loopWidth p.2.re * p.2.im) p := fun p => by
    have hW : ContDiff ℝ ∞ fun p : ℝ × ℂ => loopWidth p.2.re :=
      contDiff_const.add (contDiff_const.mul ((contDiff_step _ _).comp hre))
    have hd : 0 < loopWidth p.2.re := by linarith [(loopWidth_mem p.2.re).1]
    exact smoothPosAt_updIm_of_hasDerivAt hd (hW.mul him).contDiffAt
      (by simpa using (hasDerivAt_id p.2.im).const_mul (loopWidth p.2.re))
  rw [leafChart_eq]
  exact (smoothPosAt_quarterTurn contDiff_axisProfile (deriv_axisProfile_neg _)).comp
    ((h3 _).comp ((h2 _).comp (h1 p)))

theorem injective_leafChart (b : Bool) : Function.Injective (leafChart b) := by
  rw [leafChart_eq]
  refine (injective_quarterTurn strictAnti_axisProfile.injective).comp (Function.Injective.comp
    (fun p q h => ?_) (Function.Injective.comp (fun p q h => ?_) fun p q h => ?_))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
    have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
    simp only [updIm_fst, updIm_snd_re, updIm_snd_im] at h1 h2 h3
    rw [h2] at h3
    exact prod_complex_ext h1 h2
      (mul_left_cancel₀ (by linarith [(loopWidth_mem q.2.re).1] : loopWidth q.2.re ≠ 0) h3)
  · exact Prod.ext (congrArg Prod.fst h :)
      (LeafSqueeze.injective_radialTurn _ (congrArg Prod.snd h :))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
    have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
    simp only [updRe_fst, updRe_snd_re, updRe_snd_im] at h1 h2 h3
    exact prod_complex_ext h1 (strictMono_stretch.injective h2) h3

/-- At the node the band of the leaf is that of the edge. -/
theorem leafChart_of_ge (b : Bool) {p : ℝ × ℂ} (hp : 63 / 20 ≤ p.2.re) :
    leafChart b p = stdFlip false p := by
  have h1 : loopPoint b p.2 = ((p.2.re + 1 / 20 : ℝ) : ℂ) + (p.2.im : ℂ) * Complex.I := by
    rw [loopPoint, stretch_of_ge hp, LeafSqueeze.radialTurn_eq_self]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [re_ofReal_add_ofReal_mul_I]
    linarith
  have h2 : (loopPoint b p.2).re = p.2.re + 1 / 20 := by rw [h1, re_ofReal_add_ofReal_mul_I]
  have h3 : (loopPoint b p.2).im = p.2.im := by rw [h1, im_ofReal_add_ofReal_mul_I]
  have h4 : quarterAngle (-(p.2.re + 1 / 20)) = 0 := quarterAngle_of_nonpos (by linarith)
  rw [leafChart, h2, h3, loopWidth_of_ge (by linarith), one_mul]
  refine prod_complex_ext ?_ ?_ ?_
  · simp only [quarterTurn, re_ofReal_add_ofReal_mul_I, h4]
    simp [stdFlip]
  · rw [quarterTurn_snd_re, re_ofReal_add_ofReal_mul_I, axisProfile_of_ge (by linarith)]
    simp [stdFlip]
    ring
  · rw [quarterTurn_snd_im, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, h4]
    simp [stdFlip]

/-- The leaf lies near the unit circle. -/
theorem norm_loopPoint_of_mem_stdAnnulus (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) :
    ‖loopPoint b p.2‖ = 4 / 5 + ‖p.2‖ / 5 := by
  obtain ⟨⟨-, h1, h2⟩, h3⟩ := hp
  have h4 : p.2.re ≤ 2 := by simpa [slotDir] using h2 0
  rw [loopPoint, stretch_of_le (by linarith), Complex.re_add_im, LeafSqueeze.norm_radialTurn,
    LeafSqueeze.turnRadius_eq (by linarith) h1]

/-- Its band is drawn towards the circle. -/
theorem loopPoint_of_mem_stdBand (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdBand) :
    ∃ s ∈ Icc (0 : ℝ) 1, (loopPoint b p.2).re = s * stretch p.2.re ∧
      (loopPoint b p.2).im = s * p.2.im := by
  obtain ⟨-, h1, h2, h3⟩ := hp
  have h4 : p.2.re ≤ stretch p.2.re := by
    have := step_nonneg 3 (63 / 20) p.2.re
    rw [stretch]
    linarith
  obtain ⟨h5, h6, h7⟩ := LeafSqueeze.radialTurn_outer (loopAngle b)
    (z := (stretch p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I) (by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [re_ofReal_add_ofReal_mul_I]
      linarith)
  refine ⟨_, ⟨h6, h7⟩, ?_, ?_⟩
  · rw [loopPoint, h5, Complex.re_ofReal_mul, re_ofReal_add_ofReal_mul_I]
  · rw [loopPoint, h5, Complex.im_ofReal_mul, im_ofReal_add_ofReal_mul_I]

/-- The place of the new leaf and its band in the band of the edge. -/
def leafPlace : Set (ℝ × ℂ) :=
  edgeBall '' (modelToEuclidean ⁻¹' {p | ∃ r ∈ Ioo (1 / 2 : ℝ) (3 / 2), ∃ t,
    p = hopfCircle false r t}) ∪ {q ∈ stdBand | q.2.re ≤ 89 / 40}

/-- Near the unit circle the chart runs through the first plane of the ball. -/
theorem leafChart_eq_edgeBall (b : Bool) {p : ℝ × ℂ} (hp : p.1 = 0)
    (h : ‖loopPoint b p.2‖ ≤ 3 / 2) : leafChart b p =
      edgeBall (-(loopPoint b p.2).re, ((-(loopPoint b p.2).im : ℝ) : ℂ)) := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have him := (Complex.abs_im_le_norm _).trans h
  set X := (loopPoint b p.2).re with hX
  set Y := (loopPoint b p.2).im with hY
  have hb : ∀ c : ℝ, |c| ≤ 1 → |21 / 40 * (Y * c)| ≤ 63 / 80 := fun c hc => by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 21 / 40)]
    nlinarith [abs_nonneg Y, abs_nonneg c]
  have hs := hb _ (Real.abs_sin_le_one (quarterAngle (-X)))
  have hc := hb _ (Real.abs_cos_le_one (quarterAngle (-X)))
  rw [leafChart, hp, loopWidth_of_le hre.2]
  refine prod_complex_ext ?_ ?_ ?_
  · rw [edgeBall_fst, ← capBetween_of_abs_le (a := 19 / 20) (η := 1 / 25)
      (x := (quarterTurn axisProfile _).1) (by norm_num)]
    · simp only [quarterTurn, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I,
        Complex.ofReal_re, Complex.ofReal_im]
      congr 1
      ring
    · simp only [quarterTurn, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, zero_mul,
        zero_sub, abs_neg, mul_assoc]
      exact hs.trans (by norm_num)
  · rw [edgeBall_snd_re, capBetween_of_abs_le (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩), quarterTurn_snd_re, re_ofReal_add_ofReal_mul_I,
      axisProfile_of_le hre.2]
    ring
  · rw [edgeBall_snd_im, ← capBetween_of_abs_le (a := 43 / 20) (η := 1 / 25)
      (x := (quarterTurn axisProfile _).2.im) (by norm_num)]
    · simp only [quarterTurn_snd_im, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I,
        Complex.ofReal_re, Complex.ofReal_im]
      congr 1
      ring
    · simp only [quarterTurn_snd_im, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I,
        zero_mul, add_zero, abs_neg, mul_assoc]
      exact hc.trans (by norm_num)

/-- The part near the unit circle lies in the first plane of the ball. -/
theorem exists_leafChart_eq (b : Bool) {p : ℝ × ℂ} (hp : p.1 = 0)
    (h : ‖loopPoint b p.2‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) : ∃ q, leafChart b p = edgeBall q ∧
      ∃ r ∈ Ioo (1 / 2 : ℝ) (3 / 2), ∃ t, modelToEuclidean q = hopfCircle false r t := by
  refine ⟨_, leafChart_eq_edgeBall b hp h.2.le, ‖loopPoint b p.2‖, h,
    Complex.arg (-loopPoint b p.2), ?_⟩
  have h2 := Complex.norm_mul_cos_arg (-loopPoint b p.2)
  have h3 := Complex.norm_mul_sin_arg (-loopPoint b p.2)
  rw [norm_neg] at h2 h3
  rw [modelToEuclidean_eq, hopfCircle]
  simp only [h2, h3]
  simp

theorem norm_loopPoint_mem (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) :
    ‖loopPoint b p.2‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  rw [norm_loopPoint_of_mem_stdAnnulus b hp]
  exact ⟨by linarith [norm_nonneg p.2], by linarith [hp.1.2.1]⟩

theorem two_le_stretch {p : ℝ × ℂ} (hp : p ∈ stdBand) : 2 ≤ stretch p.2.re :=
  (stretch_of_le (x := 2) (by norm_num)).symm.trans_le (strictMono_stretch.monotone hp.2.1)

theorem leafChart_mem_leafPlace (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus ∪ stdBand) :
    leafChart b p ∈ leafPlace := by
  have key : ∀ {p : ℝ × ℂ}, p.1 = 0 → ‖loopPoint b p.2‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) →
      leafChart b p ∈ leafPlace := fun h0 h => by
    obtain ⟨q, e, r, hr, t, h⟩ := exists_leafChart_eq b h0 h
    exact .inl ⟨q, ⟨r, hr, t, h⟩, e.symm⟩
  rcases hp with hp | hp
  · exact key hp.1.1 (norm_loopPoint_mem b hp)
  obtain ⟨s, hs, h1, h2⟩ := loopPoint_of_mem_stdBand b hp
  have h3 := two_le_stretch hp
  have h4 : stretch p.2.re ≤ 13 / 4 := (strictMono_stretch.monotone hp.2.2.1).trans_eq (by
    rw [stretch_of_ge (by norm_num)]
    norm_num)
  have h5 : |(loopPoint b p.2).im| ≤ s * (21 / 10) := by
    rw [h2, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left hp.2.2.2 hs.1
  rcases lt_or_ge (loopPoint b p.2).re 1 with h | h
  · refine key hp.1 ⟨?_, ?_⟩
    · have h6 : (2 : ℝ) ≤ ‖(stretch p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I‖ :=
        h3.trans ((re_ofReal_add_ofReal_mul_I _ _).symm.trans_le (Complex.re_le_norm _))
      have h7 := LeafSqueeze.strictMono_turnRadius.monotone h6
      rw [LeafSqueeze.turnRadius_eq (by norm_num) (by norm_num),
        ← LeafSqueeze.norm_radialTurn (loopAngle b)] at h7
      exact lt_of_lt_of_le (by norm_num) h7
    · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h6 : |(loopPoint b p.2).im| ≤ 21 / 20 * (loopPoint b p.2).re := by
        rw [h1]
        nlinarith [hs.1]
      have h7 := sq_le_sq' (by linarith [abs_nonneg (loopPoint b p.2).im]) h6
      rw [sq_abs] at h7
      have h8 : 0 ≤ (loopPoint b p.2).re := by rw [h1]; exact mul_nonneg hs.1 (by linarith)
      nlinarith
  · have hA : quarterAngle (-(loopPoint b p.2).re) = 0 := quarterAngle_of_nonpos (by linarith)
    have h6 : (loopPoint b p.2).re ≤ 13 / 4 := by
      rw [h1]
      nlinarith [hs.1, hs.2]
    have h7 := strictAnti_axisProfile.antitone h6
    have h8 := strictAnti_axisProfile.antitone h
    rw [axisProfile_of_ge (by norm_num)] at h7
    rw [axisProfile_of_le (t := 1) (by norm_num)] at h8
    have h9 := loopWidth_mem (loopPoint b p.2).re
    have hre : (leafChart b p).2.re = axisProfile (loopPoint b p.2).re := by
      rw [leafChart, quarterTurn_snd_re, re_ofReal_add_ofReal_mul_I]
    refine .inr ⟨⟨?_, by rw [hre]; linarith, by rw [hre]; linarith, ?_⟩, by rw [hre]; linarith⟩
    · rw [leafChart, hp.1]
      simp only [quarterTurn, re_ofReal_add_ofReal_mul_I, hA]
      simp
    · rw [leafChart, quarterTurn_snd_im, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, hA,
        hp.1, Real.cos_zero, mul_one, zero_mul, add_zero, abs_neg, abs_mul,
        abs_of_nonneg (by linarith [h9.1])]
      nlinarith [h9.1, h9.2, hs.2, abs_nonneg (loopPoint b p.2).im]

/-- The band of the leaf meets the node in its end only. -/
theorem eq_of_leafChart_le (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus ∪ stdBand)
    (h : (leafChart b p).2.re ≤ 2) : p ∈ stdBand ∧ p.2.re = 16 / 5 := by
  rw [leafChart, quarterTurn_snd_re, re_ofReal_add_ofReal_mul_I] at h
  have h1 : 13 / 4 ≤ (loopPoint b p.2).re := by
    rw [← strictAnti_axisProfile.le_iff_ge, axisProfile_of_ge (t := 13 / 4) (by norm_num)]
    linarith
  rcases hp with hp | hp
  · linarith [(Complex.re_le_norm (loopPoint b p.2)).trans_lt (norm_loopPoint_mem b hp).2]
  obtain ⟨s, hs, h2, -⟩ := loopPoint_of_mem_stdBand b hp
  refine ⟨hp, le_antisymm hp.2.2.1 ?_⟩
  rw [← strictMono_stretch.le_iff_le, stretch_of_ge (x := 16 / 5) (by norm_num)]
  nlinarith [hs.1, hs.2, two_le_stretch hp]

end FurtherTheory.ClasperFission

end
