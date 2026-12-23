/-
The lens between the real axis and a graph as a conformal disc.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion
import Canon.Lemmas.FurtherProofs.NeckTriangles.GraphPolygons
import Canon.Lemmas.FactorizationHomology.ModelDisk

/-!
# The lens between the axis and a graph

A function that vanishes at `a` and `b` and between them has the sign of `b - a` bounds with the
axis a lens.  It is conformally the closed disc, with `a` and `b` at `-i` and `i`, the axis on the
right and the graph on the left.  A holomorphic map of the disc into such a region that keeps the
two sides and the two corners is the conformal map up to a translation of the strip.

## Main results

* `FurtherProofs.NeckTriangles.exists_lensRegion`: the conformal map.
* `FurtherProofs.NeckTriangles.exists_eq_comp_translation`: uniqueness up to translation.
-/

open Set Metric Complex Filter Topology FloerAnalysis HeegaardFloer HeegaardFloer.ModelDisk

open scoped Real Manifold

noncomputable section

namespace FurtherProofs.NeckTriangles

/-! ### The lens -/

/-- The share of the height at a point of the disc: zero on the right half of the circle, one on
the left. -/
def lensShare (z : ℂ) : ℝ := (1 - z.re / √(1 - z.im ^ 2)) / 2

/-- The abscissa of a point of the disc in the lens over `a` and `b`. -/
def lensAbscissa (a b : ℝ) (z : ℂ) : ℝ := (a + b) / 2 + z.im * ((b - a) / 2)

/-- The closed disc as the lens under the graph of `s`. -/
def lensParam (s : ℝ → ℝ) (a b : ℝ) (z : ℂ) : ℂ :=
  (lensAbscissa a b z : ℂ) + ((s (lensAbscissa a b z) * lensShare z : ℝ) : ℂ) * I

/-- The coordinates of the parametrisation. -/
theorem lensParam_re_im (s : ℝ → ℝ) (a b : ℝ) (z : ℂ) :
    (lensParam s a b z).re = lensAbscissa a b z ∧
      (lensParam s a b z).im = s (lensAbscissa a b z) * lensShare z := by
  simp [lensParam]

/-- A point of the closed disc: its height, and its abscissa against the width of the disc. -/
theorem disc_facts {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    z.im ^ 2 ≤ 1 ∧ z.re ^ 2 ≤ 1 - z.im ^ 2 := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  have h1 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz)
  constructor <;> nlinarith [sq_nonneg z.re]

/-- The share lies between zero and one. -/
theorem lensShare_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : lensShare z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, h2⟩ := disc_facts hz
  have h3 : |z.re / √(1 - z.im ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt h2) (Real.sqrt_nonneg _)
  rw [abs_le] at h3
  constructor <;> rw [lensShare] <;> linarith

/-- Where the share is zero or one inside the poles. -/
theorem lensShare_eq {z : ℂ} (hz : z.im ^ 2 < 1) : (lensShare z = 0 → ‖z‖ = 1 ∧ 0 ≤ z.re) ∧
    (lensShare z = 1 → ‖z‖ = 1 ∧ z.re ≤ 0) := by
  have hpos : 0 < √(1 - z.im ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hz)
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - z.im ^ 2 from sub_nonneg.2 hz.le)
  have hnorm : z.re ^ 2 = 1 - z.im ^ 2 → ‖z‖ = 1 := fun h => by
    have h' := Complex.sq_norm z
    rw [Complex.normSq_apply] at h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (by nlinarith)
  constructor <;> intro h <;> rw [lensShare] at h
  · have e : z.re = √(1 - z.im ^ 2) := by
      have : z.re / √(1 - z.im ^ 2) = 1 := by linarith
      rwa [div_eq_one_iff_eq hpos.ne'] at this
    exact ⟨hnorm (by rw [e, hsq]), e ▸ hpos.le⟩
  · have e : z.re = -√(1 - z.im ^ 2) := by
      have : z.re / √(1 - z.im ^ 2) = -1 := by linarith
      rw [div_eq_iff hpos.ne'] at this
      linarith
    exact ⟨hnorm (by rw [e, neg_sq, hsq]), e.trans_le (neg_nonpos.2 hpos.le)⟩

/-- On the circle the share is zero on the right and one on the left, off the poles. -/
theorem lensShare_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hz' : z.im ^ 2 < 1) :
    (0 ≤ z.re → lensShare z = 0) ∧ (z.re ≤ 0 → lensShare z = 1) := by
  have hpos : 0 < √(1 - z.im ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hz')
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at h
  have e : √(1 - z.im ^ 2) = |z.re| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  constructor <;> intro hre <;> rw [lensShare, e]
  · rw [abs_of_nonneg hre] at e ⊢
    rw [div_self (e ▸ hpos.ne')]
    norm_num
  · rw [abs_of_nonpos hre] at e ⊢
    rw [div_neg, div_self (by linarith [e ▸ hpos] : z.re ≠ 0)]
    norm_num

variable {s : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b) (ha : s a = 0) (hb : s b = 0)

include hab in
/-- The abscissa lies over the lens, and determines the height in the disc. -/
theorem lensAbscissa_mem {z : ℂ} (hz : z.im ^ 2 ≤ 1) : lensAbscissa a b z ∈ uIcc a b := by
  have h : |z.im| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
  rw [abs_le] at h
  rw [mem_uIcc, lensAbscissa]
  rcases hab.lt_or_gt with hlt | hlt
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

include ha hb in
/-- At the poles the height vanishes. -/
theorem height_eq_zero {z : ℂ} (hz : ¬ z.im ^ 2 < 1) (hz' : z.im ^ 2 ≤ 1) :
    s (lensAbscissa a b z) = 0 := by
  have h : z.im ^ 2 = 1 := le_antisymm hz' (not_lt.1 hz)
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h) with h | h
  · rw [lensAbscissa, h, show (a + b) / 2 + 1 * ((b - a) / 2) = b by ring, hb]
  · rw [lensAbscissa, h, show (a + b) / 2 + -1 * ((b - a) / 2) = a by ring, ha]

include ha hb in
/-- The height times the share is continuous on the closed disc. -/
theorem continuousOn_height (hs : Continuous s) :
    ContinuousOn (fun z => s (lensAbscissa a b z) * lensShare z) (closedBall 0 1) := by
  have hX : Continuous fun z => s (lensAbscissa a b z) :=
    hs.comp (continuous_const.add (continuous_im.mul continuous_const))
  intro z hz
  by_cases h : z.im ^ 2 < 1
  · have hd : ContinuousAt (fun w : ℂ => √(1 - w.im ^ 2)) z :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_im.pow 2))).continuousAt
    exact (hX.continuousAt.mul ((continuousAt_const.sub (continuous_re.continuousAt.div hd
      (Real.sqrt_pos.2 (sub_pos.2 h)).ne')).div_const 2)).continuousWithinAt
  · have h0 := height_eq_zero ha hb h (disc_facts hz).1
    rw [ContinuousWithinAt, h0, zero_mul]
    refine squeeze_zero_norm' (a := fun w => ‖s (lensAbscissa a b w)‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      obtain ⟨h1, h2⟩ := lensShare_mem hw
      rw [norm_mul, Real.norm_of_nonneg h1]
      exact mul_le_of_le_one_right (norm_nonneg _) h2
    · have := hX.norm.continuousWithinAt (s := closedBall 0 1) (x := z)
      rwa [ContinuousWithinAt, h0, norm_zero] at this

/-- **The lens as a conformal disc.** -/
theorem exists_lensRegion (hs : Differentiable ℝ s) (hab : a ≠ b) (ha : s a = 0) (hb : s b = 0)
    (hsign : ∀ x ∈ uIcc a b, x ≠ a → x ≠ b → 0 < (b - a) * s x) :
    ∃ Φ Ψ : ℂ → ℂ, IsTriangleRegion (graphRegion s a b) {w | w.im = 0} {w | w.im = s w.re} Φ Ψ ∧
      Ψ (-I) = a ∧ Ψ I = b ∧ (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (Ψ z).im = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (Ψ z).im = s (Ψ z).re := by
  have hπ := Real.pi_pos
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  set e := lensParam s a b
  -- inside the poles the height is not zero
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, z.im ^ 2 < 1 → s (lensAbscissa a b z) ≠ 0 := by
    intro z hz hlt h0
    have hX := lensAbscissa_mem hab (disc_facts hz).1
    refine (hsign _ hX (fun h => ?_) fun h => ?_).ne' (by rw [h0, mul_zero])
    · rw [lensAbscissa] at h
      have : (z.im + 1) * (b - a) = 0 := by linarith
      have h1 : z.im = -1 := by linarith [(mul_eq_zero.1 this).resolve_right hba]
      rw [h1] at hlt
      norm_num at hlt
    · rw [lensAbscissa] at h
      have : (z.im - 1) * (b - a) = 0 := by linarith
      have h1 : z.im = 1 := by linarith [(mul_eq_zero.1 this).resolve_right hba]
      rw [h1] at hlt
      norm_num at hlt
  have hpole : ∀ z ∈ closedBall (0 : ℂ) 1, ¬ z.im ^ 2 < 1 → ‖z‖ = 1 ∧ z.re = 0 := by
    intro z hz hlt
    obtain ⟨h1, h2⟩ := disc_facts hz
    have h3 : z.im ^ 2 = 1 := le_antisymm h1 (not_lt.1 hlt)
    have h4 : z.re = 0 := by
      rw [h3, sub_self] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    refine ⟨?_, h4⟩
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply, h4] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (by nlinarith)
  have hec : ContinuousOn e (closedBall 0 1) :=
    (continuous_ofReal.comp (continuous_const.add
      (continuous_im.mul continuous_const))).continuousOn.add
      ((continuous_ofReal.comp_continuousOn (continuousOn_height ha hb hs.continuous)).mul
        continuousOn_const)
  have hei : InjOn e (closedBall 0 1) := by
    intro z hz w hw h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [(lensParam_re_im s a b z).1, (lensParam_re_im s a b w).1] at hre
    rw [(lensParam_re_im s a b z).2, (lensParam_re_im s a b w).2, ← hre] at him
    have hi : z.im = w.im := by
      rw [lensAbscissa, lensAbscissa] at hre
      have : (z.im - w.im) * (b - a) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hba)
    refine Complex.ext ?_ hi
    by_cases hlt : z.im ^ 2 < 1
    · have h1 := mul_left_cancel₀ (hne z hz hlt) him
      rw [lensShare, lensShare, ← hi] at h1
      exact (div_left_inj' (Real.sqrt_pos.2 (sub_pos.2 hlt : 0 < 1 - z.im ^ 2)).ne').1 (by linarith)
    · rw [(hpole z hz hlt).2, (hpole w hw (hi ▸ hlt)).2]
  obtain ⟨ho, hneu⟩ := isOpen_image_ball_and_ne_univ hec hei
  -- the orientation at the centre
  set m := (a + b) / 2 with hm
  have hX : HasFDerivAt (lensAbscissa a b) (((b - a) / 2) • Complex.imCLM) 0 := by
    have h := ((Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).mul_const ((b - a) / 2)).const_add m
    exact h
  have hk : DifferentiableAt ℝ (fun z : ℂ => (√(1 - z.im ^ 2))⁻¹) 0 := by
    have him : DifferentiableAt ℝ (fun z : ℂ => z.im) 0 := Complex.imCLM.differentiableAt
    exact (((differentiableAt_const (1 : ℝ)).sub (him.pow 2)).sqrt (by simp)).inv (by simp)
  have hS : HasFDerivAt lensShare (-(1 / 2 : ℝ) • Complex.reCLM) 0 := by
    have h := ((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).mul hk.hasFDerivAt).const_sub 1
    have h' := h.const_mul (1 / 2 : ℝ)
    refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp
    · simp [lensShare, div_eq_mul_inv]
      exact mul_comm _ _
  have hX0 : lensAbscissa a b 0 = m := by simp [lensAbscissa, hm]
  have hL := (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) hX).add
    ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) ((HasDerivAt.comp_hasFDerivAt (0 : ℂ)
      (hX0.symm ▸ (hs m).hasDerivAt) hX).mul hS)).mul_const I)
  have hpos : 0 < signedArea (fderiv ℝ e 0 1) (fderiv ℝ e 0 I) := by
    have hL' : HasFDerivAt e _ 0 := hL
    rw [hL'.fderiv]
    have hsm := hsign m (by rw [mem_uIcc]; rcases hab.lt_or_gt with h | h
                            · left; constructor <;> linarith
                            · right; constructor <;> linarith)
      (fun h => hba (by linarith)) fun h => hba (by linarith)
    simp [signedArea, hX0]
    nlinarith
  have hchart : chartAt ℂ (e 0) ∘ e = e := by
    funext z
    simp [chartAt_self_eq]
  -- the sides
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, ((e z).im = 0 → ‖z‖ = 1 ∧ 0 ≤ z.re) ∧
      ((e z).im = s (e z).re → ‖z‖ = 1 ∧ z.re ≤ 0) := by
    intro z hz
    obtain ⟨hre, him⟩ := lensParam_re_im s a b z
    by_cases hlt : z.im ^ 2 < 1
    · have h0 := hne z hz hlt
      refine ⟨fun h => (lensShare_eq hlt).1 ((mul_eq_zero.1 (him.symm.trans h)).resolve_left h0),
        fun h => (lensShare_eq hlt).2 (mul_left_cancel₀ h0 ?_)⟩
      rw [← him, mul_one, ← hre]
      exact h
    · obtain ⟨h1, h2⟩ := hpole z hz hlt
      exact ⟨fun _ => ⟨h1, h2.ge⟩, fun _ => ⟨h1, h2.le⟩⟩
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → (0 ≤ z.re → (e z).im = 0) ∧
      (z.re ≤ 0 → (e z).im = s (e z).re) := by
    intro z hz
    obtain ⟨hre, him⟩ := lensParam_re_im s a b z
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    by_cases hlt : z.im ^ 2 < 1
    · obtain ⟨h1, h2⟩ := lensShare_of_norm_eq_one hz hlt
      exact ⟨fun h => by rw [him, h1 h, mul_zero], fun h => by rw [him, h2 h, mul_one, hre]⟩
    · have h0 := height_eq_zero ha hb hlt (disc_facts hzb).1
      exact ⟨fun _ => by rw [him, h0, zero_mul], fun _ => by rw [him, hre, h0, zero_mul]⟩
  obtain ⟨Φ, Ψ, hR, v0, v1, -, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive
    (A := {w : ℂ | w.im = 0}) (B := {w : ℂ | w.im = s w.re}) hec hei ho hneu
    (a := 0) (by simp) (by rw [hchart]; exact hL.differentiableAt.hasFDerivAt) hpos
    (θ₁ := π / 2) (θ₂ := π) (neg_lt_self (div_pos hπ zero_lt_two)) (half_lt_self hπ) (by linarith)
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
      obtain ⟨h1, h2⟩ := (hval z hz).1 hzA
      exact mem_image_of_mem _ (HS.mem_arc_of_re_nonneg h1 h2))
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, hzB⟩
      obtain ⟨h1, h2⟩ := (hval z hz).2 hzB
      exact mem_image_of_mem _ (HS.mem_arc_of_re_nonpos h1 h2))
  have himage : e '' closedBall 0 1 = graphRegion s a b := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun w hw => ?_
    · obtain ⟨hre, him⟩ := lensParam_re_im s a b z
      refine ⟨hre ▸ lensAbscissa_mem hab (disc_facts hz).1, ?_⟩
      obtain ⟨h1, h2⟩ := lensShare_mem hz
      rw [him, hre, mem_uIcc]
      rcases le_total 0 (s (lensAbscissa a b z)) with h | h
      · exact Or.inl ⟨mul_nonneg h h1, mul_le_of_le_one_right h h2⟩
      · exact Or.inr ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg h h1⟩
    · obtain ⟨hre, him⟩ := hw
      set v := (2 * w.re - a - b) / (b - a) with hv
      have hX' : ∀ r : ℝ, lensAbscissa a b ((r : ℂ) + (v : ℂ) * I) = w.re := fun r => by
        simp only [lensAbscissa, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
          mul_zero, add_zero, zero_add, hv]
        field_simp
        ring
      have hv1 : v ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, hv, abs_div, div_le_one (abs_pos.2 hba)]
        rw [mem_uIcc] at hre
        rcases hre with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.2 (h1.trans h2) : 0 ≤ b - a), abs_le]
          constructor <;> linarith
        · rw [abs_of_nonpos (sub_nonpos.2 (h1.trans h2) : b - a ≤ 0), abs_le]
          constructor <;> linarith
      set t := w.im / s w.re with ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by
        rw [mem_uIcc] at him
        rcases him with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_nonneg h1 (h1.trans h2), div_le_one_of_le₀ h2 (h1.trans h2)⟩
        · refine ⟨div_nonneg_of_nonpos h2 (h1.trans h2), ?_⟩
          rw [ht, ← neg_div_neg_eq]
          exact div_le_one_of_le₀ (neg_le_neg h1) (neg_nonneg.2 (h1.trans h2))
      set z : ℂ := (((1 - 2 * t) * √(1 - v ^ 2) : ℝ) : ℂ) + (v : ℂ) * I with hz
      have hzre : z.re = (1 - 2 * t) * √(1 - v ^ 2) := by simp [hz]
      have hzim : z.im = v := by simp [hz]
      have hzb : z ∈ closedBall (0 : ℂ) 1 := by
        have h := Complex.sq_norm z
        rw [Complex.normSq_apply, hzre, hzim] at h
        have h1 := Real.sq_sqrt (show 0 ≤ 1 - v ^ 2 from sub_nonneg.2 hv1)
        rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), h,
          show (1 - 2 * t) * √(1 - v ^ 2) * ((1 - 2 * t) * √(1 - v ^ 2)) + v * v =
            (1 - 2 * t) ^ 2 * √(1 - v ^ 2) ^ 2 + v ^ 2 by ring, h1]
        nlinarith [mul_nonneg (mul_nonneg ht01.1 (sub_nonneg.2 ht01.2))
          (show 0 ≤ 1 - v ^ 2 from sub_nonneg.2 hv1)]
      refine ⟨z, hzb, Complex.ext ((lensParam_re_im s a b z).1.trans (hX' _)) ?_⟩
      rw [(lensParam_re_im s a b z).2, hX']
      by_cases hlt : v ^ 2 < 1
      · have h0 := hne z hzb (by rwa [hzim])
        rw [hX'] at h0
        rw [lensShare, hzre, hzim, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne',
            ht]
        field_simp
        exact sub_sub_cancel _ _
      · have h0 := height_eq_zero ha hb (z := z) (by rwa [hzim]) (by rwa [hzim])
        rw [hX'] at h0
        rw [h0, uIcc_self] at him
        rw [h0, zero_mul, him]
  refine ⟨Φ, Ψ, himage ▸ hR, ?_, ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · rw [v0]
    refine Complex.ext ?_ ?_
    · rw [(lensParam_re_im s a b (-I)).1, lensAbscissa]
      simp
      ring
    · simp [(hcirc (-I) (by simp)).1 (by simp)]
  · rw [v1, show NICE.circlePoint (π / 2) = I by simp [NICE.circlePoint, exp_pi_div_two_mul_I]]
    refine Complex.ext ?_ ?_
    · rw [(lensParam_re_im s a b I).1, lensAbscissa]
      simp
      ring
    · simp [(hcirc I (by simp)).1 (by simp)]
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s0 z hz hre
    rw [← e']
    exact (hcirc _ (NICE.norm_circlePoint t)).1
      (by rw [(HS.circlePoint_re_im t).1]; exact Real.cos_nonneg_of_mem_Icc ht)
  · obtain ⟨t, ht, e'⟩ : ∃ t ∈ Icc (π / 2) (3 * π / 2), e (NICE.circlePoint t) = Ψ z := by
      rcases le_total 0 z.im with him | him
      · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s1 z hz hre him
        exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, e'⟩
      · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s2 z hz hre him
        exact ⟨t, ⟨(half_le_self hπ.le).trans ht.1, ht.2⟩, e'⟩
    rw [← e']
    exact (hcirc _ (NICE.norm_circlePoint t)).2
      (by rw [(HS.circlePoint_re_im t).1]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))

/-! ### Uniqueness -/

/-- **A map of the disc into a region that keeps its two sides and two corners** is the conformal
map up to a translation of the strip. -/
theorem exists_eq_comp_translation {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {K A B : Set S} {Φ : S → ℂ} {Ψ : ℂ → S} (hR : IsTriangleRegion K A B Φ Ψ)
    {g : ℂ → S} (hgc : ContinuousOn g (closedBall 0 1)) (hgK : MapsTo g (closedBall 0 1) K)
    (hgd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → g z ∈ A) (hB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → g z ∈ B)
    (hm : g (-I) = Ψ (-I)) (hp : g I = Ψ I) :
    ∃ c : ℝ, |c| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z = Ψ (diskTranslationFun c z) := by
  have hcm : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hcp : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have fm : Φ (g (-I)) = -I := by rw [hm, hR.right_inv _ hcm]
  have fp : Φ (g I) = I := by rw [hp, hR.right_inv _ hcp]
  have hopen : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ interior K := by
    rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hgd with
      ⟨a, ha⟩ | ho
    · have h := EqOn.of_subset_closure (g := fun _ => a) ha hgc continuousOn_const
        ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
      rw [show g (-I) = a from h hcm] at fm
      rw [show g I = a from h hcp, fm] at fp
      have := congrArg Complex.im fp
      norm_num at this
    · exact fun w hw => interior_maximal
        (by rintro _ ⟨v, hv, rfl⟩; exact hgK (ball_subset_closedBall hv))
        (ho _ Subset.rfl isOpen_ball) (mem_image_of_mem _ hw)
  have hright := fun (w : ℂ) (hw : ‖w‖ = 1) (hre : 0 ≤ w.re) =>
    hR.side_right _ (hgK (mem_closedBall_zero_iff.2 hw.le)) (hA w hw hre)
  have hleft := fun (w : ℂ) (hw : ‖w‖ = 1) (hre : w.re ≤ 0) =>
    hR.side_left _ (hgK (mem_closedBall_zero_iff.2 hw.le)) (hB w hw hre)
  have h1 : ∀ w : ℂ, ‖w‖ = 1 → ‖Φ (g w)‖ = 1 := fun w hw =>
    (le_total 0 w.re).elim (fun h => (hright w hw h).1) fun h => (hleft w hw h).1
  have hc : ContinuousOn (fun w => Φ (g w)) (closedBall 0 1) := hR.continuousOn.comp hgc hgK
  obtain ⟨a, c₀, ha, -, hfac⟩ := (hasWinding_one_of_two_arcs (hc.mono sphere_subset_closedBall) h1
    (fun w hw hre => (hright w hw hre).2) (fun w hw hre => (hleft w hw hre).2) fm
    fp).exists_eq_blaschke hc (fun w hw => (mdifferentiableAt_iff_differentiableAt.1
      ((hR.mdifferentiable _ (hopen w hw)).comp w (hgd w hw))).differentiableWithinAt) h1
  obtain ⟨c, hc1, hτ⟩ := exists_eq_diskTranslationFun ha ((hfac I hcp).symm.trans fp)
    ((hfac (-I) hcm).symm.trans fm)
  refine ⟨c, hc1, fun z hz => ?_⟩
  rw [← hτ z, ← hfac z hz, hR.left_inv _ (hgK hz)]

end FurtherProofs.NeckTriangles

end
