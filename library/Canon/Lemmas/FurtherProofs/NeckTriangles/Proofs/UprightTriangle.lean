/-
The triangle between the real axis, a graph and an upright line as a conformal disc.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion
import Canon.Lemmas.FloerAnalysis.OneHandle.TorusModel
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FloerAnalysis.Stab.ModelMarked
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces
import Canon.Lemmas.FloerAnalysis.Stab.SplitChart
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.OneHandle.SummandTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.GraphPolygons

/-!
# The triangle between the axis, a graph and an upright line

A function that increases through zero at `a` and is positive up to `b` bounds with the axis and
the upright line over `b` a triangle.  It is conformally the closed disc, with the corners `a`, the
point of the graph over `b` and `b` at `-i`, `-1` and `i`.

## Main results

* `FurtherProofs.NeckTriangles.exists_uprightRegion`: the conformal map.
-/

open Set Metric Complex Filter Topology FloerAnalysis HeegaardFloer.ModelDisk

open scoped Real Manifold

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {s : ℝ → ℝ} {a b : ℝ}

/-- The abscissa of a point of the disc in the triangle over `a` and `b`. -/
def uprightAbscissa (a b : ℝ) (z : ℂ) : ℝ :=
  a + (b - a) * (1 - (HS.triangleCoord z).1 + (HS.triangleCoord z).2)

/-- The closed disc as the triangle, by the abscissa and the height over the slope of the graph. -/
def uprightParam (s : ℝ → ℝ) (a b : ℝ) (z : ℂ) : ℂ :=
  (uprightAbscissa a b z : ℂ) +
    ((dslope s a (uprightAbscissa a b z) * ((b - a) * (1 - (HS.triangleCoord z).1)) : ℝ) : ℂ) * I

/-- The coordinates of the parametrisation. -/
theorem uprightParam_re_im (s : ℝ → ℝ) (a b : ℝ) (z : ℂ) :
    (uprightParam s a b z).re = uprightAbscissa a b z ∧ (uprightParam s a b z).im =
      dslope s a (uprightAbscissa a b z) * ((b - a) * (1 - (HS.triangleCoord z).1)) := by
  simp [uprightParam]

/-- The abscissa lies over the triangle. -/
theorem uprightAbscissa_mem (hab : a < b) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    uprightAbscissa a b z ∈ Icc a b := by
  obtain ⟨h0, h1, h2⟩ := HS.triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
  rw [uprightAbscissa]
  constructor <;> nlinarith

/-- The height is the distance from the corner times the slope. -/
theorem sub_mul_dslope (ha : s a = 0) (x : ℝ) : (x - a) * dslope s a x = s x := by
  have h := sub_smul_dslope s a x
  rwa [ha, sub_zero, smul_eq_mul] at h

/-- The slope is positive over the triangle. -/
theorem dslope_pos (ha : s a = 0) (hda : 0 < deriv s a) (hpos : ∀ x ∈ Ioc a b, 0 < s x) {x : ℝ}
    (hx : x ∈ Icc a b) : 0 < dslope s a x := by
  rcases eq_or_lt_of_le hx.1 with rfl | h0
  · rwa [dslope_same]
  · have h := hpos x ⟨h0, hx.2⟩
    rw [← sub_mul_dslope ha x] at h
    exact (mul_pos_iff_of_pos_left (sub_pos.2 h0)).1 h

/-- **The triangle as a conformal disc.** -/
theorem exists_uprightRegion (hs : Differentiable ℝ s) (hab : a < b) (ha : s a = 0)
    (hda : 0 < deriv s a) (hpos : ∀ x ∈ Ioc a b, 0 < s x) :
    ∃ Φ Ψ : ℂ → ℂ, IsTriangleRegion (graphRegion s a b) {w | w.im = 0}
        {w | w.re = b ∨ w.im = s w.re} Φ Ψ ∧
      Ψ (-I) = a ∧ Ψ (-1) = b + s b * I ∧ Ψ I = b ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (Ψ z).im = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (Ψ z).re = b) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (Ψ z).im = s (Ψ z).re := by
  have hba : 0 < b - a := sub_pos.2 hab
  set e := uprightParam s a b
  have hsc : Continuous (dslope s a) := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x a with rfl | hx
    · exact continuousAt_dslope_same.2 (hs x)
    · exact (continuousAt_dslope_of_ne hx).2 (hs x).continuousAt
  have hslope := fun (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) =>
    dslope_pos ha hda hpos (uprightAbscissa_mem hab hz)
  have hX : Continuous (uprightAbscissa a b) :=
    continuous_const.add (continuous_const.mul ((continuous_const.sub
      HS.continuous_triangleCoord.fst).add HS.continuous_triangleCoord.snd))
  have hec : Continuous e := (continuous_ofReal.comp hX).add
    ((continuous_ofReal.comp ((hsc.comp hX).mul (continuous_const.mul
      (continuous_const.sub HS.continuous_triangleCoord.fst)))).mul continuous_const)
  have hei : InjOn e (closedBall 0 1) := by
    intro z hz w hw h
    refine HS.injOn_triangleCoord hz hw ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [(uprightParam_re_im s a b z).1, (uprightParam_re_im s a b w).1] at hre
    rw [(uprightParam_re_im s a b z).2, (uprightParam_re_im s a b w).2, ← hre] at him
    have hp := mul_left_cancel₀ hba.ne' (mul_left_cancel₀ (hslope z hz).ne' him)
    have hq := mul_left_cancel₀ hba.ne' (add_left_cancel hre)
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ hec.continuousOn hei
  -- the orientation at an inner point
  obtain ⟨Lt, hLt, hdt, hia, hat⟩ := HS.exists_hasFDerivAt_triangleCoord
  have hXd : HasFDerivAt (uprightAbscissa a b) ((b - a) •
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Lt + (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Lt))
        (I / 2) :=
    (((hLt.fst.const_sub 1).add hLt.snd).const_mul (b - a)).const_add a
  have hT : HasFDerivAt (fun z => (b - a) * (1 - (HS.triangleCoord z).1))
      ((b - a) • -(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Lt) (I / 2) :=
    (hLt.fst.const_sub 1).const_mul (b - a)
  set x₀ : ℝ := a + (b - a) * (7 / 8) with hx₀
  have hx0 : uprightAbscissa a b (I / 2) = x₀ := by
    rw [uprightAbscissa, hat, hx₀]
    norm_num
  have hx₀a : x₀ ≠ a := by rw [hx₀]; linarith [mul_pos hba (by norm_num : (0 : ℝ) < 7 / 8)]
  have hL := (Complex.ofRealCLM.hasFDerivAt.comp (I / 2) hXd).add
    ((Complex.ofRealCLM.hasFDerivAt.comp (I / 2) ((HasDerivAt.comp_hasFDerivAt (I / 2)
      (hx0.symm ▸ ((differentiableAt_dslope_of_ne hx₀a).2 (hs x₀)).hasDerivAt) hXd).mul
        hT)).mul_const I)
  have hpos' : 0 < signedArea (fderiv ℝ e (I / 2) 1) (fderiv ℝ e (I / 2) I) := by
    have hL' : HasFDerivAt e _ (I / 2) := hL
    rw [hL'.fderiv]
    have hs' := dslope_pos ha hda hpos (x := x₀) ⟨by rw [hx₀]; nlinarith, by rw [hx₀]; nlinarith⟩
    have e' := mul_pos (mul_pos (sq_pos_of_pos hba) hs') hdt
    simp [signedArea, hx0]
    nlinarith
  have hchart : chartAt ℂ (e (I / 2)) ∘ e = e := by
    funext z
    simp [chartAt_self_eq]
  have hπ := Real.pi_pos
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, ((e z).im = 0 → ‖z‖ = 1 ∧ 0 ≤ z.re) ∧
      ((e z).re = b → ‖z‖ = 1 ∧ z.re ≤ 0) ∧ ((e z).im = s (e z).re → ‖z‖ = 1 ∧ z.re ≤ 0) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    obtain ⟨hre, him⟩ := uprightParam_re_im s a b z
    have hs' := (hslope z hz).ne'
    refine ⟨fun h => HS.eq_of_triangleCoord_fst hz' ?_, fun h => ?_, fun h => ?_⟩
    · have := (mul_eq_zero.1 ((mul_eq_zero.1 (him.symm.trans h)).resolve_left hs')).resolve_left
        hba.ne'
      linarith
    · obtain ⟨h1, h2, -⟩ := HS.eq_of_triangleCoord_diag hz' (by
        have h' := hre.symm.trans h
        rw [uprightAbscissa] at h'
        have : (b - a) * ((HS.triangleCoord z).2 - (HS.triangleCoord z).1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left hba.ne'])
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := HS.eq_of_triangleCoord_snd hz' (by
        have h' := him.symm.trans h
        rw [hre, ← sub_mul_dslope ha, mul_comm _ (dslope s a _)] at h'
        have h'' := mul_left_cancel₀ hs' h'
        rw [uprightAbscissa] at h''
        have : (b - a) * (HS.triangleCoord z).2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hba.ne')
      exact ⟨h1, h2⟩
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive
    (A := {w : ℂ | w.im = 0}) (B := {w : ℂ | w.re = b ∨ w.im = s w.re}) hec.continuousOn hei ho hne
    hia (by rw [hchart]; exact hL.differentiableAt.hasFDerivAt) hpos' (θ₁ := π / 2) (θ₂ := π)
    (by linarith) (by linarith) (by linarith)
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
      obtain ⟨h1, h2⟩ := (hval z hz).1 hzA
      exact mem_image_of_mem _ (HS.mem_arc_of_re_nonneg h1 h2))
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, hzB⟩
      obtain ⟨h1, h2⟩ := hzB.elim (hval z hz).2.1 (hval z hz).2.2
      exact mem_image_of_mem _ (HS.mem_arc_of_re_nonpos h1 h2))
  have hs0 : ∀ x ∈ Icc a b, 0 ≤ s x := fun x hx => by
    rw [← sub_mul_dslope ha]
    exact mul_nonneg (sub_nonneg.2 hx.1) (dslope_pos ha hda hpos hx).le
  have himage : e '' closedBall 0 1 = graphRegion s a b := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun w hw => ?_
    · obtain ⟨hre, him⟩ := uprightParam_re_im s a b z
      have hX' := uprightAbscissa_mem hab hz
      obtain ⟨h0, h1, h2⟩ := HS.triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
      refine ⟨by rw [hre, uIcc_of_le hab.le]; exact hX', ?_⟩
      rw [him, hre, uIcc_of_le (hs0 _ hX'), ← sub_mul_dslope ha, mul_comm (_ - a)]
      refine ⟨mul_nonneg (hslope z hz).le (mul_nonneg hba.le (by linarith)),
        mul_le_mul_of_nonneg_left ?_ (hslope z hz).le⟩
      rw [uprightAbscissa]
      nlinarith
    · obtain ⟨hre, him⟩ := hw
      rw [uIcc_of_le hab.le] at hre
      rw [uIcc_of_le (hs0 _ hre)] at him
      have hs' := dslope_pos ha hda hpos hre
      have ht : w.im / dslope s a w.re ≤ w.re - a := by
        rw [div_le_iff₀ hs', sub_mul_dslope ha]
        exact him.2
      have ht0 := div_nonneg him.1 hs'.le
      obtain ⟨z, hz, he⟩ : ∃ z ∈ closedBall (0 : ℂ) 1, HS.triangleCoord z =
          (1 - w.im / dslope s a w.re / (b - a),
            (w.re - a - w.im / dslope s a w.re) / (b - a)) := by
        refine OneHandle.exists_triangleCoord_eq' (div_nonneg (by linarith) hba.le) ?_
          (by linarith [div_nonneg ht0 hba.le])
        rw [sub_div]
        linarith [(div_le_one hba).2 (sub_le_sub_right hre.2 a)]
      obtain ⟨hre', him'⟩ := uprightParam_re_im s a b z
      have hX' : uprightAbscissa a b z = w.re := by
        rw [uprightAbscissa, he]
        field_simp
        ring
      refine ⟨z, hz, Complex.ext (hre'.trans hX') ?_⟩
      rw [him', hX', he]
      field_simp
      ring
  have hcirc := HS.circlePoint_re_im
  refine ⟨Φ, Ψ, himage ▸ hR, ?_, ?_, ?_, fun z hz hre => ?_, fun z hz hre him => ?_,
    fun z hz hre him => ?_⟩
  · rw [v0]
    simp [e, uprightParam, uprightAbscissa, HS.triangleCoord_corners.1]
  · rw [v2, show NICE.circlePoint π = -1 by simp [NICE.circlePoint, exp_pi_mul_I]]
    have h := sub_mul_dslope ha b
    refine Complex.ext ?_ ?_
    · rw [(uprightParam_re_im s a b _).1]
      simp [uprightAbscissa, HS.triangleCoord_corners.2.2]
    · rw [(uprightParam_re_im s a b _).2]
      simp [uprightAbscissa, HS.triangleCoord_corners.2.2]
      linarith
  · rw [v1, show NICE.circlePoint (π / 2) = I by simp [NICE.circlePoint, exp_pi_div_two_mul_I]]
    simp [e, uprightParam, uprightAbscissa, HS.triangleCoord_corners.2.1]
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s0 z hz hre
    rw [← e', (uprightParam_re_im s a b _).2, HS.triangleCoord_fst_of_re_nonneg
      (NICE.norm_circlePoint t) (by rw [(hcirc t).1]; exact Real.cos_nonneg_of_mem_Icc ht)]
    ring
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s1 z hz hre him
    rw [← e', (uprightParam_re_im s a b _).1, uprightAbscissa, HS.triangleCoord_diag_of_im_nonneg
      (NICE.norm_circlePoint t)
      (by rw [(hcirc t).1]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
      (by rw [(hcirc t).2]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)]
    ring
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s2 z hz hre him
    have h0 := HS.triangleCoord_snd_of_im_nonpos (NICE.norm_circlePoint t)
      (by rw [(hcirc t).1]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
      (by rw [(hcirc t).2, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1]))
    rw [← e', (uprightParam_re_im s a b _).1, (uprightParam_re_im s a b _).2, ← sub_mul_dslope ha,
      uprightAbscissa, h0]
    ring

end FurtherProofs.NeckTriangles

end
