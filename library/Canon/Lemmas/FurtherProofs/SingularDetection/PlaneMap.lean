/-
A diffeomorphism of the plane that carries a disc to the core of the square.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts
import Canon.Lemmas.FurtherProofs.SingularDetection.PlaneDiscs
import Canon.Lemmas.FurtherProofs.SingularDetection.RoundSquare

/-!
# Two discs with a hole

The square `|u|, |v| ≤ 1` lies in the plane as the part `π / 2 * u` of the angle and `-M * v` of the
logarithm of the radius.  For some `M` there is a diffeomorphism of the plane which is the identity
far out, moves a neighbourhood of `-1` to the origin by a translation, and carries the disc of
radius `1 / 2` about the origin to the core of the square, with the coordinates of the glueing near
its boundary.  So the plane without the disc and the point `-1` goes to the plane without the core
and the origin.

It is the composite of a shift of a large disc by one to the right, which comes to rest far out,
and of a diffeomorphism given by the disc theorem in a half annulus.

## Main definitions and results

* `FurtherProofs.SingularDetection.planePoint`: the square in the plane.
* `FurtherProofs.SingularDetection.exists_planeMap`: the diffeomorphism.
-/

open Set Function Metric Filter Real
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.SingularDetection

open GaugeAnalysis.KnotClosure

/-- A diffeomorphism of the plane which is the shift by one to the right on a disc about the origin
and the identity far out, and carries the half line up to `-1` onto the half line up to `0`. -/
theorem exists_shift : ∃ (R : ℝ) (t : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ),
    (∀ ξ, 0 < (fderiv ℝ t ξ).det) ∧
    (∀ ξ, R ≤ ‖ξ‖ → t ξ = ξ) ∧ (∀ ξ, ‖ξ‖ ≤ 2 → t ξ = ξ + 1) ∧
    ∀ ξ : ℂ, (∃ x : ℝ, 1 ≤ x ∧ ξ = -x) ↔ ∃ y : ℝ, 0 ≤ y ∧ t ξ = -y := by
  let ρ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hρ : ContDiff ℝ ∞ ρ := ρ.contDiff
  obtain ⟨K, hK⟩ := hρ.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport (by simp)
  set N : ℝ≥0 := 2 * (K + 1) with hN
  have hN2 : (2 : ℝ) ≤ N := by
    rw [hN]
    push_cast
    linarith [K.coe_nonneg]
  have hN0 : 0 < N := by positivity
  let u : ℂ → ℂ := fun ξ => (ρ ((N : ℝ)⁻¹ • ξ) : ℂ)
  have hu : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp (hρ.comp (contDiff_id.const_smul _))
  have huL : LipschitzWith (K / N) u := by
    refine LipschitzWith.of_dist_le_mul fun ξ η => ?_
    have h := hK.dist_le_mul ((N : ℝ)⁻¹ • ξ) ((N : ℝ)⁻¹ • η)
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg N.coe_nonneg] at h
    rw [Complex.isometry_ofReal.dist_eq]
    refine h.trans_eq ?_
    push_cast
    ring
  have hc : K / N < 1 := by
    rw [div_lt_one hN0, hN, ← NNReal.coe_lt_coe]
    push_cast
    linarith [K.coe_nonneg]
  let Φ := LipschitzPerturbation.homeomorph u huL hc
  let t : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    ⟨Φ.toEquiv, (LipschitzPerturbation.contDiff_homeomorph huL hc hu).contMDiff,
      (LipschitzPerturbation.contDiff_homeomorph_symm huL hc (by simp) hu).contMDiff⟩
  have ht : ∀ ξ, t ξ = ξ + (ρ ((N : ℝ)⁻¹ • ξ) : ℂ) := fun _ => rfl
  have hone : ∀ ξ, ‖ξ‖ ≤ 2 → t ξ = ξ + 1 := fun ξ hξ => by
    rw [ht, ρ.one_of_mem_closedBall, Complex.ofReal_one]
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg N.coe_nonneg,
      inv_mul_le_iff₀ (by positivity)]
    exact hξ.trans (hN2.trans_eq (mul_one _).symm)
  refine ⟨2 * N, t, fun ξ => LipschitzPerturbation.det_fderiv_homeomorph_pos huL hc
    (hu.differentiable (by simp)) ξ, fun ξ hξ => ?_, hone, fun ξ => ⟨?_, ?_⟩⟩
  · rw [ht, ρ.zero_of_le_dist, Complex.ofReal_zero, add_zero]
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg N.coe_nonneg,
      le_inv_mul_iff₀ (by positivity)]
    exact (mul_comm _ _).trans_le hξ
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - ρ ((N : ℝ)⁻¹ • (-x : ℂ)), sub_nonneg.2 (ρ.le_one.trans hx), ?_⟩
    rw [ht]
    push_cast
    ring
  · rintro ⟨y, hy, h⟩
    have hξ : ξ = -((y + ρ ((N : ℝ)⁻¹ • ξ) : ℝ) : ℂ) := by
      rw [ht] at h
      push_cast
      linear_combination h
    refine ⟨_, ?_, hξ⟩
    by_contra! hlt
    have hn : ‖ξ‖ ≤ 2 := by
      rw [hξ, norm_neg, Complex.norm_real, Real.norm_of_nonneg (add_nonneg hy ρ.nonneg)]
      linarith
    have h1 := (hone ξ hn).symm.trans (ht ξ)
    have h2 : ρ ((N : ℝ)⁻¹ • ξ) = 1 := by exact_mod_cast (add_left_cancel h1).symm
    linarith

/-- The point of the plane with angle `π / 2 * re z` and logarithm of the radius `-M * im z`. -/
def planePoint (M : ℝ) (z : ℂ) : ℂ := Complex.exp (-(M * z.im) + π / 2 * z.re * Complex.I)

/-- The radius of the point. -/
theorem norm_planePoint (M : ℝ) (z : ℂ) : ‖planePoint M z‖ = rexp (-(M * z.im)) := by
  rw [planePoint, Complex.norm_exp]
  simp

/-- The points with angle less than `π / 2` lie in the right half plane. -/
theorem re_planePoint_pos (M : ℝ) {z : ℂ} (hz : |z.re| < 1) : 0 < (planePoint M z).re := by
  rw [abs_lt] at hz
  rw [planePoint, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> simp <;>
    nlinarith [Real.pi_pos]

/-- The points of the strip `|re z| < 1` are distinct in the plane. -/
theorem injOn_planePoint {M : ℝ} (hM : M ≠ 0) : InjOn (planePoint M) {z | |z.re| < 1} := by
  intro z hz w hw h
  have hz : |z.re| < 1 := hz
  have hw : |w.re| < 1 := hw
  rw [abs_lt] at hz hw
  have := Real.pi_pos
  have h1 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simp; nlinarith) (by simp; nlinarith)
    (by simp; nlinarith) (by simp; nlinarith) h
  refine Complex.ext ?_ ?_
  · have := congrArg Complex.im h1
    simpa using this
  · have := congrArg Complex.re h1
    simpa [hM] using this

/-- The linear map in the exponent of `planePoint`. -/
def planeExponent (M : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.imCLM.smulRight (-M : ℂ) + Complex.reCLM.smulRight (π / 2 * Complex.I)

/-- The point is the exponential of a linear map. -/
theorem planePoint_eq (M : ℝ) (z : ℂ) : planePoint M z = Complex.exp (planeExponent M z) := by
  rw [planePoint]
  congr 1
  simp [planeExponent]
  ring

/-- The derivative of the point. -/
theorem hasFDerivAt_planePoint (M : ℝ) (z : ℂ) :
    HasFDerivAt (planePoint M) (planePoint M z • planeExponent M) z := by
  rw [show planePoint M = fun z => Complex.exp (planeExponent M z) from funext (planePoint_eq M)]
  exact (planeExponent M).hasFDerivAt.cexp

/-- The point depends smoothly on its coordinates. -/
theorem contDiff_planePoint (M : ℝ) : ContDiff ℝ ∞ (planePoint M) := by
  rw [show planePoint M = fun z => Complex.exp (planeExponent M z) from funext (planePoint_eq M)]
  exact (planeExponent M).contDiff.cexp

/-- The coordinates are positively oriented. -/
theorem det_fderiv_planePoint_pos {M : ℝ} (hM : 0 < M) (z : ℂ) :
    0 < (fderiv ℝ (planePoint M) z).det := by
  rw [(hasFDerivAt_planePoint M z).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp [planeExponent]
  have h : 0 < (planePoint M z).re ^ 2 + (planePoint M z).im ^ 2 := by
    rw [← Complex.sq_norm_sub_sq_re, add_sub_cancel, norm_planePoint]
    positivity
  have := mul_pos (mul_pos hM Real.pi_pos) h
  linarith

/-- The part of an annulus in the right half plane is connected. -/
theorem isPreconnected_halfAnnulus (a b : ℝ) :
    IsPreconnected {w : ℂ | 0 < w.re ∧ rexp a < ‖w‖ ∧ ‖w‖ < rexp b} := by
  have e : {w : ℂ | 0 < w.re ∧ rexp a < ‖w‖ ∧ ‖w‖ < rexp b} =
      Complex.exp '' (Ioo a b ×ℂ Ioo (-(π / 2)) (π / 2)) := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h0 : w ≠ 0 := fun h => by simp [h] at h1
      refine ⟨Complex.log w, ⟨?_, ?_⟩, Complex.exp_log h0⟩
      · rw [mem_preimage, Complex.log_re]
        exact ⟨(Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0)).2 h2,
          (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 h3⟩
      · rw [mem_preimage, Complex.log_im]
        exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Complex.exp_re]
        exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h2)
      · rw [Complex.norm_exp]
        exact Real.exp_lt_exp.2 h1.1
      · rw [Complex.norm_exp]
        exact Real.exp_lt_exp.2 h1.2
  rw [e]
  exact (((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected.image _
    Complex.continuous_exp.continuousOn

/-- The contraction of the plane to the disc of radius `3 / 4` takes every value in the disc of
radius `21 / 40` on the unit disc. -/
theorem exists_univBall_eq {ξ : ℂ} (hξ : ‖ξ‖ ≤ 21 / 40) :
    ∃ z ∈ closedBall (0 : ℂ) 1, OpenPartialHomeomorph.univBall (0 : ℂ) (3 / 4) z = ξ := by
  have hn := norm_nonneg ξ
  have h0 : 0 < 9 / 16 - ‖ξ‖ ^ 2 := by nlinarith
  set s := √(9 / 16 - ‖ξ‖ ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hs2 : s ^ 2 = 9 / 16 - ‖ξ‖ ^ 2 := Real.sq_sqrt h0.le
  have hz : ‖s⁻¹ • ξ‖ = ‖ξ‖ / s := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div]
  refine ⟨s⁻¹ • ξ, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, hz, div_le_one hs0]
    exact le_of_sq_le_sq (by rw [hs2]; nlinarith) hs0.le
  · have h1 : √(1 + ‖s⁻¹ • ξ‖ ^ 2) = 3 / 4 / s := by
      rw [hz, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      field_simp
      rw [hs2]
      ring
    have h2 : OpenPartialHomeomorph.univBall (0 : ℂ) (3 / 4) (s⁻¹ • ξ) =
        (3 / 4 : ℝ) • (√(1 + ‖s⁻¹ • ξ‖ ^ 2))⁻¹ • s⁻¹ • ξ := by
      rw [OpenPartialHomeomorph.univBall, dif_pos (by norm_num)]
      exact add_zero _
    rw [h2, h1, smul_smul, smul_smul, inv_div, mul_div_cancel₀ _ (by norm_num),
      mul_inv_cancel₀ hs0.ne', one_smul]

/-- **The map of the plane.**  A diffeomorphism of the plane carries the disc of radius `1 / 2` to
the core of the square, by the coordinates of the glueing near the boundary of the disc, a
neighbourhood of `-1` to the origin by a translation, and the half line up to `-1` to the half line
up to `0`, and is the identity far out. -/
theorem exists_planeMap : ∃ (M δ : ℝ) (G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ), 0 < M ∧ 0 < δ ∧
    (∀ ξ, 0 < (fderiv ℝ G ξ).det) ∧
    (∀ ξ, Real.exp M - δ ≤ ‖ξ‖ → G ξ = ξ) ∧
    (∀ ξ, ‖ξ + 1‖ ≤ Real.exp (-M) + δ → G ξ = ξ + 1) ∧
    (∀ ξ : ℂ, (∃ x : ℝ, 1 ≤ x ∧ ξ = -x) ↔ ∃ y : ℝ, 0 ≤ y ∧ G ξ = -y) ∧
    (∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 1 / 2 + δ →
      G ξ = planePoint M (squarePoint (‖ξ‖ ^ 2) (ξ / (‖ξ‖ : ℂ)))) ∧
    ∀ ξ, ‖ξ‖ ≤ 1 / 2 ↔ G ξ ∈ planePoint M '' core := by
  obtain ⟨R, t, htd, htR, ht2, hta⟩ := exists_shift
  obtain ⟨m, hm, hmR⟩ : ∃ m : ℝ, 4 ≤ m ∧ R ≤ rexp (9 / 10 * m) :=
    ⟨max 4 (10 / 9 * R), le_max_left _ _, by
      linarith [Real.add_one_le_exp (9 / 10 * max 4 (10 / 9 * R)), le_max_right 4 (10 / 9 * R)]⟩
  set a := rexp (9 / 10 * m) with ha
  have ha4 : 4 < a := by linarith [Real.add_one_le_exp (9 / 10 * m)]
  have ham : a < rexp m := Real.exp_lt_exp.2 (by linarith)
  have ha' : rexp (-(9 / 10 * m)) = a⁻¹ := Real.exp_neg _
  have ham' : rexp (-m) < a⁻¹ := by
    rw [← ha']
    exact Real.exp_lt_exp.2 (by linarith)
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) (3 / 4) with hu
  have hul : ∀ z, ‖u z‖ < 3 / 4 := fun z => by
    have := u.map_source (x := z) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_zero_iff] at this
  have hui : Injective u := fun z w h => u.injOn (by simp [u]) (by simp [u]) h
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hud : ∀ z, 0 < (fderiv ℝ u z).det :=
    FloerAnalysis.Stab.det_fderiv_univBall_pos (by norm_num)
  let S : ℂ → ℂ := fun z => squareFactor z • z
  have hS : ∀ z, ContDiffAt ℝ ∞ S (u z) := fun z =>
    (contDiffAt_squareFactor ((hul z).trans (by norm_num))).smul contDiffAt_id
  have hSl : ∀ z, ‖S (u z)‖ < 9 / 10 := fun z => norm_squareFactor_smul_lt (hul z)
  have hSre : ∀ z, |(S (u z)).re| < 1 := fun z =>
    (Complex.abs_re_le_norm _).trans_lt ((hSl z).trans (by norm_num))
  let W : Set ℂ := {w | 0 < w.re ∧ rexp (-(9 / 10 * m)) < ‖w‖ ∧ ‖w‖ < a}
  have hfd : ∀ z, 0 < (fderiv ℝ (planePoint m ∘ S ∘ u) z).det := fun z => by
    have hSd : DifferentiableAt ℝ S (u z) := (hS z).differentiableAt (by simp)
    have hu1 : DifferentiableAt ℝ u z := hus.differentiable (by simp) z
    rw [fderiv_comp z ((contDiff_planePoint m).differentiable (by simp) _) (hSd.comp z hu1),
      fderiv_comp z hSd hu1, FloerAnalysis.BP.det_comp, FloerAnalysis.BP.det_comp]
    exact mul_pos (det_fderiv_planePoint_pos (by linarith) _) (mul_pos
      (det_fderiv_smul_self_pos ((contDiffAt_squareFactor
        ((hul z).trans (by norm_num))).differentiableAt (by simp)) (squareFactor_pos _)
          (monotoneOn_squareFactor _)) (hud z))
  have hfW : ∀ z, u z + 1 ∈ W := fun z => by
    have h1 := (abs_lt.1 ((Complex.abs_re_le_norm (u z)).trans_lt (hul z))).1
    have h2 : ‖u z + 1‖ ≤ ‖u z‖ + 1 := by simpa using norm_add_le (u z) 1
    have h3 : 1 - ‖u z‖ ≤ ‖u z + 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-u z)
      rwa [norm_one, norm_neg, sub_neg_eq_add, add_comm (1 : ℂ)] at this
    have h4 : a⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    have h5 := hul z
    refine ⟨by simp; linarith, by rw [ha']; linarith, by linarith⟩
  have hfW' : ∀ z, (planePoint m ∘ S ∘ u) z ∈ W := fun z => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hSl z))
    refine ⟨re_planePoint_pos m (hSre z), ?_, ?_⟩ <;>
    · rw [comp_apply, norm_planePoint, comp_apply]
      exact Real.exp_lt_exp.2 (by nlinarith)
  obtain ⟨g, hgd, hgW, hg⟩ := exists_diffeomorph_eqOn_closedBall (W := W)
    (f := fun z => u z + 1) (f' := planePoint m ∘ S ∘ u)
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))
    (isPreconnected_halfAnnulus _ _) (hus.add contDiff_const)
    ((contDiff_planePoint m).comp (contDiff_iff_contDiffAt.2 fun z => (hS z).comp z hus.contDiffAt))
    (fun z w h => hui (add_right_cancel h))
    (fun z w h => hui (injective_smul_self squareFactor_pos monotoneOn_squareFactor
      (injOn_planePoint (by linarith : m ≠ 0) (hSre z) (hSre w) h)))
    (fun z => by rw [fderiv_add_const]; exact hud z) hfd hfW hfW'
  set δ := min (rexp m - a) (min (a⁻¹ - rexp (-m)) (1 / 40)) with hδ
  have hδ1 : δ ≤ rexp m - a := min_le_left _ _
  have hδ2 : δ ≤ a⁻¹ - rexp (-m) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 / 40 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hG : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 2 + δ → g (t ξ) = planePoint m (S ξ) := fun ξ hξ => by
    obtain ⟨z, hz, rfl⟩ := exists_univBall_eq (ξ := ξ) (by linarith)
    rw [ht2 _ (by linarith)]
    exact hg z hz
  refine ⟨m, δ, t.trans g, by linarith, hδ0, fun ξ => ?_, fun ξ hξ => ?_, fun ξ hξ => ?_,
    fun ξ => ?_, fun ξ h1 h2 => ?_, fun ξ => ⟨fun h => ?_, ?_⟩⟩
  · have h := fderiv_comp ξ (g.contMDiff.contDiff.differentiable (by simp) (t ξ))
      (t.contMDiff.contDiff.differentiable (by simp) ξ)
    rw [Diffeomorph.coe_trans, h, FloerAnalysis.BP.det_comp]
    exact mul_pos (hgd _) (htd ξ)
  · show g (t ξ) = ξ
    rw [htR ξ (by linarith)]
    exact hgW _ fun h => by linarith [h.2.2]
  · show g (t ξ) = ξ + 1
    have ha1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h1 : ‖ξ‖ ≤ ‖ξ + 1‖ + 1 := by
      simpa using norm_sub_le (ξ + 1) 1
    rw [ht2 ξ (by linarith)]
    exact hgW _ fun h => by linarith [h.2.1]
  · rw [hta ξ]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    have h1 : g (-y : ℂ) = -y := hgW _ fun h => by simpa [hy.not_gt] using h.1
    exact ⟨fun h => by rw [Diffeomorph.coe_trans, comp_apply, h, h1],
      fun h => g.injective (h.trans h1.symm)⟩
  · exact (hG ξ h2).trans (congrArg _ (squareFactor_smul_eq h1))
  · rw [← image_squareFactor_closedBall]
    exact ⟨S ξ, ⟨ξ, by simpa using h, rfl⟩, (hG ξ (by linarith)).symm⟩
  · rw [← image_squareFactor_closedBall]
    rintro ⟨_, ⟨η, hη, rfl⟩, h⟩
    rw [mem_closedBall_zero_iff] at hη
    have := (t.trans g).injective ((hG η (by linarith)).trans h)
    rwa [← this]

end FurtherProofs.SingularDetection

end
