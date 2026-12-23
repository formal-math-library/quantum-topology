/-
A slide of one circle of an unlink over another.
-/
import Canon.Kirby.BandSum
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.KirbyMove.SlideDisc
import Canon.Lemmas.Kirby.BandSumChart
import Canon.Lemmas.Kirby.CircleBandSum
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.GordonLitherland.EdgeTube
import Canon.Lemmas.Knot.LinkOfKnots
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The slide of a round circle over another

`HandleCalculus.SlideWitness.circles` are three circles of the plane seen in the 3-sphere: of
radius `1/2` round `(10, 0, 0)`, of radius `1` round `(0, 0, 0)` and of radius `3/4` round
`(3, 0, 0)`, numbered `0`, `1` and `2`. A tube round the last has the circle of radius `1` round
`(3, 0, 0)` as parallel; the band of half-width `π/3` joins it to the middle one, and
`HandleCalculus.SlideWitness.slid` has the middle one replaced by the boundary of
`HandleCalculus.SlideDisc.disc`, a band sum along this band. The circle `0` is far away.
-/

open scoped Manifold ContDiff
open Metric Real Kirby

noncomputable section

namespace HandleCalculus.SlideWitness

/-- The centres. -/
def centre : Fin 3 → ℝ := ![10, 0, 3]

/-- The radii. -/
def radius : Fin 3 → ℝ := ![1 / 2, 1, 3 / 4]

/-- The point at the angle `t` and distance `ρ` from `(c, 0, 0)`, lifted to height `h`. -/
def polarPoint (c ρ t h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c + ρ * cos t, ρ * sin t, h]

/-- The circles as curves. -/
def coreCurve (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarPoint (centre i) (radius i) t 0

/-- The disc bundle round the circles. -/
def bundle (i : Fin 3) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  polarPoint (centre i) (radius i + p.2.re / 4) p.1 (p.2.im / 4)

theorem abs_re_lt {z : ℂ} (hz : ‖z‖ < √2) : |z.re| < 3 / 2 := by
  have h2 : √2 ≤ 3 / 2 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith [Complex.abs_re_le_norm z]

theorem radial_pos (i : Fin 3) {z : ℂ} (hz : ‖z‖ < √2) :
    0 < radius i + z.re / 4 ∧ radius i + z.re / 4 < 3 / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_re_lt hz)
  fin_cases i <;> simp [radius] <;> constructor <;> linarith

theorem contDiff_bundle (i : Fin 3) : ContDiff ℝ ∞ (bundle i) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.add ((contDiff_const.add
      ((Complex.reCLM.contDiff.comp contDiff_snd).div_const 4)).mul (contDiff_cos.comp contDiff_fst))
  · exact (contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_snd).div_const 4)).mul
      (contDiff_sin.comp contDiff_fst)
  · exact (Complex.imCLM.contDiff.comp contDiff_snd).div_const 4

theorem bundle_periodic (i : Fin 3) (t : ℝ) (z : ℂ) :
    bundle i (t + 2 * π, z) = bundle i (t, z) := by
  simp only [bundle, polarPoint, cos_add_two_pi, sin_add_two_pi]

theorem bundle_zero (i : Fin 3) (t : ℝ) : bundle i (t, 0) = coreCurve i t := by
  simp [bundle, coreCurve]

theorem exists_int_of_cos_sin {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  refine Knot.xyCircle_injective (c := 0) ?_
  ext i
  fin_cases i <;> simp [Knot.xyCircle, hc, hs]

theorem bundle_injective (i j : Fin 3) (s t : ℝ) (z z' : ℂ) (hz : ‖z‖ < √2) (hz' : ‖z'‖ < √2)
    (h : bundle i (s, z) = bundle j (t, z')) :
    i = j ∧ z = z' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 : centre i + (radius i + z.re / 4) * cos s = centre j + (radius j + z'.re / 4) * cos t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (radius i + z.re / 4) * sin s = (radius j + z'.re / 4) * sin t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : z.im / 4 = z'.im / 4 := congrFun (congrArg WithLp.ofLp h) 2
  have hij : i = j := by
    obtain ⟨a1, a2⟩ := radial_pos i hz
    obtain ⟨b1, b2⟩ := radial_pos j hz'
    have := neg_one_le_cos s
    have := cos_le_one s
    have := neg_one_le_cos t
    have := cos_le_one t
    fin_cases i <;> fin_cases j <;> simp [centre, radius] at h0 a1 a2 b1 b2 ⊢ <;> nlinarith
  subst hij
  set ρ := radius i + z.re / 4
  set ρ' := radius i + z'.re / 4
  have hρ : ρ = ρ' := by
    have hc : ρ * cos s = ρ' * cos t := by linarith
    refine (sq_eq_sq₀ (radial_pos i hz).1.le (radial_pos i hz').1.le).1 ?_
    calc ρ ^ 2 = (ρ * cos s) ^ 2 + (ρ * sin s) ^ 2 := by
          linear_combination -ρ ^ 2 * sin_sq_add_cos_sq s
      _ = _ := by
          rw [hc, h1]
          linear_combination ρ' ^ 2 * sin_sq_add_cos_sq t
  refine ⟨rfl, Complex.ext (by simp only [ρ, ρ'] at hρ; linarith) (by linarith), ?_⟩
  rw [← hρ] at h0 h1
  exact exists_int_of_cos_sin (mul_left_cancel₀ (radial_pos i hz).1.ne' (add_left_cancel h0))
    (mul_left_cancel₀ (radial_pos i hz).1.ne' h1)

theorem bundle_invertible (i : Fin 3) (t : ℝ) (z : ℂ) (hz : ‖z‖ < √2) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (bundle i) (t, z) := by
  have hinj : Function.Injective (fderiv ℝ (bundle i) (t, z)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hd : HasFDerivAt (bundle i) (fderiv ℝ (bundle i) (t, z)) (t, z) :=
      ((contDiff_bundle i).differentiable (by simp) _).hasFDerivAt
    have hl : HasDerivAt (fun u : ℝ => ((t, z) : ℝ × ℂ) + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((t, z) : ℝ × ℂ)
    have hline : HasDerivAt (fun u : ℝ => bundle i ((t, z) + u • v)) 0 0 := by
      have := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      rwa [hv] at this
    have hc := Knot.hasDerivAt_euclidean_iff.1 hline
    have ht : HasDerivAt (fun u : ℝ => t + u * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t
    have hr : HasDerivAt (fun u : ℝ => radius i + (z.re + u * v.2.re) / 4) (v.2.re / 4) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add z.re).div_const
        4).const_add (radius i)
    have e0 := ((hc 0).congr_of_eventuallyEq (.of_eq (funext fun u => by
      simp [bundle, polarPoint]))).unique ((hr.mul ht.cos).const_add (centre i))
    have e1 := ((hc 1).congr_of_eventuallyEq (.of_eq (funext fun u => by
      simp [bundle, polarPoint]))).unique (hr.mul ht.sin)
    have e2 := ((hc 2).congr_of_eventuallyEq (.of_eq (funext fun u => by
      simp [bundle, polarPoint]))).unique
      ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add z.im).div_const 4)
    simp at e0 e1 e2
    set ρ := radius i + z.re / 4
    have hre : v.2.re / 4 = 0 := by
      linear_combination -cos t * e0 - sin t * e1 - (v.2.re / 4) * sin_sq_add_cos_sq t
    have hv1 : ρ * v.1 = 0 := by
      linear_combination sin t * e0 - cos t * e1 - (ρ * v.1) * sin_sq_add_cos_sq t
    exact Prod.ext ((mul_eq_zero.1 hv1).resolve_left (radial_pos i hz).1.ne')
      (Complex.ext (by simpa using hre) (show v.2.im = 0 by linarith))
  have hf : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  exact ⟨((fderiv ℝ (bundle i) (t, z) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).linearEquivOfInjective
    hinj hf).toContinuousLinearEquiv, rfl⟩

/-- The two circles in space. -/
def circles3 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Knot.Link.ofContDiff coreCurve
    (fun i => by
      have : coreCurve i = fun t => bundle i (t, 0) := funext fun t => (bundle_zero i t).symm
      rw [this]
      exact (contDiff_bundle i).comp (contDiff_id.prodMk contDiff_const))
    (fun i t => by simp only [coreCurve, polarPoint, cos_add_two_pi, sin_add_two_pi])
    (fun i t => by
      intro h
      have h' : HasDerivAt (fun u => coreCurve i u 1) (radius i * cos t) t :=
        (hasDerivAt_sin t).const_mul _
      have h'' : HasDerivAt (fun u => coreCurve i u 0) (radius i * -sin t) t :=
        ((hasDerivAt_cos t).const_mul _).const_add _
      have hd : DifferentiableAt ℝ (coreCurve i) t := by
        have : coreCurve i = fun t => bundle i (t, 0) := funext fun t => (bundle_zero i t).symm
        rw [this]
        exact ((contDiff_bundle i).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) t
      have hz := Knot.hasDerivAt_euclidean_iff.1 (h ▸ hd.hasDerivAt)
      have hne : radius i ≠ 0 := by fin_cases i <;> simp [radius]
      have hs := mul_left_cancel₀ hne ((h''.unique (hz 0)).trans (mul_zero (radius i)).symm)
      have hc := mul_left_cancel₀ hne ((h'.unique (hz 1)).trans (mul_zero (radius i)).symm)
      nlinarith [sin_sq_add_cos_sq t])
    (fun i j s t h => by
      rw [← bundle_zero, ← bundle_zero] at h
      obtain ⟨h1, -, h3⟩ := bundle_injective i j s t 0 0 (by simp) (by simp) h
      exact ⟨h1, h3⟩)

/-- The two circles in the sphere. -/
def circles : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 := circles3.toSphere

/-- The tube in space. -/
def tube3 : Knot.Tube circles3 :=
  Knot.Tube.ofThin circles3 bundle contDiff_bundle bundle_periodic bundle_zero
    (ε := √2) (by positivity) bundle_invertible bundle_injective

/-- The tube in the sphere. -/
def tube : Knot.Tube circles := tube3.toSphere

theorem tube3_parallel (t : ℝ) : tube3 2 (t, 1) = Knot.xyCircle 3 t := by
  show bundle 2 (t, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) 1) = _
  rw [Knot.GordonLitherland.univBall_apply_one (by positivity)]
  ext j
  fin_cases j <;> simp [bundle, polarPoint, Knot.xyCircle, centre, radius] <;> norm_num

theorem parallel_apply (t : ℝ) : tube 2 (t, 1) = Knot.stereoInv (Knot.xyCircle 3 t) :=
  congrArg Knot.stereoInv (tube3_parallel t)

/-- The flat discs of the two circles. -/
def flatCap (i : Fin 3) (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv !₂[centre i + radius i * w.re, radius i * w.im, 0]

theorem isSpanningDisc_flatCap (i : Fin 3) : IsSpanningDisc circles i (flatCap i) := by
  have hc : ContDiff ℝ ∞
      fun w : ℂ => (!₂[centre i + radius i * w.re, radius i * w.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
    · exact contDiff_const.mul Complex.imCLM.contDiff
    · exact contDiff_const
  have hne : radius i ≠ 0 := by fin_cases i <;> simp [radius]
  have hi : Function.Injective
      fun w : ℂ => (!₂[centre i + radius i * w.re, radius i * w.im, 0] : EuclideanSpace ℝ (Fin 3)) :=
    fun v w h => by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      have h1 := congrFun (congrArg WithLp.ofLp h) 1
      simp [hne] at h0 h1
      exact Complex.ext h0 h1
  refine ⟨Knot.contMDiff_stereoInv.comp hc.contMDiff, (Knot.stereoInv_injective.comp hi).injOn,
    fun w _ => ?_, fun t => ?_⟩
  · unfold flatCap
    rw [show (fun w : ℂ => Knot.stereoInv !₂[centre i + radius i * w.re, radius i * w.im, 0]) =
      Knot.stereoInv ∘ _ from rfl,
      mfderiv_comp w (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp))]
    refine (Knot.mfderiv_stereoInv_injective _).comp ?_
    rw [mfderiv_eq_fderiv]
    change Function.Injective (fderiv ℝ
      (fun w : ℂ => (!₂[centre i + radius i * w.re, radius i * w.im, 0] : EuclideanSpace ℝ (Fin 3))) w)
    rw [injective_iff_map_eq_zero]
    intro (v : ℂ) hv
    have hl : HasDerivAt (fun u : ℝ => w + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have := (hc.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    rw [hv] at this
    have hz := Knot.hasDerivAt_euclidean_iff.1 this
    have e0 := ((hz 0).congr_of_eventuallyEq (.of_eq (funext fun u => by simp))).unique
      (((((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add w.re).const_mul (radius i)).const_add
        (centre i))
    have e1 := ((hz 1).congr_of_eventuallyEq (.of_eq (funext fun u => by simp))).unique
      ((((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add w.im).const_mul (radius i))
    simp [hne] at e0 e1
    exact Complex.ext e0 e1
  · refine congrArg Knot.stereoInv ?_
    show _ = coreCurve i t
    ext j
    fin_cases j <;>
      simp [coreCurve, polarPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem flatCap_sq {i : Fin 3} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    (radius i * w.re) ^ 2 + (radius i * w.im) ^ 2 ≤ radius i ^ 2 := by
  have h := mem_closedBall_zero_iff.1 hw
  have h2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  nlinarith [sq_nonneg (radius i)]

theorem isSpanningDiscFamily_circles (s : Set (Fin 3)) :
    IsSpanningDiscFamily circles s flatCap := by
  refine ⟨fun i _ => isSpanningDisc_flatCap i, fun i _ j _ hij => Set.disjoint_left.2 ?_⟩
  rintro x ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
  have h0 := congrFun (congrArg WithLp.ofLp (Knot.stereoInv_injective e)) 0
  have a := flatCap_sq (i := i) hv
  have b := flatCap_sq (i := j) hw
  fin_cases i <;> fin_cases j <;> simp [centre, radius] at h0 a b hij ⊢ <;>
    nlinarith [sq_nonneg (v.re + w.re), sq_nonneg (v.re - w.re), sq_nonneg v.im, sq_nonneg w.im,
      sq_nonneg (v.re - 1), sq_nonneg (v.re + 1), sq_nonneg (w.re - 1), sq_nonneg (w.re + 1)]

/-- The band. -/
def band : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv ∘ CircleBand.band (π / 3)

theorem band_coords {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    1 ≤ (CircleBand.band (π / 3) p 0 - 3) ^ 2 + CircleBand.band (π / 3) p 1 ^ 2 ∧
      (p.1 ≠ 0 → 1 < CircleBand.band (π / 3) p 0 ^ 2 + CircleBand.band (π / 3) p 1 ^ 2) := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h0 h0' h1 h1'
  rw [CircleBand.band_apply_zero, CircleBand.band_apply_one]
  set φ := π / 3 * (2 * p.2 - 1) with hφ
  have hb : |φ| ≤ π / 3 := by
    rw [hφ, abs_le]
    constructor <;> nlinarith [pi_pos]
  have hc : 1 / 2 ≤ cos φ := by
    rw [← cos_abs φ, ← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hb
  have := cos_le_one φ
  have hs := sin_sq_add_cos_sq φ
  refine ⟨?_, fun hne => ?_⟩
  · have : cos φ ≤ 3 - (cos φ + p.1 * (3 - 2 * cos φ)) := by nlinarith
    nlinarith
  · have hp1 : 0 < p.1 * (3 - 2 * cos φ) := mul_pos (lt_of_le_of_ne h0 (Ne.symm hne)) (by linarith)
    nlinarith

theorem band_zero_le {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    CircleBand.band (π / 3) p 0 ≤ 3 := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h0 h0' h1 h1'
  rw [CircleBand.band_apply_zero]
  have hb : |π / 3 * (2 * p.2 - 1)| ≤ π / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [pi_pos]
  have := cos_nonneg_of_mem_Icc (abs_le.1 hb)
  have := cos_le_one (π / 3 * (2 * p.2 - 1))
  nlinarith

theorem tube_openTorus {t : ℝ} {w : ℂ} (hw : ‖w‖ < 1) {x : EuclideanSpace ℝ (Fin 3)}
    (h : tube 2 (t, w) = Knot.stereoInv x) : (x 0 - 3) ^ 2 + x 1 ^ 2 < 1 := by
  have hv := Kirby.norm_univBall_sqrt_two_lt_one hw
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w
  have e : x = bundle 2 (t, v) := (Knot.stereoInv_injective h).symm
  obtain ⟨a, b⟩ := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm v) hv)
  rw [e]
  simp [bundle, polarPoint, centre, radius]
  have hq : (3 / 4 + v.re / 4) ^ 2 < 1 := by nlinarith
  linear_combination hq + (3 / 4 + v.re / 4) ^ 2 * sin_sq_add_cos_sq t

/-- A knot from a disc: the boundary of an embedded disc, run round once. -/
def boundaryKnot (d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d) (hi : Set.InjOn d (closedBall 0 1))
    (hm : ∀ w ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w)) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  isManifold := inferInstance
  t2Space := inferInstance
  toFun _ t := d (Complex.exp (t * Complex.I))
  contMDiff' _ := hd.comp (Complex.contDiff_exp.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff
  periodic' _ t := congrArg d (by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  mfderiv_ne_zero' _ t h := by
    have hc : HasDerivAt (fun u : ℝ => Complex.exp (u * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
    have hmem : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    rw [show (fun u : ℝ => d (Complex.exp (u * Complex.I))) = d ∘ _ from rfl,
      mfderiv_comp t (hd.mdifferentiableAt (by simp))
        hc.differentiableAt.mdifferentiableAt] at h
    have h1 := DFunLike.congr_fun h (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h1
    have e : fderiv ℝ (fun u : ℝ => Complex.exp (u * Complex.I)) t (1 : ℝ) =
        Complex.exp (t * Complex.I) * Complex.I := by
      rw [fderiv_apply_one_eq_deriv, hc.deriv]
    have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d (Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) = 0 := by rw [← e]; exact h1
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
      (hm _ hmem (h2.trans (map_zero _).symm))
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, exists_int_of_cos_sin ?_ ?_⟩
    all_goals
      have e := hi (by simp [Complex.norm_exp_ofReal_mul_I])
        (by simp [Complex.norm_exp_ofReal_mul_I]) h
    · simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re e
    · simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im e

/-- The disc of the band sum in the sphere. -/
def sumDisc : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv ∘ SlideDisc.disc

theorem contMDiff_sumDisc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ sumDisc :=
  Knot.contMDiff_stereoInv.comp SlideDisc.contDiff_disc.contMDiff

theorem injective_sumDisc : Function.Injective sumDisc :=
  Knot.stereoInv_injective.comp SlideDisc.disc_injective

theorem mfderiv_sumDisc_injective (w : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) sumDisc w) := by
  rw [sumDisc, mfderiv_comp w (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    (SlideDisc.contDiff_disc.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact (Knot.mfderiv_stereoInv_injective _).comp (SlideDisc.fderiv_disc_injective w)

/-- The band sum knot. -/
def sumKnot : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  boundaryKnot sumDisc contMDiff_sumDisc injective_sumDisc.injOn
    fun w _ => mfderiv_sumDisc_injective w

theorem sumKnot_apply (t : ℝ) : sumKnot 0 t = sumDisc (Complex.exp (t * Complex.I)) := rfl

/-- The disc of the band sum stays off the flat disc of the second circle. -/
theorem sumDisc_ne_flatCap (v : ℂ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    sumDisc v ≠ flatCap 2 w := by
  intro e
  have e' : SlideDisc.disc v = _ := Knot.stereoInv_injective e
  have h0 : SlideDisc.absc v.re = 3 + 3 / 4 * w.re := by
    simpa [centre, radius, SlideDisc.disc] using congrFun (congrArg WithLp.ofLp e') 0
  have h1 : v.im * √(SlideDisc.stretch v.re) = 3 / 4 * w.im := by
    simpa [radius, SlideDisc.disc] using congrFun (congrArg WithLp.ofLp e') 1
  have h2 : SlideDisc.lift v.re * (1 - v.re ^ 2 - v.im ^ 2) = 0 := by
    simpa [SlideDisc.disc] using congrFun (congrArg WithLp.ofLp e') 2
  have hq := flatCap_sq (i := 2) hw
  simp [radius] at hq
  have hx : 1 / 8 ≤ v.re := by
    by_contra hx
    have : SlideDisc.lift v.re ≤ 1 := smoothTransition.le_one _
    have : -1 ≤ w.re := by nlinarith
    unfold SlideDisc.absc at h0
    linarith
  rw [SlideDisc.lift_right hx, one_mul] at h2
  have hu : v.re ^ 2 + v.im ^ 2 = 1 := by linarith
  rcases le_or_gt (1 / 4) v.re with h | h
  · have h3 := (SlideDisc.boundary_right hu h).2
    rw [h1, h0] at h3
    nlinarith
  · have h3 := (SlideDisc.boundary_middle hu (abs_lt.2 ⟨by linarith, h⟩)).2.2.2.2
    rw [h1, h0] at h3
    nlinarith

/-- The disc of the band sum stays off the far disc. -/
theorem sumDisc_ne_flatCap_zero {v w : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) : sumDisc v ≠ flatCap 0 w := by
  intro e
  have h0 : SlideDisc.absc v.re = 10 + 1 / 2 * w.re := by
    simpa [centre, radius, SlideDisc.disc] using
      congrFun (congrArg WithLp.ofLp (Knot.stereoInv_injective e)) 0
  have : SlideDisc.lift v.re ≤ 1 := smoothTransition.le_one _
  have := (le_abs_self v.re).trans
    ((Complex.abs_re_le_norm v).trans (mem_closedBall_zero_iff.1 hv))
  have := (neg_le_abs w.re).trans
    ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
  unfold SlideDisc.absc at h0
  linarith

/-- The circles after the slide. -/
def slid : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  Knot.Link.ofKnots ![circles.component 0, sumKnot, circles.component 2] (by
    have h : ∀ k : Fin 3, k ≠ 1 → Disjoint sumKnot.carrier (circles.component k).carrier := by
      intro k hk
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hx'
      rw [Subsingleton.elim i 0, sumKnot_apply] at hs
      have hw : Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      have e := hs.symm.trans ((isSpanningDisc_flatCap k).2.2.2 s).symm
      fin_cases k
      · exact sumDisc_ne_flatCap_zero (by simp [Complex.norm_exp_ofReal_mul_I]) hw e
      · exact hk rfl
      · exact sumDisc_ne_flatCap _ hw e
    have h02 : Disjoint (circles.component 0).carrier (circles.component 2).carrier := by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hx'
      exact absurd (show (2 : Fin 3) = 0 from (circles.injective hs).1) (by decide)
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact (h 0 (by decide)).symm
    · exact h02
    · exact h 0 (by decide)
    · exact absurd rfl hab
    · exact h 2 (by decide)
    · exact h02.symm
    · exact (h 2 (by decide)).symm
    · exact absurd rfl hab)

theorem slid_one (t : ℝ) : slid 1 t = sumDisc (Complex.exp (t * Complex.I)) := rfl

theorem slid_of_ne {k : Fin 3} (hk : k ≠ 1) : slid k = circles k := by
  fin_cases k
  · rfl
  · exact absurd rfl hk
  · rfl

/-- The discs of the circles after the slide. -/
def slidCap : Fin 3 → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ![flatCap 0, sumDisc, flatCap 2]

theorem isSpanningDiscFamily_slid (s : Set (Fin 3)) : IsSpanningDiscFamily slid s slidCap := by
  refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_⟩
  · fin_cases i
    · exact isSpanningDisc_flatCap 0
    · exact ⟨contMDiff_sumDisc, injective_sumDisc.injOn, fun w _ => mfderiv_sumDisc_injective w,
        fun t => rfl⟩
    · exact isSpanningDisc_flatCap 2
  · have h2 : Disjoint (sumDisc '' closedBall 0 1) (flatCap 2 '' closedBall 0 1) := by
      rw [Set.disjoint_left]
      rintro x ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
      exact sumDisc_ne_flatCap v hw e.symm
    have h0 : Disjoint (sumDisc '' closedBall 0 1) (flatCap 0 '' closedBall 0 1) := by
      rw [Set.disjoint_left]
      rintro x ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
      exact sumDisc_ne_flatCap_zero hv hw e.symm
    have h02 := (isSpanningDiscFamily_circles Set.univ).2 0 trivial 2 trivial (by decide)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h0.symm
    · exact h02
    · exact h0
    · exact absurd rfl hij
    · exact h2
    · exact h02.symm
    · exact h2.symm
    · exact absurd rfl hij

/-- The circles with the dots of `s`. -/
def start (s : Set (Fin 3)) : KirbyDiagram :=
  ⟨3, ⟨circles, fun _ => 0⟩, s, fun _ _ => rfl, flatCap, isSpanningDiscFamily_circles s⟩

/-- The slid circles with the dots of `s`. -/
def finish (s : Set (Fin 3)) : KirbyDiagram :=
  ⟨3, ⟨slid, fun _ => 0⟩, s, fun _ _ => rfl, slidCap, isSpanningDiscFamily_slid s⟩

/-- The index of the middle and of the last circle. -/
def lastTwo : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩

/-- The middle circle with a dot and the last one with framing `0`, which lie apart. -/
def splitPair : KirbyDiagram where
  numComponents := 2
  link := ⟨circles.sublink lastTwo, fun _ => 0⟩
  dotted := {(0 : Fin 2)}
  framing_dotted := fun _ _ => rfl
  exists_discs := ⟨fun _ => flatCap 1, fun i (hi : i = 0) => hi ▸ isSpanningDisc_flatCap 1,
    fun i (hi : i = 0) j (hj : j = 0) hne => absurd (hi.trans hj.symm) hne⟩

/-- The flat disc of the dotted circle misses the framed one. -/
theorem splitPair_miss (t : ℝ) :
    circles.sublink lastTwo 1 t ∉ flatCap 1 '' closedBall 0 1 := by
  rintro ⟨w, hw, e⟩
  refine Set.disjoint_left.1 ((isSpanningDiscFamily_circles Set.univ).2 1 trivial 2 trivial
    (by decide)) ⟨w, hw, rfl⟩ ?_
  exact ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I],
    ((isSpanningDisc_flatCap 2).2.2.2 t).trans e.symm⟩

theorem band_eq_of {x y : ℝ} (h1 : 1 / 2 < x) (h2 : x < 5 / 2) (hy : y ^ 2 ≤ 3 / 4)
    (ho : 1 ≤ x ^ 2 + y ^ 2) (ho' : 1 ≤ (x - 3) ^ 2 + y ^ 2) :
    ∃ p ∈ Set.Icc (0 : ℝ × ℝ) 1, CircleBand.band (π / 3) p = !₂[x, y, 0] := by
  set φ := arcsin y with hφ
  obtain ⟨y1, y2⟩ : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hs : sin φ = y := sin_arcsin y1 y2
  have hc0 : 1 / 2 ≤ cos φ := by
    rw [hφ, cos_arcsin, le_sqrt (by norm_num) (by nlinarith)]
    nlinarith
  have hc1 := cos_le_one φ
  have hsq := sin_sq_add_cos_sq φ
  rw [hs] at hsq
  have hb : |φ| ≤ π / 3 := by
    by_contra hh
    have h' : cos |φ| < cos (π / 3) := cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (abs_le.2 ⟨by linarith [neg_pi_div_two_le_arcsin y, pi_pos],
        by linarith [arcsin_le_pi_div_two y, pi_pos]⟩) (not_le.1 hh)
    rw [cos_abs, cos_pi_div_three] at h'
    linarith
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hl : cos φ ≤ x := by nlinarith
  have hr : cos φ ≤ 3 - x := by nlinarith
  refine ⟨((x - cos φ) / (3 - 2 * cos φ), (φ / (π / 3) + 1) / 2), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · exact div_nonneg (by linarith) (by linarith)
  · show (0 : ℝ) ≤ (φ / (π / 3) + 1) / 2
    have : -1 ≤ φ / (π / 3) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · show (x - cos φ) / (3 - 2 * cos φ) ≤ 1
    rw [div_le_one (by linarith)]
    linarith
  · show (φ / (π / 3) + 1) / 2 ≤ 1
    have : φ / (π / 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  · have e : π / 3 * (2 * ((φ / (π / 3) + 1) / 2) - 1) = φ := by field_simp; ring
    rw [CircleBand.band_eq, e, hs]
    ext i
    fin_cases i <;> simp
    rw [div_mul_cancel₀ _ (by linarith : 3 - 2 * cos φ ≠ 0)]
    ring

theorem disc_boundary (v : ℂ) (hv : v.re ^ 2 + v.im ^ 2 = 1) :
    SlideDisc.disc v =
      !₂[SlideDisc.absc v.re, v.im * √(SlideDisc.stretch v.re), 0] := by
  have : 1 - v.re ^ 2 - v.im ^ 2 = 0 := by linarith
  ext i
  fin_cases i <;> simp [SlideDisc.disc, this]

theorem exists_on_boundary {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, cos t = x ∧ sin t = y := by
  obtain ⟨t, -, h1, h2⟩ := CircleBand.exists_angle h
  exact ⟨t, h1, h2⟩

theorem isBandSum_sumKnot :
    IsBandSum band (circles.component 1) (tube.parallel 2) sumKnot := by
  have hK1 : (circles.component 1).carrier = Knot.stereoInv '' Set.range (Knot.xyCircle 0) := by
    ext x
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨_, t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, congrArg Knot.stereoInv (show Knot.xyCircle 0 t = coreCurve 1 t by
        ext j; fin_cases j <;> simp [coreCurve, polarPoint, centre, radius, Knot.xyCircle])⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨0, t, congrArg Knot.stereoInv (show coreCurve 1 t = Knot.xyCircle 0 t by
        ext j; fin_cases j <;> simp [coreCurve, polarPoint, centre, radius, Knot.xyCircle])⟩
  have hK2 : (tube.parallel 2).carrier = Knot.stereoInv '' Set.range (Knot.xyCircle 3) := by
    ext x
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨_, t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, (parallel_apply t).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨0, t, parallel_apply t⟩
  have hK : sumKnot.carrier =
      Knot.stereoInv '' (SlideDisc.disc '' {v : ℂ | v.re ^ 2 + v.im ^ 2 = 1}) := by
    ext x
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨_, t, rfl⟩
      exact ⟨_, ⟨Complex.exp (t * Complex.I), by
        simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im], rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨t, hc, hs⟩ := exists_on_boundary hv
      exact ⟨0, t, congrArg sumDisc (Complex.ext
        (by rw [Complex.exp_ofReal_mul_I_re, hc]) (by rw [Complex.exp_ofReal_mul_I_im, hs]))⟩
  have hc : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ Set.range (Knot.xyCircle c) ↔ (x 0 - c) ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 := fun c x =>
    CircleBand.mem_range_xyCircle
  have hE : ∀ e : ℝ, (band '' {p | p.1 = e ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}) =
      Knot.stereoInv '' (CircleBand.band (π / 3) '' {p | p.1 = e ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}) :=
    fun e => Set.image_comp _ _ _
  have hedge : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 = 0 → ∀ φ : ℝ, |φ| < π / 3 → x 1 = sin φ →
      ((x 0 = cos φ → x ∈ CircleBand.band (π / 3) '' {p | p.1 = 0 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}) ∧
      (x 0 = 3 - cos φ →
        x ∈ CircleBand.band (π / 3) '' {p | p.1 = 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1})) := by
    intro x hx2 φ hφ hx1
    obtain ⟨b1, b2⟩ := abs_lt.1 hφ
    have ht : (φ / (π / 3) + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : -1 < φ / (π / 3) := by rw [lt_div_iff₀ (by positivity)]; linarith
      have h2 : φ / (π / 3) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact ⟨by linarith, by linarith⟩
    have e : π / 3 * (2 * ((φ / (π / 3) + 1) / 2) - 1) = φ := by field_simp; ring
    refine ⟨fun hx0 => ⟨(0, _), ⟨rfl, ht⟩, ?_⟩, fun hx0 => ⟨(1, _), ⟨rfl, ht⟩, ?_⟩⟩ <;>
    · rw [CircleBand.band_eq, e]
      ext i
      fin_cases i <;> simp [hx0, hx1, hx2]
      try ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Knot.contMDiff_stereoInv.comp (CircleBand.contDiff_band _).contMDiff,
      Knot.stereoInv_injective.comp_injOn (CircleBand.injOn_band (by positivity)
        (by linarith [pi_pos])), fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [band, mfderiv_comp p (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        ((CircleBand.contDiff_band _).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (Knot.mfderiv_stereoInv_injective _).comp
        (CircleBand.fderiv_band_injective (by positivity) (by linarith [pi_pos]) hp)
    · rw [hK1, band, Function.comp_apply, Knot.stereoInv_injective.mem_set_image]
      exact CircleBand.band_mem_range_xyCircle_zero_iff (by positivity) (by linarith [pi_pos]) hp
    · rw [hK2, band, Function.comp_apply, Knot.stereoInv_injective.mem_set_image]
      exact CircleBand.band_mem_range_xyCircle_three_iff (by positivity) (by linarith [pi_pos]) hp
  · rw [hK1, hK2, Set.disjoint_image_iff Knot.stereoInv_injective, Set.disjoint_left]
    rintro x ⟨s, rfl⟩ ⟨t, e⟩
    exact CircleBand.xyCircle_zero_ne_xyCircle_three s t e.symm
  · rw [hK, hK1, hK2, band, Set.image_comp, ← Set.image_union, ← Set.image_union]
    refine Set.image_mono ?_
    rintro x ⟨v, hv, rfl⟩
    rw [disc_boundary v hv]
    rcases le_or_gt v.re (-1 / 4) with h | h
    · exact Or.inl (Or.inl ((hc 0 _).2 ⟨by simpa using (SlideDisc.boundary_left hv h).2, rfl⟩))
    rcases le_or_gt (1 / 4) v.re with h' | h'
    · exact Or.inr ((hc 3 _).2 ⟨by simpa using (SlideDisc.boundary_right hv h').2, rfl⟩)
    · obtain ⟨m1, m2, m3, m4, m5⟩ :=
        SlideDisc.boundary_middle hv (abs_lt.2 ⟨by linarith, h'⟩)
      obtain ⟨p, hp, e⟩ := band_eq_of m1 m2 m3 m4.le m5.le
      exact Or.inl (Or.inr ⟨p, hp, e⟩)
  · rw [hK, hK1, hE, ← Set.image_sdiff Knot.stereoInv_injective]
    refine Set.image_mono ?_
    rintro x ⟨hx, hne⟩
    obtain ⟨hx1, hx2⟩ := (hc 0 x).1 hx
    rw [sub_zero] at hx1
    have hle : x 0 ≤ 1 / 2 := by
      by_contra hlt
      obtain ⟨φ, hφ, c1, s1⟩ := CircleBand.exists_angle hx1
      refine hne ((hedge x hx2 φ ?_ s1.symm).1 c1.symm)
      by_contra hb
      have hb' : cos |φ| ≤ cos (π / 3) := cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (hφ ▸ arccos_le_pi _) (not_lt.1 hb)
      rw [cos_abs, c1, cos_pi_div_three] at hb'
      exact hlt hb'
    have hxl : -1 ≤ x 0 := by nlinarith
    obtain ⟨u, hu⟩ : ∃ u, u = (x 0 - 1) / 2 := ⟨_, rfl⟩
    have hsp := SlideDisc.stretch_pos u
    have hst : SlideDisc.stretch u = -4 * u / (1 - u) := by
      rw [SlideDisc.stretch_of_nonpos (by linarith), SlideDisc.ease_left (by linarith)]
      ring
    refine ⟨⟨u, x 1 / √(SlideDisc.stretch u)⟩, ?_, ?_⟩
    · show u ^ 2 + (x 1 / √(SlideDisc.stretch u)) ^ 2 = 1
      rw [div_pow, sq_sqrt hsp.le, hst, show x 1 ^ 2 = -4 * u * (1 + u) by
        rw [hu]; linear_combination hx1]
      have : u ≠ 0 := by linarith
      field_simp [show 1 - u ≠ 0 by linarith]
      ring
    · ext i
      fin_cases i
      · show 2 * u + 1 + SlideDisc.lift u = x 0
        rw [SlideDisc.lift_left (by linarith), hu]; ring
      · show x 1 / √(SlideDisc.stretch u) * √(SlideDisc.stretch u) = x 1
        exact div_mul_cancel₀ _ (sqrt_pos.2 hsp).ne'
      · show SlideDisc.lift u * _ = x 2
        rw [SlideDisc.lift_left (by linarith), zero_mul, hx2]
  · rw [hK, hK2, hE, ← Set.image_sdiff Knot.stereoInv_injective]
    refine Set.image_mono ?_
    rintro x ⟨hx, hne⟩
    obtain ⟨hx1, hx2⟩ := (hc 3 x).1 hx
    have hle : -1 / 2 ≤ x 0 - 3 := by
      by_contra hlt
      obtain ⟨φ, hφ, c1, s1⟩ := CircleBand.exists_angle
        (c := 3 - x 0) (s := x 1) (by linear_combination hx1)
      refine hne ((hedge x hx2 φ ?_ s1.symm).2 (by linarith))
      by_contra hb
      have hb' : cos |φ| ≤ cos (π / 3) := cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (hφ ▸ arccos_le_pi _) (not_lt.1 hb)
      rw [cos_abs, c1, cos_pi_div_three] at hb'
      linarith
    have hxr : x 0 - 3 ≤ 1 := by nlinarith
    obtain ⟨u, hu⟩ : ∃ u, u = (x 0 - 3 + 1) / 2 := ⟨_, rfl⟩
    have hsp := SlideDisc.stretch_pos u
    have hst : SlideDisc.stretch u = 4 * u / (1 + u) := by
      rw [← SlideDisc.stretch_neg, SlideDisc.stretch_of_nonpos (by linarith),
        SlideDisc.ease_left (by linarith)]
      ring
    refine ⟨⟨u, x 1 / √(SlideDisc.stretch u)⟩, ?_, ?_⟩
    · show u ^ 2 + (x 1 / √(SlideDisc.stretch u)) ^ 2 = 1
      rw [div_pow, sq_sqrt hsp.le, hst, show x 1 ^ 2 = 4 * u * (1 - u) by
        rw [hu]; linear_combination hx1]
      have : u ≠ 0 := by linarith
      field_simp [show 1 + u ≠ 0 by linarith]
      ring
    · ext i
      fin_cases i
      · show 2 * u + 1 + SlideDisc.lift u = x 0
        rw [SlideDisc.lift_right (by linarith), hu]; ring
      · show x 1 / √(SlideDisc.stretch u) * √(SlideDisc.stretch u) = x 1
        exact div_mul_cancel₀ _ (sqrt_pos.2 hsp).ne'
      · show SlideDisc.lift u * (1 - u ^ 2 - (x 1 / √(SlideDisc.stretch u)) ^ 2) = x 2
        have : u ≠ 0 := by linarith
        rw [div_pow, sq_sqrt hsp.le, hst, show x 1 ^ 2 = 4 * u * (1 - u) by
          rw [hu]; linear_combination hx1, hx2]
        field_simp [show 1 + u ≠ 0 by linarith]
        ring
  · rw [hK, band, Set.image_comp, Set.disjoint_image_iff Knot.stereoInv_injective,
      Set.disjoint_left]
    rintro x ⟨v, hv, rfl⟩ ⟨p, ⟨hp1, hp2, hp3⟩, e⟩
    rw [disc_boundary v hv, CircleBand.band_eq] at e
    have e0 := congrFun (congrArg WithLp.ofLp e) 0
    have e1 := congrFun (congrArg WithLp.ofLp e) 1
    simp at e0 e1
    set φ := π / 3 * (2 * p.2 - 1) with hφ
    have hcos : 1 / 2 < cos φ := by
      rw [← cos_pi_div_three, ← cos_abs φ]
      refine cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
      rw [hφ, abs_lt]
      constructor <;> nlinarith [pi_pos]
    have := sin_sq_add_cos_sq φ
    have := cos_le_one φ
    rcases le_or_gt v.re (-1 / 4) with h | h
    · obtain ⟨b1, -⟩ := SlideDisc.boundary_left hv h
      rcases hp1 with hp1 | hp1 <;> rw [hp1] at e0 <;> linarith
    rcases le_or_gt (1 / 4) v.re with h' | h'
    · obtain ⟨b1, -⟩ := SlideDisc.boundary_right hv h'
      rcases hp1 with hp1 | hp1 <;> rw [hp1] at e0 <;> linarith
    · obtain ⟨-, -, -, m4, m5⟩ := SlideDisc.boundary_middle hv (abs_lt.2 ⟨by linarith, h'⟩)
      rw [← e1] at m4 m5
      rcases hp1 with hp1 | hp1 <;> rw [hp1] at e0 <;> rw [← e0] at m4 m5 <;> nlinarith

/-- The circle `1` slides over the circle `2`: the data of the move, for any dots. -/
theorem slide_data (s : Set (Fin 3)) :
    (∀ k : Fin 3, k ≠ 1 → slid k = circles k) ∧
      (tube.corePair 2).sphereLinkingNumber 0 1 = 0 ∧
      IsSpanningDiscFamily circles s flatCap ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k : Fin 3, k ≠ 1 → band p ∉ Set.range (circles k)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, band p ∉ tube 2 '' (Set.univ ×ˢ ball (0 : ℂ) 1)) ∧
      (∀ k ∈ s, ∀ t, tube.parallel 2 0 t ∉ flatCap k '' closedBall 0 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, p.1 ≠ 0 → ∀ k ∈ s, band p ∉ flatCap k '' closedBall 0 1) ∧
      IsBandSum band (circles.component 1) (tube.parallel 2) (slid.component 1) := by
  have hcircle : ∀ t : ℝ,
      (Knot.xyCircle 3 t 0 - 3) ^ 2 + Knot.xyCircle 3 t 1 ^ 2 = 1 := fun t =>
    (CircleBand.mem_range_xyCircle.1 (Set.mem_range_self t)).1
  refine ⟨fun k hk => ?_, ?_, isSpanningDiscFamily_circles s, fun p hp k hk => ?_, fun p hp => ?_,
    fun k _ t => ?_, fun p hp hne k _ => ?_, ?_⟩
  · exact slid_of_ne hk
  · rw [Knot.Link.sphereLinkingNumber_symm]
    obtain ⟨h1, -, -, h4⟩ := isSpanningDisc_flatCap 2
    refine (tube.corePair 2).sphereLinkingNumber_eq_zero_of_disc 1 0 h1
      (fun t => (h4 t).trans (Knot.Tube.corePair_zero tube 2 t).symm) ?_
    rintro w hw ⟨t, ht⟩
    rw [Knot.Tube.corePair_one] at ht
    have hh := Knot.stereoInv_injective ((parallel_apply t).symm.trans ht)
    have h0 := hcircle t
    rw [hh] at h0
    have := flatCap_sq (i := 2) hw
    simp [centre, radius] at h0 this
    nlinarith
  · rintro ⟨t, ht⟩
    have hh : coreCurve k t = CircleBand.band (π / 3) p := Knot.stereoInv_injective ht
    have := neg_one_le_cos t
    have := band_zero_le hp
    have h0 := (band_coords hp).1
    rw [← hh] at h0 this
    fin_cases k <;> simp [coreCurve, polarPoint, centre, radius] at h0 this
    · linarith
    · exact hk rfl
    · nlinarith [sin_sq_add_cos_sq t]
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩
    have := tube_openTorus (mem_ball_zero_iff.1 hw) e
    linarith [(band_coords hp).1]
  · rintro ⟨w, hw, e⟩
    have hh := Knot.stereoInv_injective (e.trans (parallel_apply t))
    have h0 := hcircle t
    rw [← hh] at h0
    have := flatCap_sq (i := k) hw
    fin_cases k <;> simp [centre, radius] at h0 this ⊢ <;> nlinarith
  · rintro ⟨w, hw, e⟩
    have hh := Knot.stereoInv_injective e
    obtain ⟨h0, h1⟩ := band_coords hp
    have h1 := h1 hne
    have hx := band_zero_le hp
    rw [← hh] at h0 h1 hx
    have := flatCap_sq (i := k) hw
    fin_cases k <;> simp [centre, radius] at h0 h1 hx this ⊢ <;> nlinarith
  · have e : slid.component 1 = sumKnot := Knot.Link.ext fun i t => by
      rw [Subsingleton.elim i 0]; rfl
    rw [e]
    exact isBandSum_sumKnot

end HandleCalculus.SlideWitness
