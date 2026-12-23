/-
A band of the torus of two angles and the curves that wind along it.
-/
import Canon.FloerAnalysis.Moves
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FurtherTheory.TwoHandle.GraphCurve
import Canon.Lemmas.FloerTheory.TorusTwist.Coordinates
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.Links2.DehnTwist.TorusBands

/-!
# Curves that wind along a band of the torus

On the torus of two angles take the band of width one radian around the circle `x = 0`.  The curve
`windingCurve n` goes once around the torus in the direction of `x`, at the angle `y = 0` off the
band, and turns `n` times in the direction of `y` while it crosses the band.

## Main definitions

* `Published2.TorusWinding.band`: the band.
* `Published2.TorusWinding.windingCurve n`: the curve.
* `Published2.TorusWinding.diagram n`: the triple diagram with the circles `y = π/2` and `x = 0`.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis.TorusCircles

noncomputable section

namespace Published2.TorusWinding

attribute [local instance] SmoothEmbedding.isManifold_real

/-- The identity of the torus, from the product of two circles to the torus of two angles. -/
def toAngleTorus :
    Diffeomorph ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (Circle × Circle) AngleTorus ∞ where
  toFun p := AngleTorus.mk p.1 p.2
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact FloerTheory.TorusTwist.contMDiff_of_coord
      ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_fst)
      ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_snd)
  contMDiff_invFun := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact (ContMDiff.codRestrict_sphere FloerTheory.TorusTwist.contMDiff_coord_fst _).prodMk
      (ContMDiff.codRestrict_sphere FloerTheory.TorusTwist.contMDiff_coord_snd _)

/-- The band of width one radian around the circle `x = 0`. -/
def band : DehnTwist.AnnularBand 𝓘(ℝ, ℂ) AngleTorus where
  toFun := toAngleTorus ∘ Links.secondBand
  isEmbedding := toAngleTorus.toHomeomorph.isEmbedding.comp Links.secondBand.isEmbedding
  contMDiff := toAngleTorus.contMDiff.comp Links.secondBand.contMDiff
  bijective_mfderiv p := by
    rw [mfderiv_comp p (toAngleTorus.contMDiff.mdifferentiableAt (by simp))
      (Links.secondBand.contMDiff.mdifferentiableAt (by simp))]
    exact (toAngleTorus.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
      (Links.secondBand.bijective_mfderiv p)

/-- The band in terms of angles. -/
theorem band_apply (p : Circle × Icc (0 : ℝ) 1) :
    band p = AngleTorus.mk (Circle.exp (p.2 - 1 / 2)) p.1 :=
  congrArg toAngleTorus (Links.secondBand_apply p.1 p.2)

/-- The points of the band. -/
theorem mem_range_band {q : AngleTorus} :
    q ∈ range band ↔ ∃ t ∈ Icc (0 : ℝ) 1, q.1 = Circle.exp (t - 1 / 2) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, p.2.2, congrArg Prod.fst (band_apply p)⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨(q.2, ⟨t, ht⟩), (band_apply _).trans (Prod.ext h.symm rfl)⟩

/-- The smooth staircase that rises by `2πc` around each multiple of `2π`. -/
def stair (c θ : ℝ) : ℝ :=
  2 * π * c * (⌊(θ + π) / (2 * π)⌋ +
    Surface.AnnulusTwist.profile (θ - ⌊(θ + π) / (2 * π)⌋ * (2 * π) + 1 / 2))

/-- The staircase rises by `2πc` in each period. -/
theorem stair_add (c θ : ℝ) (k : ℤ) :
    stair c (θ + k * (2 * π)) = stair c θ + c * k * (2 * π) := by
  have h0 : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have e : (θ + k * (2 * π) + π) / (2 * π) = (θ + π) / (2 * π) + k := by
    rw [add_right_comm, add_div, mul_div_cancel_right₀ _ h0]
  rw [stair, stair, e, Int.floor_add_intCast, Int.cast_add,
    show θ + k * (2 * π) - ((⌊(θ + π) / (2 * π)⌋ : ℝ) + k) * (2 * π) =
      θ - ⌊(θ + π) / (2 * π)⌋ * (2 * π) by ring]
  ring

/-- The staircase around the period of the angle `0`. -/
theorem stair_of_mem (c : ℝ) {θ : ℝ} (h : -π - 1 / 3 < θ) (h' : θ < π + 1 / 3) :
    stair c θ = 2 * π * c * Surface.AnnulusTwist.profile (θ + 1 / 2) := by
  have hπ := Real.pi_gt_three
  have hf : ∀ k : ℤ, k * (2 * π) ≤ θ + π → θ + π < (k + 1) * (2 * π) →
      ⌊(θ + π) / (2 * π)⌋ = k := fun k h1 h2 =>
    Int.floor_eq_iff.2 ⟨(le_div_iff₀ Real.two_pi_pos).2 h1, (div_lt_iff₀ Real.two_pi_pos).2 h2⟩
  rw [stair]
  rcases lt_or_ge θ (-π) with h1 | h1
  · rw [hf (-1) (by push_cast; linarith) (by push_cast; linarith),
      Surface.AnnulusTwist.profile_of_ge (by push_cast; linarith),
      Surface.AnnulusTwist.profile_of_le (by linarith)]
    simp
  rcases lt_or_ge θ π with h2 | h2
  · rw [hf 0 (by push_cast; linarith) (by push_cast; linarith)]
    simp
  · rw [hf 1 (by push_cast; linarith) (by push_cast; linarith),
      Surface.AnnulusTwist.profile_of_le (by push_cast; linarith),
      Surface.AnnulusTwist.profile_of_ge (by linarith)]
    simp

/-- The staircase is smooth. -/
theorem contDiff_stair (c : ℝ) : ContDiff ℝ ∞ (stair c) := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  obtain ⟨k, h1, h2⟩ : ∃ k : ℤ, k * (2 * π) ≤ θ + π ∧ θ + π < (k + 1) * (2 * π) :=
    ⟨⌊(θ + π) / (2 * π)⌋, (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _),
      (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)⟩
  have hl : ContDiff ℝ ∞ (fun t : ℝ => 3 * t - 1) := by fun_prop
  have hp : ContDiff ℝ ∞ Surface.AnnulusTwist.profile := by
    have := Real.smoothTransition.contDiff.comp hl
    exact this
  have hc : ContDiff ℝ ∞ (fun t : ℝ => t - k * (2 * π) + 1 / 2) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      2 * π * c * Surface.AnnulusTwist.profile (t - k * (2 * π) + 1 / 2) + c * k * (2 * π)) :=
    (contDiff_const.mul (hp.comp hc)).add contDiff_const
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show θ - 1 / 3 < θ by linarith) (show θ < θ + 1 / 3 by linarith)]
    with t ht
  have e := stair_add c (t - k * (2 * π)) k
  rw [sub_add_cancel] at e
  rw [e, stair_of_mem c (by linarith [ht.1]) (by linarith [ht.2])]

/-- The height of the winding curve over the first angle. -/
def height (n : ℤ) (u : Circle) : Circle :=
  Circle.exp (stair n (u : ℂ).arg)

/-- The height in terms of angles. -/
theorem height_exp (n : ℤ) (θ : ℝ) :
    height n (Circle.exp θ) = Circle.exp (stair n θ) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  rw [height, hk, stair_add]
  exact Circle.exp_eq_exp.2 ⟨n * k, by rw [Int.cast_mul]⟩

/-- The height is a continuous function. -/
theorem continuous_height (n : ℤ) : Continuous (height n) := by
  have h : Continuous (graphCurve (height n) 0) :=
    (isSmoothEmbedding_graphCurve (height_exp n) (contDiff_stair n) 0).isEmbedding.continuous
  have h' := continuous_snd.comp (toAngleTorus.symm.continuous.comp h)
  exact h'

/-- The curve that turns `n` times in the direction of `y` while it crosses the band. -/
def windingCurve (n : ℤ) : Circle → AngleTorus :=
  graphCurve (height n) 0

/-- The curve at the height `t` of the band. -/
theorem windingCurve_exp_sub (n : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    windingCurve n (Circle.exp (t - 1 / 2)) = AngleTorus.mk (Circle.exp (t - 1 / 2))
      (Circle.exp (2 * π * n * Surface.AnnulusTwist.profile t)) := by
  have := Real.pi_gt_three
  rw [windingCurve, graphCurve, height_exp, stair_of_mem (n : ℝ)
    (by linarith [ht.1]) (by linarith [ht.2]), sub_add_cancel]

/-- Off the band the curve stays at the angle `y = 0`. -/
theorem height_of_notMem (n : ℤ) {u : Circle} (hu : windingCurve n u ∉ range band) :
    height n u = 1 := by
  have hπ := Real.pi_gt_three
  set θ := (u : ℂ).arg with hθ
  have h1 : -π < θ := Complex.neg_pi_lt_arg _
  have h2 : θ ≤ π := Complex.arg_le_pi _
  have e : Circle.exp θ = u := Circle.exp_arg u
  have h : θ + 1 / 2 ∉ Icc (0 : ℝ) 1 := fun h => hu (mem_range_band.2 ⟨θ + 1 / 2, h, by
    rw [add_sub_cancel_right, e]
    rfl⟩)
  rw [← e, height_exp, stair_of_mem (n : ℝ) (by linarith) (by linarith)]
  rcases le_or_gt 0 (θ + 1 / 2) with h0 | h0
  · have h3 : 1 < θ + 1 / 2 := not_le.1 fun h3 => h ⟨h0, h3⟩
    rw [Surface.AnnulusTwist.profile_of_ge (by linarith), mul_one, mul_comm (2 * π),
      Circle.exp_int_mul_two_pi]
  · rw [Surface.AnnulusTwist.profile_of_le (by linarith), mul_zero, Circle.exp_zero]

/-- The velocity of the curve. -/
theorem velocity_windingCurve (n : ℤ) (θ : ℝ) : velocity (windingCurve n) (Circle.exp θ) =
    1 + ((deriv (stair n) θ : ℝ) : ℂ) * Complex.I :=
  velocity_graphCurve (height_exp n) 0
    ((contDiff_stair n).differentiable (by simp) θ).hasDerivAt

/-- The curve is a smoothly embedded circle. -/
theorem isSmoothEmbedding_windingCurve (n : ℤ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (windingCurve n) :=
  isSmoothEmbedding_graphCurve (height_exp n) (contDiff_stair n) 0

/-- The smooth step rises with positive slope inside the unit interval. -/
theorem deriv_smoothTransition_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    0 < deriv Real.smoothTransition x := by
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h2 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hp := expNegInvGlue.pos_of_pos h₀
  have hq := expNegInvGlue.pos_of_pos (sub_pos.2 h₁)
  have hd : HasDerivAt Real.smoothTransition _ x :=
    (hg x).div ((hg x).add h2) (Real.smoothTransition.pos_denom x).ne'
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos (Real.smoothTransition.pos_denom x) 2)
  have e₁ : 0 < x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1 - x) := by positivity
  have e₂ : 0 ≤ (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * expNegInvGlue x := by positivity
  show 0 < _ * (expNegInvGlue x + expNegInvGlue (1 - x)) - expNegInvGlue x * (_ + _)
  nlinarith

/-- Away from the angle `y = 0` the curve moves in the direction of `y`. -/
theorem deriv_stair_ne_zero {n : ℤ} {θ : ℝ} (hθ : -π < θ) (hθ' : θ ≤ π)
    (h : height n (Circle.exp θ) ≠ 1) : deriv (stair n) θ ≠ 0 := by
  rw [height_exp, stair_of_mem (n : ℝ) (by linarith) (by linarith)] at h
  have h1 : 1 / 3 < θ + 1 / 2 := not_le.1 fun h1 => h (by
    rw [Surface.AnnulusTwist.profile_of_le h1, mul_zero, Circle.exp_zero])
  have h2 : θ + 1 / 2 < 2 / 3 := not_le.1 fun h2 => h (by
    rw [Surface.AnnulusTwist.profile_of_ge h2, mul_one, mul_comm (2 * π),
      Circle.exp_int_mul_two_pi])
  have hn : (n : ℝ) ≠ 0 := fun hn => h (by rw [hn, mul_zero, zero_mul, Circle.exp_zero])
  have hd := deriv_smoothTransition_pos (x := 3 * (θ + 1 / 2) - 1) (by linarith) (by linarith)
  have e : HasDerivAt (fun t : ℝ => 2 * π * n * Surface.AnnulusTwist.profile (t + 1 / 2))
      (2 * π * n * (deriv Real.smoothTransition (3 * (θ + 1 / 2) - 1) * (3 * 1))) θ :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp θ
      ((((hasDerivAt_id θ).add_const (1 / 2)).const_mul 3).sub_const 1) |>.const_mul (2 * π * n)
  have he : stair n =ᶠ[nhds θ]
      fun t => 2 * π * n * Surface.AnnulusTwist.profile (t + 1 / 2) := by
    have hπ := Real.pi_pos
    filter_upwards [Ioo_mem_nhds (show -π - 1 / 3 < θ by linarith) (show θ < π + 1 / 3 by linarith)]
      with t ht
    exact stair_of_mem (n : ℝ) ht.1 ht.2
  rw [he.deriv_eq, e.deriv]
  have := Real.pi_pos.ne'
  positivity

/-- The three curves of the diagram: the circle `y = π/2`, the winding curve and the circle `x = 0`.
-/
def curve (n : ℤ) (i : Fin 3) (m : Fin 1) : Circle → AngleTorus :=
  ![meridianCurve (Circle.exp (π / 2)) m, graphCurve (height n) m, longitudeCurve 1 m] i

/-- The winding curve crosses the circle `x = 0` at the angle `0` or `π`. -/
theorem height_one (n : ℤ) : height n 1 = Circle.exp (n * π) := by
  have h := congrArg Prod.snd (windingCurve_exp_sub n (t := 1 / 2) ⟨by norm_num, by norm_num⟩)
  have hp : Surface.AnnulusTwist.profile (1 / 2) = 1 / 2 := by
    have := expNegInvGlue.pos_of_pos (x := 1 / 2) (by norm_num)
    rw [Surface.AnnulusTwist.profile, show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num,
      Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    norm_num
  rw [sub_self, Circle.exp_zero, hp] at h
  exact h.trans (congrArg Circle.exp (by ring))

/-- The circle `y = c` crosses the band in a segment. -/
theorem meridianCurve_inter_band (c : Circle) (m : Fin 1) :
    range (meridianCurve c m) ∩ range band = band '' ({c} ×ˢ univ) := by
  ext q
  constructor
  · rintro ⟨h, p, rfl⟩
    exact ⟨p, ⟨mem_range_meridianCurve.1 h, mem_univ _⟩, rfl⟩
  · rintro ⟨p, ⟨h, -⟩, rfl⟩
    exact ⟨mem_range_meridianCurve.2 h, mem_range_self p⟩

/-- The projection of the plane to the torus has the identity as its derivative. -/
theorem hasMFDerivAt_proj (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) AngleTorus.proj z (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨AngleTorus.continuous_proj.continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj z) z (mem_chart_source ℂ _)
  simp only [mfld_simps, chartAt_self_eq]
  exact (((hasFDerivAt_id (𝕜 := ℝ) z).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt

/-- In the coordinates of the plane with the height as real and the angle as imaginary part the band
is locally a translation. -/
theorem hasMFDerivAt_band {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
    (fun z : ℂ => band (Circle.exp z.im, projIcc 0 1 zero_le_one z.re)) z
      (ContinuousLinearMap.id ℝ ℂ) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => AngleTorus.proj (w - 1 / 2)) z
      (ContinuousLinearMap.id ℝ ℂ) :=
    (hasMFDerivAt_proj (z - 1 / 2)).comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (1 / 2)).hasMFDerivAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)] with w hw
  rw [band_apply, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw), AngleTorus.proj]
  simp

/-- The band preserves the orientation with the height first. -/
theorem isOrientationPreservingOn_band : FloerAnalysis.IsOrientationPreservingOn
    (fun z : ℂ => band (Circle.exp z.im, projIcc 0 1 zero_le_one z.re)) {z | z.re ∈ Ioo 0 1} :=
  fun _ hz => by
    rw [(hasMFDerivAt_band hz).mfderiv]
    exact one_pos.trans_eq (LinearMap.det_id (M := ℂ)).symm

/-- In the band the winding curve turns by the angle function of the standard twist. -/
theorem windingCurve_inter_band (n : ℤ) : range (windingCurve n) ∩ range band =
    range fun t : Icc (0 : ℝ) 1 =>
      band (1 * Circle.exp (2 * π * n * Surface.AnnulusTwist.profile t), t) := by
  have e : ∀ t : Icc (0 : ℝ) 1, windingCurve n (Circle.exp (t - 1 / 2)) =
      band (1 * Circle.exp (2 * π * n * Surface.AnnulusTwist.profile t), t) := fun t => by
    rw [windingCurve_exp_sub n t.2, one_mul, band_apply]
  ext q
  constructor
  · rintro ⟨⟨v, rfl⟩, h⟩
    obtain ⟨t, ht, h⟩ := mem_range_band.1 h
    refine ⟨⟨t, ht⟩, (e ⟨t, ht⟩).symm.trans (congrArg _ h.symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨_, e t⟩, mem_range_self _⟩

/-- Off the band the winding curve agrees with the circle `y = 0`. -/
theorem windingCurve_diff_band (n : ℤ) (m : Fin 1) :
    range (windingCurve n) \ range band = range (meridianCurve 1 m) \ range band := by
  ext q
  constructor
  · rintro ⟨⟨u, rfl⟩, hq⟩
    exact ⟨mem_range_meridianCurve.2 (height_of_notMem n hq), hq⟩
  · rintro ⟨⟨u, rfl⟩, hq⟩
    have hu : windingCurve n u ∉ range band := fun h => hq (by
      obtain ⟨t, ht, h⟩ := mem_range_band.1 h
      exact mem_range_band.2 ⟨t, ht, h⟩)
    exact ⟨⟨u, Prod.ext rfl (height_of_notMem n hu)⟩, hq⟩

/-- The basepoint, with both angles `π`. -/
def basepoint : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp π)

/-- The basepoint is off the band. -/
theorem basepoint_notMem_band : basepoint ∉ range band := fun h => by
  have hπ := Real.pi_gt_three
  obtain ⟨t, ht, h⟩ := mem_range_band.1 h
  exact FloerAnalysis.GenusOneDiagrams.exp_ne_exp (by linarith [ht.2] : π ≠ t - 1 / 2)
    (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) h

/-- The basepoint is off the winding curve. -/
theorem basepoint_notMem_windingCurve (n : ℤ) : basepoint ∉ range (windingCurve n) := by
  rintro ⟨v, hv⟩
  have h1 := height_of_notMem n (hv ▸ basepoint_notMem_band)
  exact FloerAnalysis.GenusOneDiagrams.exp_pi_ne_one ((congrArg Prod.snd hv).symm.trans h1)

/-- The angle `π/2` is none of the angles `n π`. -/
theorem exp_pi_div_two_ne (n : ℤ) : Circle.exp (π / 2) ≠ Circle.exp (n * π) := fun h => by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have h1 : (1 : ℝ) = 2 * n + 4 * k := by
    have := Real.pi_pos.ne'
    field_simp at hk
    linarith
  have h2 : (1 : ℤ) = 2 * n + 4 * k := by exact_mod_cast h1
  omega

/-- The equations of the three curves. -/
theorem eq_of_mem_range_curve {n : ℤ} {i : Fin 3} {m : Fin 1} {q : AngleTorus}
    (h : q ∈ range (curve n i m)) : (i = 0 → q.2 = Circle.exp (π / 2)) ∧
      (i = 1 → q.2 = height n q.1) ∧ (i = 2 → q.1 = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  exacts [(mem_range_meridianCurve (i := m)).1 h, (mem_range_graphCurve (i := m)).1 h,
    (mem_range_longitudeCurve (i := m)).1 h]

/-- The winding curve is transverse to the circle `y = π/2`. -/
theorem velocity_windingCurve_im_ne_zero {n : ℤ} {t : Circle}
    (h : height n t = Circle.exp (π / 2)) : (velocity (windingCurve n) t).im ≠ 0 := by
  have e : Circle.exp (t : ℂ).arg = t := Circle.exp_arg t
  have h1 : deriv (stair n) (t : ℂ).arg ≠ 0 :=
    deriv_stair_ne_zero (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) (by
      rw [e, h]
      intro h
      have := exp_pi_div_two_ne 0
      rw [Int.cast_zero, zero_mul, Circle.exp_zero] at this
      exact this h)
  rw [← e, velocity_windingCurve]
  simpa using h1

/-- The winding curve always moves in the direction of `x`. -/
theorem velocity_windingCurve_re (n : ℤ) (t : Circle) : (velocity (windingCurve n) t).re = 1 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  rw [velocity_windingCurve]
  simp

/-- The triple diagram of the circle `y = π/2`, the winding curve and the circle `x = 0`, with the
basepoint off the band. -/
abbrev diagram (n : ℤ) : FloerAnalysis.MultiDiagram 3 where
  two_le := by omega
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := FloerAnalysis.GenusOneDiagrams.riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  curve := curve n
  w := fun _ => basepoint
  curve_isSmoothEmbedding i m := by
    fin_cases i
    exacts [isSmoothEmbedding_meridianCurve _ m,
      isSmoothEmbedding_graphCurve (height_exp n) (contDiff_stair n) m,
      isSmoothEmbedding_longitudeCurve _ m]
  curve_disjoint := fun _ m m' h => absurd (Subsingleton.elim m m') h
  transverse := fun i j hij m m' s t h => by
    have v0 : ∀ m u, velocity (curve n 0 m) u = 1 := velocity_meridianCurve _
    have v2 : ∀ m u, velocity (curve n 2 m) u = Complex.I := velocity_longitudeCurve _
    have v1 : ∀ m u, (velocity (curve n 1 m) u).re = 1 := fun m u =>
      Subsingleton.elim 0 m ▸ velocity_windingCurve_re n u
    have v3 : ∀ m u, height n u = Circle.exp (π / 2) → (velocity (curve n 1 m) u).im ≠ 0 :=
      fun m u => Subsingleton.elim 0 m ▸ velocity_windingCurve_im_ne_zero
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij h ⊢
    · exact absurd rfl hij
    · rw [v0]
      simpa using v3 m' t (congrArg Prod.snd h).symm
    · rw [v0, v2]
      simp
    · rw [v0]
      simpa using v3 m s (congrArg Prod.snd h)
    · exact absurd rfl hij
    · rw [v2]
      simp [v1]
    · rw [v2, v0]
      simp
    · rw [v2]
      simp [v1]
    · exact absurd rfl hij
  no_triple_point := fun i j l hij hjl hil m m' m'' => by
    refine eq_empty_of_forall_notMem fun q ⟨⟨h, h'⟩, h''⟩ => ?_
    have e : ∀ k, q ∈ range (curve n k 0) := fun k => by
      obtain rfl | rfl | rfl : k = i ∨ k = j ∨ k = l := by omega
      exacts [Subsingleton.elim m 0 ▸ h, Subsingleton.elim m' 0 ▸ h', Subsingleton.elim m'' 0 ▸ h'']
    have h0 := (eq_of_mem_range_curve (e 0)).1 rfl
    have h1 := (eq_of_mem_range_curve (e 1)).2.1 rfl
    rw [(eq_of_mem_range_curve (e 2)).2.2 rfl, height_one] at h1
    exact exp_pi_div_two_ne n (h0.symm.trans h1)
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun _ i h => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 h
    obtain rfl := Subsingleton.elim 0 m
    have hπ := Real.pi_pos
    fin_cases i
    · exact FloerAnalysis.GenusOneDiagrams.exp_ne_exp (by linarith : π ≠ π / 2)
        (by rw [abs_lt]; constructor <;> linarith) ((eq_of_mem_range_curve hm).1 rfl)
    · exact basepoint_notMem_windingCurve n hm
    · exact FloerAnalysis.GenusOneDiagrams.exp_pi_ne_one ((eq_of_mem_range_curve hm).2.2 rfl)
  component := fun i q hq => by
    refine ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩
    have hπ := Real.pi_pos
    fin_cases i
    · exact mem_compl_meridian (p := basepoint)
        (FloerAnalysis.GenusOneDiagrams.exp_ne_exp (by linarith : π ≠ π / 2)
          (by rw [abs_lt]; constructor <;> linarith))
        fun h => hq (mem_meridian.2 h)
    · have e : ⋃ c, range (curve n 1 c) = range (windingCurve n) :=
        ciSup_unique (ι := Fin 1)
      exact e.symm ▸ (isPreconnected_compl_graphCurve (continuous_height n)
        0).subset_connectedComponentIn (fun h => hq (e.symm ▸ h)) Subset.rfl
          (basepoint_notMem_windingCurve n)
    · exact mem_compl_longitude (p := basepoint) FloerAnalysis.GenusOneDiagrams.exp_pi_ne_one
        fun h => hq (mem_longitude.2 h)

end Published2.TorusWinding
