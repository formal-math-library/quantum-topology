/-
The band of levels about the circle of a slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.CarriedDisc
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.SlidePlane
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The levels about the circle as a band

Under a disc that holds the circle of centre `m` and radius `r` the levels of squared radius
`r ^ 2 + κ * arctan t`, for small `κ`, are a positive band with the image of the circle as its
middle, inside any given neighbourhood of it.  A disc composed with a holomorphic partial
homeomorphism is a disc, and plane coordinates read in a disc keep the sign of their area.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isDisc_comp`: a disc carried by a holomorphic map.
* `FloerTheory.BorderedUniqueness.Lower.bandArea_disc_comp`: the area of coordinates read in a disc.
* `FloerTheory.BorderedUniqueness.Lower.eventually_isBand_roundLevel`: the band of levels.
-/

open Set Function Filter Metric Complex FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

omit [RiemannSurface X] in
/-- Plane coordinates read in a disc have their area times the Jacobian determinant of the
disc. -/
theorem bandArea_disc_comp {χ : ℂ → X} {O : Set ℂ} (hχ : BP.IsDisc χ O) {f : ℝ × ℝ → ℂ}
    {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hp : f p ∈ O) :
    HS.bandArea (χ ∘ f) (χ (f p)) p =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (f p) : ℂ →L[ℝ] ℂ).det *
        signedArea (fderiv ℝ f p (1, 0)) (fderiv ℝ f p (0, 1)) := by
  have hmd := hχ.mdifferentiableAt hp
  have hd := hmd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, mfld_simps] at hd
  have hcomp : HasFDerivAt (fun q => chartAt ℂ (χ (f p)) ((χ ∘ f) q)) _ p :=
    (hasFDerivWithinAt_univ.1 hd).comp p hf.hasFDerivAt
  rw [HS.bandArea, hcomp.fderiv]
  exact BP.signedArea_map_eq _ _ _

omit [RiemannSurface X] in
/-- Plane coordinates of positive area read in a disc have positive area. -/
theorem bandArea_disc_comp_pos {χ : ℂ → X} {O : Set ℂ} (hχ : BP.IsDisc χ O) {f : ℝ × ℝ → ℂ}
    {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hp : f p ∈ O)
    (hpos : 0 < signedArea (fderiv ℝ f p (1, 0)) (fderiv ℝ f p (0, 1))) :
    0 < HS.bandArea (χ ∘ f) (χ (f p)) p := by
  rw [bandArea_disc_comp hχ hf hp]
  exact mul_pos (hχ.det_pos _ hp) hpos

variable {m r κ : ℝ}

/-- The levels are smooth while they have positive radius. -/
theorem contDiff_roundLevel (hpos : ∀ t : ℝ, 0 < r ^ 2 + κ * Real.arctan t) :
    ContDiff ℝ ∞ (roundLevel m r κ) := by
  have hρ : ContDiff ℝ ∞ fun p : ℝ × ℝ => √(r ^ 2 + κ * Real.arctan p.2) :=
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))).sqrt
      fun p => (hpos p.2).ne'
  exact contDiff_const.add ((ofRealCLM.contDiff.comp hρ).mul
    (((ofRealCLM.contDiff.comp contDiff_fst.neg)).mul contDiff_const).cexp)

/-- The levels traversed clockwise have positive area. -/
theorem signedArea_roundLevel_pos (hκ : 0 < κ) (hpos : ∀ t : ℝ, 0 < r ^ 2 + κ * Real.arctan t)
    (p : ℝ × ℝ) :
    0 < signedArea (fderiv ℝ (roundLevel m r κ) p (1, 0))
      (fderiv ℝ (roundLevel m r κ) p (0, 1)) := by
  set ρ := √(r ^ 2 + κ * Real.arctan p.2)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (hpos p.2)
  set d := κ * (1 / (1 + p.2 ^ 2)) / (2 * ρ)
  have hd0 : 0 < d := by positivity
  have hd : HasFDerivAt (fun q : ℝ × ℝ => √(r ^ 2 + κ * Real.arctan q.2))
      (d • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (((((Real.hasDerivAt_arctan p.2).const_mul κ).const_add (r ^ 2)).sqrt
      (hpos p.2).ne').comp_hasFDerivAt p hasFDerivAt_snd).congr_fderiv ?_
    rfl
  set E := Complex.exp ((-p.1 : ℝ) * I)
  have h1 : HasDerivAt (fun θ : ℝ => Complex.exp ((-θ : ℝ) * I)) (E * -I) p.1 := by
    simpa [E] using ((hasDerivAt_id p.1).neg.ofReal_comp.mul_const I).cexp
  have hE : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp ((-q.1 : ℝ) * I))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (E * -I)) p := by
    refine (h1.hasFDerivAt.comp p hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp
  have hmap : HasFDerivAt (roundLevel m r κ) ((ρ : ℂ) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (E * -I) +
        E • (ofRealCLM.comp (d • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    ((ofRealCLM.hasFDerivAt.comp p hd).mul hE).const_add (m : ℂ)
  rw [hmap.fderiv]
  have hnorm : E.re ^ 2 + E.im ^ 2 = 1 := by
    simp [E, Complex.exp_re, Complex.exp_im]
  simp [signedArea, Complex.mul_re, Complex.mul_im]
  nlinarith [mul_pos hρ0 hd0]

/-- A linear map from the plane with non-zero area is bijective. -/
theorem bijective_of_signedArea_ne_zero {T : ℝ × ℝ →L[ℝ] ℂ}
    (h : signedArea (T (1, 0)) (T (0, 1)) ≠ 0) : Bijective T := by
  have hinj : Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : T (v.1, v.2) = 0 := hv
    have e : ((v.1, v.2) : ℝ × ℝ) = v.1 • (1, 0) + v.2 • (0, 1) :=
      Prod.ext (by simp) (by simp)
    rw [e, map_add, map_smul, map_smul] at hv'
    have hre := congrArg Complex.re hv'
    have him := congrArg Complex.im hv'
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero,
      add_zero] at hre him
    have h1 : v.1 * signedArea (T (1, 0)) (T (0, 1)) = 0 := by
      simp only [signedArea]
      linear_combination (T (0, 1)).im * hre - (T (0, 1)).re * him
    have h2 : v.2 * signedArea (T (1, 0)) (T (0, 1)) = 0 := by
      simp only [signedArea]
      linear_combination (T (1, 0)).re * him - (T (1, 0)).im * hre
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right h) ((mul_eq_zero.1 h2).resolve_right h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- Smooth plane coordinates of non-zero area read in a disc are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_disc_comp {χ : ℂ → X} {O : Set ℂ} (hχ : BP.IsDisc χ O)
    {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q ∧ f q ∈ O)
    (hne : signedArea (fderiv ℝ f p (1, 0)) (fderiv ℝ f p (0, 1)) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (χ ∘ f) p := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real X
  obtain ⟨hd, hp⟩ := hf.self_of_nhds
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun q hq =>
      (hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds hq.2)).comp q hq.1.contMDiffAt) ?_
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (χ ∘ f) p =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (f p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f p) :=
    mfderiv_comp p (hχ.mdifferentiableAt hp) (hd.differentiableAt (by simp)).mdifferentiableAt
  rw [hcomp, mfderiv_eq_fderiv]
  exact (BP.bijective_of_det_ne_zero (hχ.det_pos _ hp).ne').comp
    (bijective_of_signedArea_ne_zero hne)

/-- **The band of levels.**  For small `κ` the levels under a disc that holds the circle are a
positive band in a given neighbourhood of the circle, with the image of the circle as its
middle. -/
theorem eventually_isBand_roundLevel {χ : ℂ → X} {O : Set ℂ} (hχ : BP.IsDisc χ O) (hr : 0 < r)
    (hcirc : sphere (m : ℂ) r ⊆ O) {N : Set X} (hN : IsOpen N)
    (hsub : χ '' sphere (m : ℂ) r ⊆ N) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), IsBand (χ ∘ roundLevel m r κ) ∧ IsPositiveAt (χ ∘ roundLevel m r κ) 0 ∧
      (range fun u => χ (roundLevel m r κ (u, 0))) = χ '' sphere (m : ℂ) r ∧
      ∀ p, roundLevel m r κ p ∈ O ∧ χ (roundLevel m r κ p) ∈ N := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real X
  obtain ⟨ε, hε, hεO⟩ := (isCompact_sphere (m : ℂ) r).exists_thickening_subset_open
    (hχ.contMDiffOn.continuousOn.isOpen_inter_preimage hχ.isOpen hN)
    (fun z hz => ⟨hcirc hz, hsub (mem_image_of_mem _ hz)⟩)
  have hsmall : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 2 * κ < r ^ 2 ∧ 2 * κ < ε * r :=
    (eventually_nhdsWithin_of_eventually_nhds
      (((by fun_prop : Continuous fun κ : ℝ => 2 * κ).tendsto 0).eventually
        (eventually_lt_nhds (by rw [mul_zero]; positivity)))).and
    (eventually_nhdsWithin_of_eventually_nhds
      (((by fun_prop : Continuous fun κ : ℝ => 2 * κ).tendsto 0).eventually
        (eventually_lt_nhds (by rw [mul_zero]; positivity))))
  filter_upwards [hsmall, self_mem_nhdsWithin] with κ hκ hκ0
  have hκ0 : 0 < κ := hκ0
  have harc : ∀ t : ℝ, |κ * Real.arctan t| ≤ 2 * κ := fun t => by
    rw [abs_mul, abs_of_pos hκ0, mul_comm 2 κ]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hκ0.le
    · linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]
  have hpos : ∀ t : ℝ, 0 < r ^ 2 + κ * Real.arctan t := fun t => by
    linarith [(abs_le.1 (harc t)).1]
  have hnorm : ∀ p : ℝ × ℝ, ‖roundLevel m r κ p - m‖ = √(r ^ 2 + κ * Real.arctan p.2) :=
    fun p => by
      rw [roundLevel, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmem : ∀ p, roundLevel m r κ p ∈ O ∧ χ (roundLevel m r κ p) ∈ N := fun p => by
    refine hεO (mem_thickening_iff.2
      ⟨(m : ℂ) + (r : ℂ) * Complex.exp ((-p.1 : ℝ) * I), ?_, ?_⟩)
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.le]
    · rw [dist_eq_norm, roundLevel, add_sub_add_left_eq_sub, ← sub_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      set ρ := √(r ^ 2 + κ * Real.arctan p.2)
      have hsq : ρ ^ 2 = r ^ 2 + κ * Real.arctan p.2 := Real.sq_sqrt (hpos p.2).le
      have hprod : |ρ - r| * (ρ + r) ≤ 2 * κ := by
        rw [← abs_of_pos (by positivity : 0 < ρ + r), ← abs_mul,
          show (ρ - r) * (ρ + r) = κ * Real.arctan p.2 by linear_combination hsq]
        exact harc p.2
      nlinarith [abs_nonneg (ρ - r), Real.sqrt_nonneg (r ^ 2 + κ * Real.arctan p.2), hκ.2]
  have hsmooth := contDiff_roundLevel (m := m) hpos
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (χ ∘ roundLevel m r κ) :=
    contMDiffOn_univ.1 (hχ.contMDiffOn.comp hsmooth.contMDiff.contMDiffOn fun p _ => (hmem p).1)
  have harea := signedArea_roundLevel_pos (m := m) hκ0 hpos
  have hband : IsBand (χ ∘ roundLevel m r κ) := by
    refine ⟨hsm, fun s t => ?_, fun p _ => ?_, fun p q _ _ he => ?_⟩
    · simp only [comp_apply, roundLevel]
      congr 3
      rw [show ((-(s + 2 * π) : ℝ) : ℂ) * I = ((-s : ℝ) : ℂ) * I - 2 * π * I by push_cast; ring,
        Complex.exp_periodic.sub_eq]
    · exact isLocalDiffeomorphAt_disc_comp hχ
        (Eventually.of_forall fun q => ⟨hsmooth.contDiffAt, (hmem q).1⟩) (harea p).ne'
    · have e := hχ.injOn (hmem p).1 (hmem q).1 he
      have h2 : p.2 = q.2 := by
        have hn := congrArg (fun z => ‖z - (m : ℂ)‖) e
        simp only [hnorm] at hn
        have := (Real.sqrt_inj (hpos _).le (hpos _).le).1 hn
        exact Real.arctan_injective (mul_left_cancel₀ hκ0.ne' (by linarith))
      refine ⟨h2, ?_⟩
      simp only [roundLevel, h2, add_right_inj] at e
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (mul_left_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (hpos q.2)).ne') e)
      refine ⟨-n, ?_⟩
      have him := congrArg Complex.im hn
      simp at him
      push_cast
      linarith
  refine ⟨hband, ?_, ?_, hmem⟩
  · exact bandArea_disc_comp_pos hχ (hsmooth.differentiable (by simp) _) (hmem _).1 (harea _)
  · rw [show (fun u => χ (roundLevel m r κ (u, 0))) = χ ∘ fun u => roundLevel m r κ (u, 0) from
      rfl, range_comp]
    congr 1
    ext z
    simp only [mem_range, mem_sphere_iff_norm]
    constructor
    · rintro ⟨u, rfl⟩
      rw [hnorm]
      simp [Real.sqrt_sq hr.le]
    · intro hz
      refine ⟨-(z - m).arg, ?_⟩
      simp only [roundLevel, Real.arctan_zero, mul_zero, add_zero, Real.sqrt_sq hr.le, neg_neg]
      rw [← hz, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

end FloerTheory.BorderedUniqueness.Lower

end
