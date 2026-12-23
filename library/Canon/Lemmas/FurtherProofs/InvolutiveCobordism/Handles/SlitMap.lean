import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A point opened to a segment

The plane without a point is diffeomorphic to the plane without a segment, by a map that moves
nothing outside a disc: each horizontal line is stretched.

* `FurtherProofs.InvolutiveCobordism.exists_slitStep`: the profile of the stretching.
* `FurtherProofs.InvolutiveCobordism.bijOn_stretch`: the stretching of a horizontal line.
* `FurtherProofs.InvolutiveCobordism.exists_slitMap`: the map.
-/

open Set Filter Topology
open scoped ContDiff

namespace FurtherProofs.InvolutiveCobordism

/-- There is a smooth function that falls from `1` at `0` to `0` at `4`, nowhere with a slope of
`-1` or less. -/
theorem exists_slitStep : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 1 ∧ (∀ r, 0 ≤ h r) ∧
    (∀ r, 4 ≤ r → h r = 0) ∧ ∀ r, -1 < deriv h r := by
  refine ⟨fun r => Real.exp (1 / 4) * expNegInvGlue (4 - r), by fun_prop, ?_,
    fun r => mul_nonneg (Real.exp_nonneg _) (expNegInvGlue.nonneg _), fun r hr => ?_, fun r => ?_⟩
  · simp [expNegInvGlue, ← Real.exp_add]
  · simp [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hr)]
  · have h1 : HasDerivAt expNegInvGlue (((4 - r)⁻¹) ^ 2 * expNegInvGlue (4 - r)) (4 - r) := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (4 - r)
    have h2 : HasDerivAt (fun r => Real.exp (1 / 4) * expNegInvGlue (4 - r))
        (Real.exp (1 / 4) * (((4 - r)⁻¹) ^ 2 * expNegInvGlue (4 - r) * -1)) r := by
      refine (HasDerivAt.comp r h1 ?_).const_mul _
      simpa using (hasDerivAt_id r).const_sub 4
    rw [h2.deriv]
    rcases le_or_gt (4 - r) 0 with hr | hr
    · simp [expNegInvGlue.zero_of_nonpos hr]
    have hy : (4 - r)⁻¹ / 2 ≤ Real.exp ((4 - r)⁻¹ / 2 - 1) := by
      linarith [Real.add_one_le_exp ((4 - r)⁻¹ / 2 - 1)]
    have hy2 : ((4 - r)⁻¹) ^ 2 ≤ 4 * Real.exp ((4 - r)⁻¹ - 2) := by
      have h3 := pow_le_pow_left₀ (by positivity) hy 2
      rw [← Real.exp_nat_mul] at h3
      have h4 : ((2 : ℕ) : ℝ) * ((4 - r)⁻¹ / 2 - 1) = (4 - r)⁻¹ - 2 := by push_cast; ring
      rw [h4] at h3
      linarith
    have h5 : 4 < Real.exp (7 / 4) := by
      linarith [Real.quadratic_le_exp_of_nonneg (x := 7 / 4) (by norm_num)]
    have h6 : Real.exp (1 / 4) * (Real.exp ((4 - r)⁻¹ - 2) * Real.exp (-(4 - r)⁻¹)) =
        (Real.exp (7 / 4))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
      ring_nf
    have h7 : 4 * (Real.exp (7 / 4))⁻¹ < 1 := by
      rwa [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h8 : ((4 - r)⁻¹) ^ 2 * Real.exp (-(4 - r)⁻¹) * Real.exp (1 / 4) ≤
        4 * Real.exp ((4 - r)⁻¹ - 2) * Real.exp (-(4 - r)⁻¹) * Real.exp (1 / 4) := by gcongr
    simp only [expNegInvGlue, not_le.2 hr, if_false]
    linarith

/-- The stretching of a horizontal line has positive slope away from the origin. -/
theorem exists_hasDerivAt_stretch {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hnonneg : ∀ r, 0 ≤ h r)
    (hslope : ∀ r, -1 < deriv h r) {x y : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) :
    ∃ d > 0, HasDerivAt (fun x => x + h √(x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2) * x) d x := by
  have hr : HasDerivAt (fun x => √(x ^ 2 + y ^ 2)) (x / √(x ^ 2 + y ^ 2)) x := by
    refine (((hasDerivAt_pow 2 x).add_const (y ^ 2)).sqrt hxy.ne').congr_deriv ?_
    field_simp
    norm_num
  have hr0 : 0 < √(x ^ 2 + y ^ 2) := Real.sqrt_pos.2 hxy
  refine ⟨_, ?_, (hasDerivAt_id x).add
    ((((hh _).hasDerivAt.comp x hr).div hr hr0.ne').mul (hasDerivAt_id x))⟩
  have hsq : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy.le
  simp only [Pi.div_apply, Function.comp_apply]
  have h1 := hnonneg √(x ^ 2 + y ^ 2)
  have h2 : 0 < deriv h √(x ^ 2 + y ^ 2) + 1 := by linarith [hslope √(x ^ 2 + y ^ 2)]
  generalize √(x ^ 2 + y ^ 2) = r at *
  have h3 : 0 < r * x ^ 2 * (deriv h r + 1) + r * y ^ 2 + h r * y ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · have : 0 < y ^ 2 := by simpa using hxy
      positivity
    · positivity
  have h4 : 1 + ((deriv h r * (x / r) * r - h r * (x / r)) / r ^ 2 * x + h r / r * 1) =
      (r * x ^ 2 * (deriv h r + 1) + r * y ^ 2 + h r * y ^ 2) / r ^ 3 := by
    have h5 : y ^ 2 = r ^ 2 - x ^ 2 := by linarith
    rw [h5]
    field_simp
    ring
  rw [h4]
  positivity

/-- The stretching of a horizontal line is a bijection from the part off the origin to the part off
the segment from `-1` to `1`. -/
theorem bijOn_stretch {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hzero : h 0 = 1)
    (hnonneg : ∀ r, 0 ≤ h r) (hfour : ∀ r, 4 ≤ r → h r = 0) (hslope : ∀ r, -1 < deriv h r) (y : ℝ) :
    BijOn (fun x => x + h √(x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2) * x) {x | 0 < x ^ 2 + y ^ 2}
      {x | y = 0 → 1 < |x|} := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hmono : StrictMono fun r => r + h r := strictMono_of_deriv_pos fun r => by
      have h1 : deriv (fun r => r + h r) r = 1 + deriv h r :=
        ((hasDerivAt_id r).add (hh r).hasDerivAt).deriv
      linarith [hslope r]
    have hone {r : ℝ} (hr : 0 < r) : 1 < r + h r := by simpa [hzero] using hmono hr
    have hpos {x : ℝ} (hx : 0 < x) :
        x + h √(x ^ 2 + 0 ^ 2) / √(x ^ 2 + 0 ^ 2) * x = x + h x := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx.le, div_mul_cancel₀ _ hx.ne']
    have hneg {x : ℝ} (hx : 0 < x) :
        -x + h √((-x) ^ 2 + 0 ^ 2) / √((-x) ^ 2 + 0 ^ 2) * -x = -(x + h x) := by
      rw [neg_sq, mul_neg, ← neg_add, hpos hx]
    have hsurj {w : ℝ} (hw : 1 < w) : ∃ x > 0, x + h x = w := by
      obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc (zero_le_four.trans (le_max_left 4 w))
        (continuous_id.add hh.continuous).continuousOn (show w ∈ Icc _ _ from by
          simp [hzero, hfour, hw.le])
      refine ⟨x, hx.1.lt_of_ne ?_, hxw⟩
      rintro rfl
      simp [hzero] at hxw
      exact hw.ne hxw
    have hcases {x : ℝ} (hx : 0 < x ^ 2 + 0 ^ 2) : 0 < x ∨ ∃ x' > 0, x = -x' := by
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      exact hx0.lt_or_gt.symm.imp_right fun h => ⟨-x, neg_pos.2 h, (neg_neg x).symm⟩
    refine ⟨fun x hx _ => ?_, fun x hx x' hx' he => ?_, fun w hw => ?_⟩
    · obtain h | ⟨x, h, rfl⟩ := hcases hx
      · exact (hone h).trans_le ((le_abs_self _).trans_eq (congrArg abs (hpos h).symm))
      · exact (hone h).trans_le
          ((le_abs_self _).trans_eq ((abs_neg _).symm.trans (congrArg abs (hneg h).symm)))
    · dsimp only at he
      obtain h | ⟨x, h, rfl⟩ := hcases hx <;> obtain h' | ⟨x', h', rfl⟩ := hcases hx'
      · rw [hpos h, hpos h'] at he
        exact hmono.injective he
      · rw [hpos h, hneg h'] at he
        linarith [hone h, hone h']
      · rw [hneg h, hpos h'] at he
        linarith [hone h, hone h']
      · rw [hneg h, hneg h'] at he
        exact congrArg Neg.neg (hmono.injective (neg_injective he))
    · obtain h | h := lt_abs.1 (hw rfl)
      · obtain ⟨x, hx, rfl⟩ := hsurj h
        exact ⟨x, by simpa using pow_pos hx 2, hpos hx⟩
      · obtain ⟨x, hx, hxw⟩ := hsurj h
        exact ⟨-x, by simpa using pow_pos hx 2, (hneg hx).trans (by rw [hxw, neg_neg])⟩
  · have hpos (x : ℝ) : 0 < x ^ 2 + y ^ 2 := by positivity
    have hmono : StrictMono fun x => x + h √(x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2) * x :=
      strictMono_of_deriv_pos fun x => by
        obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_stretch hh hnonneg hslope (hpos x)
        rwa [hd'.deriv]
    refine ⟨fun x _ h => absurd h hy, hmono.injective.injOn, fun w _ => ?_⟩
    have hcont : Continuous fun x => x + h √(x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2) * x := by
      have := hh.continuous
      exact continuous_id.add (((by fun_prop : Continuous fun x => h √(x ^ 2 + y ^ 2)).div
        (by fun_prop) fun x => (Real.sqrt_pos.2 (hpos x)).ne').mul continuous_id)
    have hfar {x : ℝ} (hx : 4 ≤ |x|) : x + h √(x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2) * x = x := by
      rw [hfour _ (hx.trans (Real.abs_le_sqrt (by linarith [sq_nonneg y]))), zero_div, zero_mul,
        add_zero]
    have h4 : 4 ≤ 4 + |w| := le_add_of_nonneg_right (abs_nonneg w)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (neg_le_self (by positivity : 0 ≤ 4 + |w|))
      hcont.continuousOn (show w ∈ Icc _ _ from by
        rw [hfar (by rwa [abs_neg, abs_of_nonneg (by positivity)]),
          hfar (by rwa [abs_of_nonneg (by positivity)])]
        constructor <;> linarith [neg_abs_le w, le_abs_self w])
    exact ⟨x, hpos x, hx⟩

/-- **A point opened to a segment.**  The plane without the origin is diffeomorphic to the plane
without a segment, with orientations and by a map that is the identity outside a disc. -/
theorem exists_slitMap :
    ∃ φ : OpenPartialHomeomorph ℂ ℂ, φ.source = {0}ᶜ ∧ φ.target = (Complex.ofReal '' Icc (-1) 1)ᶜ ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ z ≠ 0, 0 < (fderiv ℝ φ z).det) ∧ ∀ z, 4 ≤ ‖z‖ → φ z = z := by
  obtain ⟨h, hh, hzero, hnonneg, hfour, hslope⟩ := exists_slitStep
  let φ : ℂ → ℂ := fun z => ⟨z.re + h ‖z‖ / ‖z‖ * z.re, z.im⟩
  have hφ : φ = fun z : ℂ => z + ((h ‖z‖ / ‖z‖ * z.re : ℝ) : ℂ) := by
    funext z
    apply Complex.ext <;> simp [φ]
  have hnorm (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
    simp [Complex.norm_eq_sqrt_sq_add_sq]
  have hsq {z : ℂ} (hz : z ≠ 0) : 0 < z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_add_mul_I, Complex.re_add_im]
    exact Complex.normSq_pos.2 hz
  have hsmooth : ∀ z ≠ 0, ContDiffAt ℝ ∞ φ z := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => h ‖z‖ / ‖z‖ * z.re) z :=
      ((hh.contDiffAt.comp z (contDiffAt_norm ℝ hz)).div (contDiffAt_norm ℝ hz)
        (norm_ne_zero_iff.2 hz)).mul Complex.reCLM.contDiff.contDiffAt
    rw [hφ]
    exact contDiffAt_id.add (Complex.ofRealCLM.contDiff.contDiffAt.comp z h1)
  have hdet : ∀ z ≠ 0, 0 < (fderiv ℝ φ z).det := fun z hz => by
    have hL := ((hsmooth z hz).differentiableAt (by simp)).hasFDerivAt
    have him : Complex.imCLM.comp (fderiv ℝ φ z) = Complex.imCLM :=
      (Complex.imCLM.hasFDerivAt.comp z hL).unique Complex.imCLM.hasFDerivAt
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_stretch (hh.differentiable (by simp)) hnonneg hslope
      (hsq hz)
    have hre : (fderiv ℝ φ z 1).re = d := by
      have h1 : HasDerivAt (fun s : ℝ => (⟨s, z.im⟩ : ℂ)) 1 z.re := by
        simpa [Complex.mk_eq_add_mul_I] using
          (hasDerivAt_id z.re).ofReal_comp.add_const (z.im * Complex.I)
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re (hL.comp_hasDerivAt z.re h1)
      refine h2.unique (hd'.congr_of_eventuallyEq (.of_forall fun s => ?_))
      simp [φ, hnorm]
    have hdet : (fderiv ℝ φ z).det = d := by
      change LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) = d
      have h1 : (fderiv ℝ φ z 1).im = 0 := DFunLike.congr_fun him 1
      have h2 : (fderiv ℝ φ z Complex.I).im = 1 := DFunLike.congr_fun him Complex.I
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, h1, h2, hre]
    rwa [hdet]
  have hbij := bijOn_stretch (hh.differentiable (by simp)) hzero hnonneg hfour hslope
  have hre (z : ℂ) : (φ z).re =
      z.re + h √(z.re ^ 2 + z.im ^ 2) / √(z.re ^ 2 + z.im ^ 2) * z.re := by
    rw [← hnorm z.re z.im]
  have hinj : InjOn φ {0}ᶜ := fun z hz w hw he => by
    have h1 : z.im = w.im := show (φ z).im = (φ w).im from congrArg _ he
    have h2 := congrArg Complex.re he
    rw [hre, hre, ← h1] at h2
    exact Complex.ext ((hbij z.im).injOn (hsq hz) (by simpa [h1] using hsq hw) h2) h1
  have himage : φ '' {0}ᶜ = (Complex.ofReal '' Icc (-1) 1)ᶜ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨t, ht, hzt⟩
      have h1 := (hbij z.im).mapsTo (hsq hz) (congrArg Complex.im hzt).symm
      rw [← hre, ← hzt, Complex.ofReal_re] at h1
      exact h1.not_ge (abs_le.2 ht)
    · intro hw
      obtain ⟨x, hx, hxw⟩ := (hbij w.im).surjOn (a := w.re) fun h1 => by
        by_contra! h2
        exact hw ⟨w.re, abs_le.1 h2, Complex.ext rfl h1.symm⟩
      refine ⟨⟨x, w.im⟩, fun h1 => ?_, Complex.ext ((hre _).trans hxw) rfl⟩
      obtain ⟨rfl, h2⟩ : x = 0 ∧ w.im = 0 := Complex.ext_iff.1 h1
      simp [h2] at hx
  let L (z : ℂ) (hz : z ≠ 0) : ℂ ≃L[ℝ] ℂ :=
    (fderiv ℝ φ z).toContinuousLinearEquivOfDetNeZero (hdet z hz).ne'
  have hL (z : ℂ) (hz : z ≠ 0) : HasStrictFDerivAt φ (L z hz : ℂ →L[ℝ] ℂ) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hsmooth z hz).hasStrictFDerivAt (by simp)
  have hopen : IsOpenMap (({0}ᶜ : Set ℂ).domRestrict φ) := by
    refine IsOpenMap.of_nhds_le fun z => ?_
    have h1 : map (({0}ᶜ : Set ℂ).domRestrict φ) (𝓝 z) = map φ (map Subtype.val (𝓝 z)) := rfl
    rw [h1, map_nhds_subtype_val, isOpen_compl_singleton.nhdsWithin_eq z.2,
      (hL z z.2).map_nhds_eq_of_equiv]
    exact le_rfl
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv φ {0}ᶜ)
    (fun z hz => (hsmooth z hz).continuousAt.continuousWithinAt) hopen isOpen_compl_singleton,
    rfl, himage, fun z hz => (hsmooth z hz).contDiffWithinAt, fun w hw => ?_, hdet, fun z hz => ?_⟩
  · have h1 := OpenPartialHomeomorph.map_target _ hw
    exact (OpenPartialHomeomorph.contDiffAt_symm _ hw (hL _ h1).hasFDerivAt
      (hsmooth _ h1)).contDiffWithinAt
  · change φ z = z
    simp [hφ, hfour _ hz]

end FurtherProofs.InvolutiveCobordism
