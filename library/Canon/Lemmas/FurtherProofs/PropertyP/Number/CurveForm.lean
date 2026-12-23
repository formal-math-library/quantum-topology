/-
The three twisted holomorphic forms on the covering of a curve of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCover
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Number.HarmonicForm

/-!
# Twisted holomorphic forms on a curve of genus two

On the curve `y² = - ∏ (x - a)` of genus two let `v` be the square roots of three linear factors and
of a cubic one.  The forms `dx / (v l * v 3)` live on the covering by the roots.  They are
holomorphic, and the changes of the signs act on them as half turns act on the components `i`, `j`
and `k` of quaternions.  Every holomorphic form with the symmetry of one component is a multiple of
one of them: the quotient is a function on the curve with at most two simple poles, at two branch
points, so it is constant.

## Main definitions

* `FurtherProofs.PropertyP.quaternionSign`: the signs of the components.
* `FurtherProofs.PropertyP.coverForm`: the product `v l * v 3`.
* `FurtherProofs.PropertyP.coverCoord`: the function `x` on the covering.

## Main results

* `FurtherProofs.PropertyP.IsRealPart.exists_eq`: the forms with the symmetry of a component.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FloerAnalysis.Diag.Hyperelliptic

variable {g : ℕ} {r₀ : Curve g}

/-- The derivative of the first coordinate in the chart at a branch point has a simple zero. -/
theorem exists_le_deriv_fst (h : r₀ ∈ piece false) (hy : (coords false r₀).2 = 0) :
    ∃ c > 0, ∀ᶠ r in 𝓝 r₀, c * ‖(coords false r).2‖ ≤
      ‖deriv (fun z => (coords false ((chartAt ℂ r₀).symm z)).1) (chartAt ℂ r₀ r)‖ := by
  set φ := chartAt ℂ r₀
  have hφ := chart_mem_atlas ℂ r₀
  have hr : r₀ ∈ φ.source := mem_chart_source ℂ r₀
  set D := φ.target ∩ φ.symm ⁻¹' piece false
  have hD : IsOpen D := φ.isOpen_inter_preimage_symm (isOpen_piece false)
  have hD0 : ∀ r ∈ φ.source, r ∈ piece false → φ r ∈ D := fun r hr h =>
    ⟨φ.map_source hr, by rwa [mem_preimage, φ.left_inv hr]⟩
  have hd : DifferentiableOn ℂ (fun z => coords false (φ.symm z)) D :=
    differentiableOn_coords_symm hφ false
  have hXd := fun z hz => (hd.fst.differentiableAt (hD.mem_nhds hz) : DifferentiableAt ℂ _ z)
  have hYd := fun z hz => (hd.snd.differentiableAt (hD.mem_nhds hz) : DifferentiableAt ℂ _ z)
  set X : ℂ → ℂ := fun z => (coords false (φ.symm z)).1
  set Y : ℂ → ℂ := fun z => (coords false (φ.symm z)).2
  have h1 : ∀ z ∈ D, 2 * Y z * deriv Y z = deriv (poly g false) (X z) * deriv X z := fun z hz => by
    have h2 := (hYd z hz).hasDerivAt.fun_pow 2
    have h3 := (differentiable_poly g false (X z)).hasDerivAt.comp z (hXd z hz).hasDerivAt
    have h4 := h2.unique (h3.congr_of_eventuallyEq (by
      filter_upwards [hD.mem_nhds hz] with w hw using (coords_spec hw.2).1))
    simpa using h4
  have hz : φ r₀ ∈ D := hD0 r₀ hr h
  have hY0 : Y (φ r₀) = 0 := by simp only [Y, φ.left_inv hr, hy]
  have h2 : deriv Y (φ r₀) ≠ 0 := fun h0 => by
    have h3 := h1 _ hz
    rw [hY0, mul_zero, zero_mul, eq_comm, mul_eq_zero] at h3
    have h4 := h3.resolve_left (deriv_poly_ne_zero (by
      rw [← (coords_spec hz.2).1]
      exact (congrArg (· ^ 2) hY0).trans (zero_pow two_ne_zero)))
    refine deriv_coords_ne_zero hφ hz.1 hz.2 (HasDerivAt.deriv ?_)
    exact (h4 ▸ (hXd _ hz).hasDerivAt).prodMk (h0 ▸ (hYd _ hz).hasDerivAt)
  have h3 : ContinuousAt (fun z => ‖deriv Y z‖) (φ r₀) :=
    ((hd.snd.deriv hD).continuousOn.continuousAt (hD.mem_nhds hz)).norm
  have h4 : ContinuousAt (fun z => ‖deriv (poly g false) (X z)‖) (φ r₀) :=
    ((differentiable_poly g false).deriv.continuous.continuousAt.comp
      (hXd _ hz).continuousAt).norm
  set M := ‖deriv (poly g false) (X (φ r₀))‖ + 1
  have hM : 0 < M := by positivity
  have h5 : 0 < ‖deriv Y (φ r₀)‖ := norm_pos_iff.2 h2
  refine ⟨‖deriv Y (φ r₀)‖ / M, by positivity, ?_⟩
  filter_upwards [φ.open_source.mem_nhds hr, (isOpen_piece false).mem_nhds h,
    (φ.continuousAt hr).eventually (h3.eventually_const_lt (half_lt_self h5)),
    (φ.continuousAt hr).eventually (h4.eventually_lt_const (lt_add_one _))] with r hrs hrp h6 h7
  have h8 := congrArg norm (h1 _ (hD0 r hrs hrp))
  have h9 : Y (φ r) = (coords false r).2 := by simp only [Y, φ.left_inv hrs]
  rw [norm_mul, norm_mul, norm_mul, h9, Complex.norm_ofNat] at h8
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  nlinarith [norm_nonneg (coords false r).2, norm_nonneg (deriv X (φ r)),
    mul_le_mul_of_nonneg_left h6.le (norm_nonneg (coords false r).2),
    mul_le_mul_of_nonneg_right h7.le (norm_nonneg (deriv X (φ r)))]

/-- The derivative of the first coordinate in the chart at a point at infinity has a double pole. -/
theorem exists_sq_le_deriv_fst (h : r₀ ∉ piece false) : ∃ c > 0, ∀ᶠ r in 𝓝 r₀, r ∈ piece false →
    c * ‖(coords false r).1‖ ^ 2 ≤
      ‖deriv (fun z => (coords false ((chartAt ℂ r₀).symm z)).1) (chartAt ℂ r₀ r)‖ := by
  obtain ⟨ht, ht0⟩ := mem_piece_true_of_notMem h
  set φ := chartAt ℂ r₀
  have hφ := chart_mem_atlas ℂ r₀
  have hr : r₀ ∈ φ.source := mem_chart_source ℂ r₀
  set D := φ.target ∩ φ.symm ⁻¹' piece true
  have hD : IsOpen D := φ.isOpen_inter_preimage_symm (isOpen_piece true)
  have hD0 : ∀ r ∈ φ.source, r ∈ piece true → φ r ∈ D := fun r hr h =>
    ⟨φ.map_source hr, by rwa [mem_preimage, φ.left_inv hr]⟩
  have hd : DifferentiableOn ℂ (fun z => (coords true (φ.symm z)).1) D :=
    (differentiableOn_coords_symm hφ true).fst
  set W : ℂ → ℂ := fun z => (coords true (φ.symm z)).1
  have hz : φ r₀ ∈ D := hD0 r₀ hr ht
  have h0 : deriv W (φ r₀) ≠ 0 := deriv_fst_coords_ne_zero hφ hz.1 hz.2 (by
    rw [φ.left_inv hr]
    intro h0
    have h1 := (coords_spec ht).1
    rw [h0, ht0] at h1
    simp [poly, form] at h1)
  have h3 : ContinuousAt (fun z => ‖deriv W z‖) (φ r₀) :=
    ((hd.deriv hD).continuousOn.continuousAt (hD.mem_nhds hz)).norm
  have h5 : 0 < ‖deriv W (φ r₀)‖ := norm_pos_iff.2 h0
  refine ⟨‖deriv W (φ r₀)‖ / 2, half_pos h5, ?_⟩
  filter_upwards [φ.open_source.mem_nhds hr, (isOpen_piece true).mem_nhds ht,
    (φ.continuousAt hr).eventually (h3.eventually_const_lt (half_lt_self h5))] with r hrs hrp h6 hrf
  have h7 := hD0 r hrs hrp
  have h8 : φ r ∈ φ.target ∩ φ.symm ⁻¹' piece false :=
    ⟨φ.map_source hrs, by rwa [mem_preimage, φ.left_inv hrs]⟩
  have h9 : (fun z => (coords false (φ.symm z)).1) =ᶠ[𝓝 (φ r)] fun z => (W z)⁻¹ := by
    filter_upwards [hD.mem_nhds h7, (φ.isOpen_inter_preimage_symm (isOpen_piece false)).mem_nhds h8]
      with z hz hz'
    exact congrArg Prod.fst (coords_of_ne (by decide) hz.2 hz'.2).2
  have h10 := coords_of_ne (k := true) (k' := false) (by decide) hrp hrf
  have h11 : W (φ r) = (coords true r).1 := by simp only [W, φ.left_inv hrs]
  have h12 := (hd.differentiableAt (hD.mem_nhds h7)).hasDerivAt.fun_inv (h11 ▸ h10.1)
  rw [h9.deriv_eq, h12.deriv, h11, h10.2, norm_div, norm_neg, norm_pow, norm_inv, inv_pow,
    ← div_eq_mul_inv]
  gcongr

end FloerAnalysis.Diag.Hyperelliptic

open FloerAnalysis.Diag.Hyperelliptic

namespace FurtherProofs.PropertyP

/-- The signs by which the group of the changes of two signs acts on the components `i`, `j` and `k`
of quaternions. -/
def quaternionSign (g : Fin 2 → ℤˣ) : Fin 3 → ℤˣ := ![g 1, g 0, g 0 * g 1]

/-- The product of the roots `v l` and `v 3`, in affine coordinates: the first two roots determine
the scale. -/
def coverForm (l : Fin 3) (v : Fin 4 → ℂ) : ℂ :=
  v l.castSucc * v 3 / ((5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2) ^ 2

/-- The product under a change of the roots. -/
theorem coverForm_scaleLift {μ : ℂ} (hμ : μ ≠ 0) (g : Fin 2 → ℤˣ) (v : Fin 4 → ℂ) (l : Fin 3) :
    coverForm l (scaleLift μ g v) = (quaternionSign g l : ℤ) * coverForm l v := by
  have h1 : (5 * scaleLift μ g v 0 ^ 2 / 21 - scaleLift μ g v 1 ^ 2) / 2 =
      μ ^ 2 * ((5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2) := by
    rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (g 1) with h1 | h1 <;> simp [scaleLift, h0, h1] <;> ring
  have h2 : scaleLift μ g v l.castSucc * scaleLift μ g v 3 =
      (μ ^ 2) ^ 2 * ((quaternionSign g l : ℤ) * (v l.castSucc * v 3)) := by
    rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (g 1) with h1 | h1 <;> fin_cases l <;>
      simp [scaleLift, quaternionSign, h0, h1] <;> ring
  rw [coverForm, h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (pow_ne_zero 2 hμ)),
    coverForm, mul_div_assoc]

/-- The square of the product at the finite points. -/
theorem IsCurveLift.exists_ne_zero {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v)
    (hr : r ∈ piece false) : (5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2 ≠ 0 ∧ ∀ l, coverForm l v ^ 2 =
      curveFactor (coords false r).1 1 l.castSucc * curveFactor (coords false r).1 1 3 := by
  obtain ⟨p, q, hpq, hv, hr'⟩ := h
  obtain ⟨hf, -, hc, -⟩ := coords_of_eq_enc hpq hr'
  have hq := hf.1 hr
  have h1 : (5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2 = q := by
    rw [hv, hv]
    simp [curveFactor]
    ring
  refine ⟨h1 ▸ hq, fun l => ?_⟩
  rw [coverForm, h1, div_pow, mul_pow, hv, hv, hc hq]
  fin_cases l <;> simp [curveFactor] <;> field_simp

/-- The product does not depend on the roots on a sheet. -/
theorem IsCoverLift.coverForm_eq {p : curveRoots.Cover} {v v' : Fin 4 → ℂ} (h : IsCoverLift p v)
    (h' : IsCoverLift p v') (l : Fin 3) : coverForm l v' = coverForm l v := by
  obtain ⟨μ, hμ, rfl⟩ := h.exists_scaleLift h'
  rw [coverForm_scaleLift hμ]
  fin_cases l <;> simp [quaternionSign]

/-- The product has no zeros at the ordinary points. -/
theorem IsCoverLift.coverForm_ne_zero {p : curveRoots.Cover} {v : Fin 4 → ℂ} (h : IsCoverLift p v)
    (hp : curveRoots.proj p ∈ ordinary 2) (l : Fin 3) : coverForm l v ≠ 0 := fun h0 =>
  hp.2 (pow_eq_zero_iff two_ne_zero |>.1 (by
    have h1 := (h.1.exists_ne_zero hp.1).2 l
    rw [h0, zero_pow two_ne_zero] at h1
    rw [(coords_spec hp.1).1]
    refine (prod_curveFactor _ 1).symm.trans ?_
    rcases mul_eq_zero.1 h1.symm with h2 | h2 <;>
      exact Finset.prod_eq_zero (Finset.mem_univ _) h2))

/-! ### The function `x` on the covering -/

/-- The projection is locally biholomorphic. -/
theorem isLocalDiffeomorph_curveRoots_proj :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω curveRoots.proj :=
  RootData.isLocalHomeomorph_proj.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω

/-- The first affine coordinate on the covering. -/
def coverCoord (p : curveRoots.Cover) : ℂ := (coords false (curveRoots.proj p)).1

/-- The inverse of the projection near a point. -/
theorem exists_section_proj (p : curveRoots.Cover) : ∃ ψ : Curve 2 → curveRoots.Cover,
    ψ (curveRoots.proj p) = p ∧ ∀ᶠ r in 𝓝 (curveRoots.proj p),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ r ∧ curveRoots.proj (ψ r) = r := by
  have h := isLocalDiffeomorph_curveRoots_proj p
  refine ⟨h.localInverse, h.localInverse_left_inv h.localInverse_mem_target, ?_⟩
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with r hr
  exact ⟨(h.localInverse_contMDiffOn.contMDiffAt
    (h.localInverse_open_source.mem_nhds hr)).mdifferentiableAt (by simp),
    h.localInverse_right_inv hr⟩

/-- The projection is surjective. -/
theorem surjective_proj_curveRoots : Function.Surjective curveRoots.proj := fun r => by
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (curveRoots.toFun i r) two_pos
  exact ⟨⟨(r, z), hz⟩, rfl⟩

/-- The function `x` is holomorphic at the finite points. -/
theorem mdifferentiableAt_coverCoord {p : curveRoots.Cover} (hp : curveRoots.proj p ∈ piece false) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) coverCoord p := by
  have h1 := (isLocalDiffeomorph_curveRoots_proj.contMDiff p).mdifferentiableAt (by simp)
  have h2 := (mdifferentiableOn_coords false _ hp).mdifferentiableAt
    ((isOpen_piece false).mem_nhds hp)
  exact (ContinuousLinearMap.fst ℂ ℂ ℂ).mdifferentiableAt.comp p (h2.comp p h1)

/-- The function `x` is a coordinate at the ordinary points. -/
theorem mfderiv_coverCoord_ne_zero {p : curveRoots.Cover} (hp : curveRoots.proj p ∈ ordinary 2) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) coverCoord p ≠ 0 := by
  obtain ⟨σ, hσ, hσd, hσe⟩ := exists_section hp.1 hp.2
  obtain ⟨ψ, hψ, hψe⟩ := exists_section_proj p
  have h1 : ψ (σ (coords false (curveRoots.proj p)).1) = p := by rw [hσ, hψ]
  have h2 := mfderiv_ne_zero_of_section (x := coverCoord) (c := fun z => ψ (σ z))
    (z := (coords false (curveRoots.proj p)).1)
    (by rw [h1]; exact mdifferentiableAt_coverCoord hp.1)
    (MDifferentiableAt.comp _ (I' := 𝓘(ℂ)) (by rw [hσ]; exact hψe.self_of_nhds.1) hσd) (by
      have h3 := hσd.continuousAt
      rw [ContinuousAt, hσ] at h3
      filter_upwards [h3.eventually hψe, hσe] with z hz hz'
      rw [coverCoord, hz.2, hz'.2])
  rwa [h1] at h2

variable {u : Fin 3 → (p : curveRoots.Cover) → TangentSpace 𝓘(ℝ, ℂ) p}
  {a : Fin 3 → curveRoots.Cover → ℝ} {l : Fin 3}

/-! ### Forms with the symmetry of a component -/

/-- The form with the real part `a` is `F dx`, and the product of `F` with `coverForm l` is the
function `w` on the curve. -/
def IsCurveCoeff (u : Fin 3 → (p : curveRoots.Cover) → TangentSpace 𝓘(ℝ, ℂ) p)
    (a : Fin 3 → curveRoots.Cover → ℝ) (l : Fin 3) (F : curveRoots.Cover → ℂ) (w : Curve 2 → ℂ) :
    Prop :=
  ∀ p, curveRoots.proj p ∈ ordinary 2 → (∀ m, a m p = (F p * frameDeriv u m coverCoord p).re) ∧
    ∀ v, IsCoverLift p v → w (curveRoots.proj p) = F p * coverForm l v

/-- The coefficient of a real part with the symmetry of a component. -/
theorem IsRealPart.exists_isCurveCoeff (ha : IsRealPart u a)
    (hu : ∀ p (v : TangentSpace 𝓘(ℝ, ℂ) p), ∃ c : Fin 3 → ℝ, ∑ i, c i • u i p = v)
    (ht : IsTwist u pairTwist)
    (hal : ∀ g p m, a m (g • p) = (quaternionSign g l : ℤ) * a m p) :
    ∃ F w, IsCurveCoeff u a l F w := by
  have hF : ∀ p, ∃ F : ℂ, curveRoots.proj p ∈ ordinary 2 →
      ∀ m, a m p = (F * frameDeriv u m coverCoord p).re := fun p => by
    by_cases hp : curveRoots.proj p ∈ ordinary 2
    · obtain ⟨h, hh⟩ := ha ((RootData.continuous_proj.continuousAt.eventually
        ((isOpen_piece false).mem_nhds hp.1)).mono fun p' hp' => mdifferentiableAt_coverCoord hp')
        (mfderiv_coverCoord_ne_zero hp)
      exact ⟨h p, fun _ => hh.self_of_nhds.2⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose F hF using hF
  have hFg : ∀ g p, curveRoots.proj p ∈ ordinary 2 →
      F (g • p) = (quaternionSign g l : ℤ) * F p := fun g p hp => by
    refine eq_of_re_mul_eq (exists_sum_smul_frameDeriv_eq (hu (g • p))
      (mdifferentiableAt_coverCoord (p := g • p) hp.1)
      (mfderiv_coverCoord_ne_zero (p := g • p) hp)) fun m => ?_
    have h1 := (ht.isFrameIdentification g).frameDeriv_comp (x := p) (mem_univ p) m
      (f := coverCoord) (hasMFDerivAt_restrictScalars
        (mdifferentiableAt_coverCoord (p := g • p) hp.1)).mdifferentiableAt
    have h2 : frameDeriv u m coverCoord (g • p) = frameDeriv u m coverCoord p := h1.symm
    rw [← hF (g • p) hp m, h2, hal, hF p hp m, mul_assoc, ← Complex.re_ofReal_mul]
    push_cast
    rfl
  choose s hs using surjective_proj_curveRoots
  choose V hV using IsCoverLift.exists_eq
  refine ⟨F, fun r => F (s r) * coverForm l (V (s r)), fun p hp => ⟨hF p hp, fun v hv => ?_⟩⟩
  obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 (hs (curveRoots.proj p)).symm
  show F (s (curveRoots.proj p)) * coverForm l (V (s (curveRoots.proj p))) = _
  rw [← hg, hFg g p hp, (hv.smul g).coverForm_eq (hV _), coverForm_scaleLift one_ne_zero]
  have h1 : ((quaternionSign g l : ℤ) : ℂ) * (quaternionSign g l : ℤ) = 1 := by
    rcases Int.units_eq_one_or (quaternionSign g l) with h | h <;> simp [h]
  linear_combination F p * coverForm l v * h1

variable {F : curveRoots.Cover → ℂ} {w : Curve 2 → ℂ}

/-- The coefficient in a chart is bounded. -/
theorem IsCurveCoeff.exists_le (hF : IsCurveCoeff u a l F w) (ha : IsRealPart u a)
    (hu : ∀ p (v : TangentSpace 𝓘(ℝ, ℂ) p), ∃ c : Fin 3 → ℝ, ∑ i, c i • u i p = v)
    (p₀ : curveRoots.Cover) :
    ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 → ‖F p‖ *
      ‖deriv (fun z => (coords false ((chartAt ℂ (curveRoots.proj p₀)).symm z)).1)
        (chartAt ℂ (curveRoots.proj p₀) (curveRoots.proj p))‖ ≤ C := by
  set φ := chartAt ℂ (curveRoots.proj p₀)
  have hφ := chart_mem_atlas ℂ (curveRoots.proj p₀)
  set t : curveRoots.Cover → ℂ := fun p => φ (curveRoots.proj p)
  have hs : ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ φ.source :=
    RootData.continuous_proj.continuousAt.eventually
      (φ.open_source.mem_nhds (mem_chart_source ℂ (curveRoots.proj p₀)))
  have htd : ∀ p, curveRoots.proj p ∈ φ.source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) t p := fun p hp =>
    MDifferentiableAt.comp p (mdifferentiableAt_atlas hφ hp)
      ((isLocalDiffeomorph_curveRoots_proj.contMDiff p).mdifferentiableAt (by simp))
  have ht0 : ∀ p, curveRoots.proj p ∈ φ.source → mfderiv 𝓘(ℂ) 𝓘(ℂ) t p ≠ 0 := fun p hp => by
    obtain ⟨ψ, hψ, hψe⟩ := exists_section_proj p
    have h1 : ψ (φ.symm (t p)) = p := by rw [φ.left_inv hp, hψ]
    have h2 := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) hφ (φ.map_source hp)
    have h3 := mfderiv_ne_zero_of_section (x := t) (c := fun z => ψ (φ.symm z)) (z := t p)
      (by rw [h1]; exact htd p hp)
      (MDifferentiableAt.comp _ (I' := 𝓘(ℂ)) (by rw [φ.left_inv hp]; exact hψe.self_of_nhds.1) h2)
      (by
        have h4 := h2.continuousAt
        rw [ContinuousAt, φ.left_inv hp] at h4
        filter_upwards [h4.eventually hψe, φ.open_target.mem_nhds (φ.map_source hp)] with z hz hz'
        exact (congrArg φ hz.2).trans (φ.right_inv hz'))
    rwa [h1] at h3
  obtain ⟨h, hh⟩ := ha (hs.mono htd) (ht0 p₀ hs.self_of_nhds)
  refine ⟨‖h p₀‖ + 1, ?_⟩
  filter_upwards [hh, hs, hh.self_of_nhds.1.continuousAt.norm.eventually_lt_const (lt_add_one _)]
    with p h1 h2 h3 hp
  rw [← norm_mul]
  refine le_of_eq_of_le (congrArg norm (eq_of_re_mul_eq (exists_sum_smul_frameDeriv_eq (hu p)
    (htd p h2) (ht0 p h2)) fun m => ?_)) h3.le
  rw [← h1.2, (hF p hp).1 m, mul_assoc]
  have h4 : DifferentiableAt ℂ (fun z => (coords false (φ.symm z)).1) (t p) :=
    ((differentiableOn_coords_symm hφ false).differentiableAt
      ((φ.isOpen_inter_preimage_symm (isOpen_piece false)).mem_nhds
        ⟨φ.map_source h2, by rw [mem_preimage, φ.left_inv h2]; exact hp.1⟩)).fst
  have h5 : coverCoord =ᶠ[𝓝 p] fun p => (coords false (φ.symm (t p))).1 := by
    filter_upwards [RootData.continuous_proj.continuousAt.eventually
      (φ.open_source.mem_nhds h2)] with q hq
    rw [φ.left_inv hq, coverCoord]
  rw [← frameDeriv_comp_holomorphic h4 (htd p h2), frameDeriv, frameDeriv, h5.mfderiv_eq]
  rfl

/-- The size of the function on the curve. -/
theorem IsCurveCoeff.exists_norm_sq_eq (hF : IsCurveCoeff u a l F w) (ha : IsRealPart u a)
    (hu : ∀ p (v : TangentSpace 𝓘(ℝ, ℂ) p), ∃ c : Fin 3 → ℝ, ∑ i, c i • u i p = v)
    (r₀ : Curve 2) : ∃ C, ∀ᶠ r in 𝓝 r₀, r ∈ ordinary 2 → ∃ z : ℂ, ‖w r‖ ^ 2 = ‖z‖ ^ 2 *
      ‖curveFactor (coords false r).1 1 l.castSucc * curveFactor (coords false r).1 1 3‖ ∧
        ‖z‖ * ‖deriv (fun z => (coords false ((chartAt ℂ r₀).symm z)).1) (chartAt ℂ r₀ r)‖ ≤ C := by
  obtain ⟨p₀, rfl⟩ := surjective_proj_curveRoots r₀
  obtain ⟨C, hC⟩ := hF.exists_le ha hu p₀
  obtain ⟨ψ, hψ, hψe⟩ := exists_section_proj p₀
  have h1 := hψe.self_of_nhds.1.continuousAt
  rw [ContinuousAt, hψ] at h1
  refine ⟨C, ?_⟩
  filter_upwards [h1.eventually hC, hψe] with r h2 h3 hr
  rw [h3.2] at h2
  obtain ⟨v, hv⟩ := IsCoverLift.exists_eq (ψ r)
  have h4 := (hF (ψ r) (h3.2.symm ▸ hr)).2 v hv
  have h5 := (hv.1.exists_ne_zero (h3.2.symm ▸ hr.1)).2 l
  rw [h3.2] at h4 h5
  exact ⟨F (ψ r), by rw [h4, ← norm_pow, mul_pow, h5, norm_mul, norm_pow], h2 hr⟩

/-- The function on the curve is holomorphic at the ordinary points. -/
theorem IsCurveCoeff.mdifferentiableAt (hF : IsCurveCoeff u a l F w) (ha : IsRealPart u a)
    (hu : ∀ p (v : TangentSpace 𝓘(ℝ, ℂ) p), ∃ c : Fin 3 → ℝ, ∑ i, c i • u i p = v)
    {r : Curve 2} (hr : r ∈ ordinary 2) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w r := by
  obtain ⟨p₀, rfl⟩ := surjective_proj_curveRoots r
  obtain ⟨ψ, hψ, hψe⟩ := exists_section_proj p₀
  obtain ⟨v, hv, hvl⟩ := exists_isCoverLift p₀
  obtain ⟨h, hh⟩ := ha ((RootData.continuous_proj.continuousAt.eventually
    ((isOpen_piece false).mem_nhds hr.1)).mono fun p' hp' => mdifferentiableAt_coverCoord hp')
    (mfderiv_coverCoord_ne_zero hr)
  have h1 := hψe.self_of_nhds.1.continuousAt
  rw [ContinuousAt, hψ] at h1
  have h2 : w =ᶠ[𝓝 (curveRoots.proj p₀)] fun r => h (ψ r) * coverForm l (v r) := by
    filter_upwards [h1.eventually hh, h1.eventually hvl, hψe, (isOpen_ordinary 2).mem_nhds hr]
      with r h3 h4 h5 h6
    rw [h5.2] at h4
    have h7 : curveRoots.proj (ψ r) ∈ ordinary 2 := by rwa [h5.2]
    have h8 := (hF _ h7).2 _ h4
    rw [h5.2] at h8
    rw [h8]
    refine congrArg (· * coverForm l (v r)) (eq_of_re_mul_eq (exists_sum_smul_frameDeriv_eq
      (hu (ψ r)) (mdifferentiableAt_coverCoord h7.1) (mfderiv_coverCoord_ne_zero h7)) fun m => ?_)
    rw [← (hF _ h7).1 m, h3.2 m]
  have h3 : DifferentiableAt ℂ (coverForm l) (v (curveRoots.proj p₀)) := by
    have h4 := (hvl.self_of_nhds.1.exists_ne_zero hr.1).1
    unfold coverForm
    fun_prop (disch := exact pow_ne_zero 2 h4)
  exact ((MDifferentiableAt.comp _ (I' := 𝓘(ℂ)) (hψ.symm ▸ hh.self_of_nhds.1)
    hψe.self_of_nhds.1).mul (h3.mdifferentiableAt.comp _
      (hv.mdifferentiableAt (by simp)))).congr_of_eventuallyEq h2

/-- The branch points where a linear factor vanishes. -/
theorem exists_branchPoint (j : Fin 3) : ∃ e : Curve 2, e ∈ piece false ∧ (coords false e).2 = 0 ∧
    ∀ r ∈ piece false, (coords false r).2 = 0 →
      curveFactor (coords false r).1 1 j.castSucc = 0 → r = e := by
  have h1 : curveFactor (![-1, -3 / 5, -12 / 13] j) 1 j.castSucc = 0 ∧ ∀ x,
      curveFactor x 1 j.castSucc = 0 → x = ![-1, -3 / 5, -12 / 13] j := by
    fin_cases j <;> refine ⟨by norm_num [curveFactor], fun x hx => ?_⟩ <;>
      simp [curveFactor] at hx ⊢
    · linear_combination hx
    · linear_combination hx / 5
    · linear_combination -hx / 26
  obtain ⟨e, -, he, hec⟩ := exists_point (g := 2) (k := false)
    (c := (![-1, -3 / 5, -12 / 13] j, 0)) (by
      rw [zero_pow two_ne_zero]
      exact ((prod_curveFactor _ 1).symm.trans
        (Finset.prod_eq_zero (Finset.mem_univ _) h1.1)).symm)
  exact ⟨e, he, by rw [hec], fun r hr hy h => eq_of_coords_eq he hr (by rw [hec, ← h1.2 _ h, ← hy])⟩

/-- **The forms with the symmetry of a component** are the multiples of one form. -/
theorem IsRealPart.exists_eq (ha : IsRealPart u a)
    (hu : ∀ p (v : TangentSpace 𝓘(ℝ, ℂ) p), ∃ c : Fin 3 → ℝ, ∑ i, c i • u i p = v)
    (ht : IsTwist u pairTwist)
    (hal : ∀ g p m, a m (g • p) = (quaternionSign g l : ℤ) * a m p) :
    ∃ c : ℂ, ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v → ∀ m,
      a m p = (c / coverForm l v * frameDeriv u m coverCoord p).re := by
  obtain ⟨F, w, hw⟩ := ha.exists_isCurveCoeff hu ht hal
  have hc : ∀ {r : Curve 2}, r ∈ piece false → ContinuousAt (coords false) r := fun hr =>
    (continuousOn_coords false).continuousAt ((isOpen_piece false).mem_nhds hr)
  have hK := hw.exists_norm_sq_eq ha hu
  choose e he hey hee using exists_branchPoint
  set G : Curve 2 → ℂ := fun r =>
    curveFactor (coords false r).1 1 l.castSucc * curveFactor (coords false r).1 1 3
  -- the other factors
  set H : Curve 2 → ℂ := fun r => curveFactor (coords false r).1 1 (l + 1).castSucc *
    curveFactor (coords false r).1 1 (l + 2).castSucc
  have hGH : ∀ r ∈ piece false, (coords false r).2 ^ 2 = G r * H r := fun r hr => by
    rw [(coords_spec hr).1]
    refine (prod_curveFactor _ 1).symm.trans ?_
    rw [Fin.prod_univ_four]
    fin_cases l <;> simp [G, H] <;> ring
  have hcf : ∀ m, Continuous fun x => curveFactor x 1 m := fun m => by
    fin_cases m <;> simp [curveFactor] <;> fun_prop
  have hcont : ∀ {r}, r ∈ piece false → ContinuousAt G r ∧ ContinuousAt H r := fun hr =>
    ⟨((hcf _).continuousAt.comp (hc hr).fst).mul ((hcf _).continuousAt.comp (hc hr).fst),
      ((hcf _).continuousAt.comp (hc hr).fst).mul ((hcf _).continuousAt.comp (hc hr).fst)⟩
  obtain ⟨c, hc⟩ := exists_eq_of_poles le_rfl (he (l + 1)) (hey (l + 1)) (he (l + 2)) (hey (l + 2))
    (fun r hr => hw.mdifferentiableAt ha hu hr) (fun r hr hy => by
      obtain ⟨C, hC⟩ := hK r
      obtain ⟨c, hc0, hc1⟩ := exists_le_deriv_fst hr hy
      set δ := ‖H r‖ / 2
      have h1 : 0 ≤ δ := by positivity
      refine ⟨1 + (C / c) ^ 2 * (‖G r‖ + 1) + (C / c) ^ 2 / δ, ?_⟩
      have h2 : ∀ᶠ q in 𝓝 r, δ ≤ ‖H q‖ := by
        rcases h1.eq_or_lt with h | h
        · exact Eventually.of_forall fun q => h ▸ norm_nonneg _
        · have h0 : 0 < ‖H r‖ / 2 := h
          exact ((hcont hr).2.norm.eventually_const_lt (half_lt_self (by linarith))).mono
            fun q hq => hq.le
      filter_upwards [hC, hc1, h2, (hcont hr).1.norm.eventually_lt_const (lt_add_one _)]
        with q h3 h4 h5 h6 hq
      obtain ⟨z, hz, hz'⟩ := h3 hq
      have h7 : ‖z‖ * ‖(coords false q).2‖ ≤ C / c := by
        rw [le_div_iff₀ hc0]
        nlinarith [mul_le_mul_of_nonneg_left h4 (norm_nonneg z)]
      have h8 : ‖w q‖ ^ 2 * ‖H q‖ ≤ (C / c) ^ 2 := by
        rw [hz, mul_assoc, ← norm_mul, ← hGH q hq.1, norm_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h7 2
      have h9 : 0 ≤ (C / c) ^ 2 / δ := by positivity
      refine ⟨?_, fun hr₁ hr₂ => ?_⟩
      · have h10 : ‖(coords false q).2 * w q‖ ^ 2 ≤ (C / c) ^ 2 * (‖G r‖ + 1) := by
          rw [norm_mul, mul_pow, hz, ← mul_assoc, ← mul_pow, mul_comm ‖(coords false q).2‖]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h7 2) h6.le (by positivity)
            (by positivity)
        nlinarith [sq_nonneg (‖(coords false q).2 * w q‖ - 1)]
      · have h10 : 0 < δ := half_pos (norm_pos_iff.2 (mul_ne_zero
          (fun h => hr₁ (hee _ r hr hy h)) fun h => hr₂ (hee _ r hr hy h)))
        have h11 : ‖w q‖ ^ 2 ≤ (C / c) ^ 2 / δ := by
          rw [le_div_iff₀ h10]
          exact (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans h8
        nlinarith [sq_nonneg (‖w q‖ - 1), mul_nonneg (sq_nonneg (C / c)) (norm_nonneg (G r)),
          sq_nonneg (C / c)]) (fun r hr => by
      obtain ⟨C, hC⟩ := hK r
      obtain ⟨c, hc0, hc1⟩ := exists_sq_le_deriv_fst hr
      obtain ⟨ht, ht0⟩ := mem_piece_true_of_notMem hr
      set E : Curve 2 → ℂ := fun q =>
        curveFactor 1 (coords true q).1 l.castSucc * curveFactor 1 (coords true q).1 3
      have h1 : ContinuousAt E r := by
        have h2 : ∀ m, Continuous fun x => curveFactor 1 x m := fun m => by
          fin_cases m <;> simp [curveFactor] <;> fun_prop
        have h3 := ((continuousOn_coords true).continuousAt ((isOpen_piece true).mem_nhds ht)).fst
        exact ((h2 _).continuousAt.comp h3).mul ((h2 _).continuousAt.comp h3)
      refine ⟨1 + (C / c) ^ 2 * (‖E r‖ + 1), ?_⟩
      filter_upwards [hC, hc1, (isOpen_piece true).mem_nhds ht,
        h1.norm.eventually_lt_const (lt_add_one _)] with q h3 h4 h5 h6 hq
      obtain ⟨z, hz, hz'⟩ := h3 hq
      replace hz : ‖w q‖ ^ 2 = ‖z‖ ^ 2 * ‖G q‖ := hz
      obtain ⟨h7, h8⟩ := coords_of_ne (k := true) (k' := false) (by decide) h5 hq.1
      have h9 : G q = ((coords false q).1 ^ 2) ^ 2 * E q := by
        simp only [G, E, h8]
        fin_cases l <;> simp [curveFactor] <;> field_simp
      have h10 : ‖z‖ * ‖(coords false q).1 ^ 2‖ ≤ C / c := by
        rw [le_div_iff₀ hc0, norm_pow]
        nlinarith [mul_le_mul_of_nonneg_left (h4 hq.1) (norm_nonneg z)]
      have h11 : ‖w q‖ ^ 2 ≤ (C / c) ^ 2 * (‖E r‖ + 1) := by
        rw [hz, h9, norm_mul, norm_pow, ← mul_assoc, ← mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h10 2) h6.le (by positivity)
          (by positivity)
      nlinarith [sq_nonneg (‖w q‖ - 1)])
  refine ⟨c, fun p hp v hv m => ?_⟩
  rw [(hw p hp).1 m, ← hc _ hp, (hw p hp).2 v hv,
    mul_div_cancel_right₀ _ (hv.coverForm_ne_zero hp l)]

end FurtherProofs.PropertyP
