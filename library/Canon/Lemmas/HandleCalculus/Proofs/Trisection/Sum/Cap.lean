/-
The conformal map of a half space onto the punctured ball.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftShrink
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.HalfBall
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Caps

For a unit vector `e` the map `x ↦ e + 2 refl (inv (x + e))` carries the half space `0 ≤ ⟪x, e⟫`
onto the unit ball without `e`, the origin to `-e`, the ball of radius one to the lower half
ball, and it turns the inversion in the unit sphere into the reflection in the equator.  So a
domain which is the ball below a height has at `-e` a half chart which is this map near the half
ball of radius two, and every half chart can be moved to it.

## Main definitions

* `HandleCalculus.cap e`: the map.
* `HandleCalculus.IsCapDomain e R`: `R` is in the unit ball and is the ball below height `99/100`.

## Main results

* `HandleCalculus.exists_capped`: every half chart is the cap after a diffeomorphism.
-/

open Set Function Filter Metric Manifold Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}

/-- The reflection in the hyperplane orthogonal to `e`. -/
def equatorReflection (e : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ e)ᗮ.reflection

/-- The reflection by coordinates. -/
theorem equatorReflection_apply (he : ‖e‖ = 1) (x : E) :
    equatorReflection e x = x - (2 * ⟪e, x⟫) • e := by
  rw [equatorReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp [he]
  module

/-- The reflection negates the height. -/
theorem inner_equatorReflection (he : ‖e‖ = 1) (x : E) :
    ⟪e, equatorReflection e x⟫ = -⟪e, x⟫ := by
  rw [equatorReflection_apply he, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    he]
  ring

/-- The map of the half space onto the punctured ball. -/
def cap (e x : E) : E :=
  e + (2 / ‖x + e‖ ^ 2) • equatorReflection e (x + e)

omit [InnerProductSpace ℝ E] in
/-- The denominator is positive off the pole. -/
theorem norm_add_sq_pos {x : E} (hx : x ≠ -e) : 0 < ‖x + e‖ ^ 2 :=
  pow_pos (norm_pos_iff.2 fun h => hx (eq_neg_of_add_eq_zero_left h)) 2

/-- The denominator by coordinates. -/
theorem norm_add_sq_eq (he : ‖e‖ = 1) (x : E) :
    ‖x + e‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪e, x⟫ + 1 := by
  rw [norm_add_sq_real, he, real_inner_comm]
  ring

/-- The origin goes to the south pole. -/
theorem cap_zero (he : ‖e‖ = 1) : cap e 0 = -e := by
  rw [cap, zero_add, he, equatorReflection_apply he, real_inner_self_eq_norm_sq, he]
  module

/-- The height of a value. -/
theorem inner_cap (he : ‖e‖ = 1) {x : E} (hx : x ≠ -e) :
    ⟪e, cap e x⟫ = (‖x‖ ^ 2 - 1) / ‖x + e‖ ^ 2 := by
  have hd := (norm_add_sq_pos hx).ne'
  rw [cap, inner_add_right, inner_smul_right, inner_equatorReflection he, inner_add_right,
    real_inner_self_eq_norm_sq, he, eq_div_iff hd, add_mul, one_pow, one_mul, norm_add_sq_eq he]
  rw [norm_add_sq_eq he] at hd
  field_simp
  ring

/-- The length of a value. -/
theorem norm_cap_sq (he : ‖e‖ = 1) {x : E} (hx : x ≠ -e) :
    ‖cap e x‖ ^ 2 = 1 - 4 * ⟪e, x⟫ / ‖x + e‖ ^ 2 := by
  have hd := (norm_add_sq_pos hx).ne'
  rw [cap, norm_add_sq_real, inner_smul_right, norm_smul, LinearIsometryEquiv.norm_map,
    inner_equatorReflection he, inner_add_right, real_inner_self_eq_norm_sq, he, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The half space is exactly what goes into the ball. -/
theorem norm_cap_le_one_iff (he : ‖e‖ = 1) {x : E} (hx : x ≠ -e) :
    ‖cap e x‖ ≤ 1 ↔ 0 ≤ ⟪e, x⟫ := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_cap_sq he hx, sub_le_self_iff,
    div_nonneg_iff]
  have hd := norm_add_sq_pos hx
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> linarith
  · intro h
    exact Or.inl ⟨by linarith, hd.le⟩

/-- The value is never the north pole. -/
theorem cap_ne {x : E} (hx : x ≠ -e) : cap e x ≠ e := by
  intro h
  rw [cap, add_eq_left, smul_eq_zero] at h
  rcases h with h | h
  · rcases div_eq_zero_iff.1 h with h | h
    · norm_num at h
    · exact (norm_add_sq_pos hx).ne' h
  · exact hx (eq_neg_of_add_eq_zero_left ((map_eq_zero_iff _
      (equatorReflection e).injective).1 h))

/-- The inverse is the conjugate by the antipodal map. -/
theorem cap_neg_cap {x : E} (hx : x ≠ -e) : cap e (-cap e x) = -x := by
  have hd := (norm_add_sq_pos hx).ne'
  have hn : ‖x + e‖ ≠ 0 := fun h => hd (by rw [h]; norm_num)
  have h1 : -cap e x + e = -((2 / ‖x + e‖ ^ 2) • equatorReflection e (x + e)) := by
    rw [cap]; abel
  have h2 : ‖-cap e x + e‖ ^ 2 = 4 / ‖x + e‖ ^ 2 := by
    rw [h1, norm_neg, norm_smul, LinearIsometryEquiv.norm_map, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [cap, h2, h1, map_neg, map_smul, equatorReflection, Submodule.reflection_reflection,
    smul_neg, smul_smul, show 2 / (4 / ‖x + e‖ ^ 2) * (2 / ‖x + e‖ ^ 2) = 1 by field_simp; ring,
    one_smul]
  abel

/-- A value is not the antipode of the pole. -/
theorem neg_cap_ne {x : E} (hx : x ≠ -e) : -cap e x ≠ -e := fun h =>
  cap_ne hx (neg_injective h)

/-- The map is injective off the pole. -/
theorem cap_injOn : InjOn (cap e) {x | x ≠ -e} := fun x hx y hy h => by
  have := cap_neg_cap hx
  rwa [h, cap_neg_cap hy, neg_inj, eq_comm] at this

/-- The inversion becomes the reflection. -/
theorem cap_inv_smul (he : ‖e‖ = 1) {x : E} (hx : x ≠ 0) (hx' : x ≠ -e) :
    cap e ((‖x‖ ^ 2)⁻¹ • x) = equatorReflection e (cap e x) := by
  have hs : ‖x‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.2 hx) 2).ne'
  have hd := (norm_add_sq_pos hx').ne'
  have h1 : ‖(‖x‖ ^ 2)⁻¹ • x + e‖ ^ 2 = ‖x + e‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [norm_add_sq_eq he, norm_add_sq_eq he, norm_smul, inner_smul_right, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (sq_nonneg _), mul_pow]
    field_simp
    ring
  have h2 : ∀ z, equatorReflection e z = z - (2 * ⟪e, z⟫) • e := equatorReflection_apply he
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [cap, cap, h1, map_add, map_smul, h2 e, hee]
  simp only [h2, inner_add_right, inner_smul_right, inner_sub_right, hee]
  rw [norm_add_sq_eq he] at hd ⊢
  match_scalars
  · field_simp
    ring
  · field_simp

/-- The map is smooth off the pole. -/
theorem contDiffAt_cap {x : E} (hx : x ≠ -e) : ContDiffAt ℝ ∞ (cap e) x := by
  have h : ContDiff ℝ ∞ fun y : E => y + e := contDiff_id.add contDiff_const
  exact contDiffAt_const.add ((contDiffAt_const.div (h.norm_sq ℝ).contDiffAt
    (norm_add_sq_pos hx).ne').smul
      ((equatorReflection e).toContinuousLinearEquiv.contDiff.comp h).contDiffAt)

/-- The heights of the values are far from the north pole for small arguments. -/
theorem inner_cap_le (he : ‖e‖ = 1) {x : E} (h1 : -(4 / 5) ≤ ⟪e, x⟫) (h2 : ‖x‖ < 6) :
    ⟪e, cap e x⟫ ≤ 99 / 100 := by
  have hx : x ≠ -e := fun h => by
    rw [h, inner_neg_right, real_inner_self_eq_norm_sq, he] at h1
    norm_num at h1
  rw [inner_cap he hx, div_le_iff₀ (norm_add_sq_pos hx), norm_add_sq_eq he]
  nlinarith [norm_nonneg x]

variable [FiniteDimensional ℝ E]

/-- The differential is bijective off the pole. -/
theorem bijective_fderiv_cap {x : E} (hx : x ≠ -e) :
    Bijective (fderiv ℝ (cap e) x) := by
  have hev : (fun y => cap e (-cap e y)) =ᶠ[𝓝 x] fun y => -y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact cap_neg_cap hy
  have h1 := ((contDiffAt_cap (neg_cap_ne hx)).differentiableAt (by simp)).hasFDerivAt.comp x
    ((contDiffAt_cap hx).differentiableAt (by simp)).hasFDerivAt.neg
  have h2 := (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id x).neg
  have hinj : Injective (fderiv ℝ (cap e) x) := fun v w hvw => by
    have hv := DFunLike.congr_fun h2 v
    have hw := DFunLike.congr_fun h2 w
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at hv hw
    rw [hvw, hw] at hv
    simpa using hv.symm
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (cap e) x : E →ₗ[ℝ] E)) hinj⟩

/-- A smooth increasing function which is the identity from `-1 / 4` on and stays above
`-4 / 5` down to `-6`. -/
theorem exists_squash : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧
    (∀ t, -(1 / 4) ≤ t → τ t = t) ∧ (∀ t, t ≤ 0 → t ≤ τ t ∧ τ t ≤ 0) ∧
    ∀ t, -6 ≤ t → -(4 / 5) ≤ τ t := by
  set S : ℝ → ℝ := fun u => Real.smoothTransition (4 * u - 1)
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hSc : Continuous S := hS.continuous
  set H : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, S u
  have hH : ∀ s, HasDerivAt H (S s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hSc.intervalIntegrable _ _)
      (hSc.stronglyMeasurableAtFilter _ _) hSc.continuousAt
  have hHs : ContDiff ℝ ∞ H := contDiff_infty_iff_deriv.2
    ⟨fun s => (hH s).differentiableAt, by rw [funext fun s => (hH s).deriv]; exact hS⟩
  set τ : ℝ → ℝ := fun t => t + 19 / 20 * H (-t)
  have hd : ∀ t, HasDerivAt τ (1 - 19 / 20 * S (-t)) t := fun t => by
    refine ((hasDerivAt_id t).add (((hH (-t)).comp t (hasDerivAt_neg t)).const_mul
      (19 / 20 : ℝ))).congr_deriv ?_
    ring
  have hS1 : ∀ u, S u ≤ 1 := fun u => Real.smoothTransition.le_one _
  have hS0 : ∀ u, 0 ≤ S u := fun u => Real.smoothTransition.nonneg _
  have hzero : ∀ u : ℝ, u ≤ 1 / 4 → S u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hH0 : ∀ s : ℝ, s ≤ 1 / 4 → H s = 0 := fun s hs => by
    refine (intervalIntegral.integral_congr fun u hu => hzero u ?_).trans
      intervalIntegral.integral_zero
    exact (mem_uIcc.1 hu).elim (fun h => h.2.trans hs) fun h => h.2.trans (by norm_num)
  have hmono : StrictMono τ := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]
    linarith [hS1 (-t)]
  have hid : ∀ t, -(1 / 4) ≤ t → τ t = t := fun t ht => by
    simp [τ, hH0 (-t) (by linarith)]
  refine ⟨τ, contDiff_id.add (contDiff_const.mul (hHs.comp contDiff_neg)),
    fun t => by rw [(hd t).deriv]; linarith [hS1 (-t)], hid, fun t ht => ⟨?_, ?_⟩,
    fun t ht => ?_⟩
  · have h : 0 ≤ H (-t) :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => hS0 u
    simp only [τ]
    linarith
  · exact (hmono.monotone ht).trans (hid 0 (by norm_num)).le
  · refine le_trans ?_ (hmono.monotone ht)
    have h : (11 : ℝ) / 2 ≤ H 6 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hSc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2 : ℝ))
        (hSc.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) 6)
      have h1 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), S u :=
        intervalIntegral.integral_nonneg (by norm_num) fun u _ => hS0 u
      have h2 : (∫ u in (1 / 2 : ℝ)..6, S u) = 11 / 2 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu => ?_,
          intervalIntegral.integral_const]
        · norm_num
        · rw [uIcc_of_le (by norm_num)] at hu
          exact Real.smoothTransition.one_of_one_le (by linarith [hu.1])
      show (11 : ℝ) / 2 ≤ ∫ u in (0 : ℝ)..6, S u
      linarith
    simp only [τ, neg_neg]
    linarith

/-- A domain in the unit ball which is the ball below height `99 / 100`. -/
structure IsCapDomain (e : E) (R : Set E) : Prop where
  /-- It lies in the ball. -/
  subset : R ⊆ closedBall 0 1
  /-- Below the height it is the ball. -/
  mem_iff : ∀ y, ⟪e, y⟫ ≤ 99 / 100 → (y ∈ R ↔ ‖y‖ ≤ 1)

/-- A cap domain has a half chart which is the cap near the half ball of radius two. -/
theorem IsCapDomain.exists_halfChart (he : ‖e‖ = 1) {R : Set E} (hR : IsCapDomain e R) :
    ∃ b, IsHalfChart (innerSL ℝ e) R b ∧
      ∀ x, -(1 / 4) ≤ ⟪e, x⟫ → ‖x‖ ≤ 2 → b x = cap e x := by
  obtain ⟨τ, hτ, hτd, hτid, hτle, hτlow⟩ := exists_squash
  set w : E → E := fun x => softShrink 6 ((1 / 6 : ℝ) • x)
  set σ : E → E := fun x => w x + (τ ⟪e, w x⟫ - ⟪e, w x⟫) • e
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hσi : ∀ x, ⟪e, σ x⟫ = τ ⟪e, w x⟫ := fun x => by
    simp only [σ, inner_add_right, inner_smul_right, hee]
    ring
  have hw : ∀ x, ‖w x‖ < 6 := fun x => norm_softShrink_lt (by norm_num) _
  have hwi : ∀ x, -6 ≤ ⟪e, w x⟫ := fun x => by
    have := abs_le.1 ((abs_real_inner_le_norm e (w x)).trans
      (by rw [he, one_mul]))
    linarith [this.1, hw x]
  have hlow : ∀ x, -(4 / 5) ≤ ⟪e, σ x⟫ := fun x => by rw [hσi]; exact hτlow _ (hwi x)
  have hpole : ∀ x, σ x ≠ -e := fun x h => by
    have := hlow x
    rw [h, inner_neg_right, hee] at this
    norm_num at this
  have hnorm : ∀ x, ‖σ x‖ < 6 := fun x => by
    refine lt_of_le_of_lt ?_ (hw x)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, inner_smul_right,
      real_inner_comm e (w x), norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    rcases le_total ⟪e, w x⟫ 0 with h | h
    · nlinarith [hτle _ h]
    · rw [hτid _ (le_trans (by norm_num) h)]
      simp
  have hτs : StrictMono τ := strictMono_of_deriv_pos hτd
  have hσs : ∀ x, 0 ≤ ⟪e, σ x⟫ ↔ 0 ≤ ⟪e, x⟫ := fun x => by
    have h0 : τ 0 = 0 := hτid 0 (by norm_num)
    rw [hσi, show (0 : ℝ) ≤ τ ⟪e, w x⟫ ↔ τ 0 ≤ τ ⟪e, w x⟫ by rw [h0], hτs.le_iff_le]
    simp only [w, softShrink, inner_smul_right]
    rw [mul_nonneg_iff_of_pos_left (softFactor_pos (by norm_num) _),
      mul_nonneg_iff_of_pos_left (by norm_num)]
  have hws : ContDiff ℝ ∞ w := (contDiff_softShrink 6).comp (contDiff_id.const_smul _)
  have hσc : ContDiff ℝ ∞ σ :=
    hws.add (((hτ.comp (contDiff_const.inner ℝ hws)).sub (contDiff_const.inner ℝ hws)).smul
      contDiff_const)
  have hwinj : Injective w := fun x y h =>
    smul_right_injective E (by norm_num : (1 / 6 : ℝ) ≠ 0) (softShrink_injective (by norm_num) h)
  have hσinj : Injective σ := fun x y h => by
    have h1 := congrArg (fun v => ⟪e, v⟫) h
    simp only [hσi] at h1
    simp only [σ, hτs.injective h1] at h
    exact hwinj (add_right_cancel h)
  have hwd : ∀ x, Bijective (fderiv ℝ w x) := fun x => by
    have hl := isLocalDiffeomorph_softShrink (E := E) (ρ := 6) (by norm_num) ((1 / 6 : ℝ) • x)
    rw [show w = softShrink 6 ∘ fun x : E => (1 / 6 : ℝ) • x from rfl,
      fderiv_comp x (f := fun x : E => (1 / 6 : ℝ) • x)
        ((contDiff_softShrink 6).differentiable (by simp) _)
        (differentiableAt_fun_id.fun_const_smul _), fderiv_fun_const_smul differentiableAt_fun_id,
      fderiv_fun_id,
      ← mfderiv_eq_fderiv]
    exact ((hl.mfderivToContinuousLinearEquiv (by simp)).bijective).comp
      (MulAction.bijective₀ (by norm_num : (1 / 6 : ℝ) ≠ 0))
  have hσd : ∀ x, Injective (fderiv ℝ σ x) := fun x => by
    have hw' := (hws.differentiable (by simp) x).hasFDerivAt
    have hi := (innerSL ℝ e).hasFDerivAt.comp x hw'
    have h := hw'.add ((((hτ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hi).sub
      hi).smul_const e)
    rw [(show HasFDerivAt σ _ x from h).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := congrArg (fun z => ⟪e, z⟫) hv
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, comp_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_right, inner_smul_right, hee, inner_zero_right, mul_one] at h1
    rcases mul_eq_zero.1 (by linarith :
      deriv τ ⟪e, w x⟫ * ⟪e, fderiv ℝ w x v⟫ = 0) with h1 | h1
    · exact absurd h1 (hτd _).ne'
    · refine (injective_iff_map_eq_zero _).1 (hwd x).1 v ?_
      simpa [h1] using hv
  refine ⟨cap e ∘ σ, ⟨?_, fun x y h => hσinj (cap_injOn (hpole x) (hpole y) h), fun x => ?_,
    fun x => ?_⟩, fun x hx hx2 => ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun x => (contDiffAt_cap (hpole x)).comp x hσc.contDiffAt
  · rw [fderiv_comp x ((contDiffAt_cap (hpole x)).differentiableAt (by simp))
      (hσc.differentiable (by simp) x)]
    exact (bijective_fderiv_cap (hpole x)).comp ⟨hσd x, LinearMap.surjective_of_injective
      (f := (fderiv ℝ σ x : E →ₗ[ℝ] E)) (hσd x)⟩
  · rw [comp_apply, hR.mem_iff _ (inner_cap_le he (hlow x) (hnorm x)),
      norm_cap_le_one_iff he (hpole x), hσs]
    rfl
  · have hwx : w x = x := by
      have hn : ‖(1 / 6 : ℝ) • x‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      simp only [w, softShrink, softFactor_eq 6 hn, smul_smul]
      norm_num
    simp [σ, hwx, hτid _ hx]

omit [FiniteDimensional ℝ E] in
/-- A diffeomorphism carries half charts to half charts. -/
theorem IsHalfChart.image {ℓ : E →L[ℝ] ℝ} {P : Set E} {a : E → E} (ha : IsHalfChart ℓ P a)
    (Ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) : IsHalfChart ℓ (Ψ '' P) (Ψ ∘ a) where
  contDiff := Ψ.contMDiff.contDiff.comp ha.contDiff
  injective := Ψ.injective.comp ha.injective
  bijective x := by
    rw [fderiv_comp x (Ψ.contMDiff.contDiff.differentiable (by simp) _)
      (ha.contDiff.differentiable (by simp) _), ← mfderiv_eq_fderiv]
    exact ((Ψ.isLocalDiffeomorph (a x)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (ha.bijective x)
  mem_iff x := Ψ.injective.mem_set_image.trans (ha.mem_iff x)

/-- **Capping.**  If a domain with connected frontier and half charts at all frontier points is
diffeomorphic to a cap domain with a symmetry which fixes the axis and reverses orientation, any
half chart of it becomes the cap near the half ball of radius two. -/
theorem exists_capped (he : ‖e‖ = 1) {P R : Set E} (hR : IsCapDomain e R)
    (hchart : ∀ x ∈ frontier P, ∃ b, IsHalfChart (innerSL ℝ e) P b ∧ b 0 = x)
    (hconn : IsPreconnected (frontier P)) {ρ : E ≃ₗᵢ[ℝ] E} (hρ : ∀ y, ρ y ∈ R ↔ y ∈ R)
    (hρd : LinearMap.det (ρ.toLinearEquiv : E →ₗ[ℝ] E) < 0)
    (Ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hΨ : Ψ '' P = R) {a : E → E}
    (ha : IsHalfChart (innerSL ℝ e) P a) :
    ∃ G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, G '' P = R ∧
      ∀ x, -(1 / 4) ≤ ⟪e, x⟫ → ‖x‖ ≤ 2 → G (a x) = cap e x := by
  obtain ⟨b, hb, hbe⟩ := hR.exists_halfChart he
  have hle : ‖innerSL ℝ e‖ * ‖e‖ ≤ 1 := by simp [he]
  have hℓ : innerSL ℝ e e = 1 := by simp [he]
  have key : ∀ Φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, Φ '' P = R →
      0 < (fderiv ℝ (Φ ∘ a) 0).det * (fderiv ℝ b 0).det →
      ∃ G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, G '' P = R ∧
        ∀ x, -(1 / 4) ≤ ⟪e, x⟫ → ‖x‖ ≤ 2 → G (a x) = cap e x := by
    intro Φ hΦ hdet
    have hΦa := ha.image Φ
    rw [hΦ] at hΦa
    have hfr : frontier R = Φ '' frontier P := by
      rw [← hΦ]
      exact (Φ.toHomeomorph.image_frontier P).symm
    have hchartR : ∀ y ∈ frontier R, ∃ c, IsHalfChart (innerSL ℝ e) R c ∧ c 0 = y := by
      rw [hfr]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hchart x hx
      exact ⟨Φ ∘ c, hΦ ▸ hc.image Φ, rfl⟩
    have hconnR : IsPreconnected (frontier R) :=
      hfr ▸ hconn.image _ Φ.continuous.continuousOn
    have hmove : ∀ (Q : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E), Q '' R = R →
        0 < (fderiv ℝ (Q ∘ Φ ∘ a) 0).det → 0 < (fderiv ℝ (Q ∘ b) 0).det →
        ∃ G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, G '' P = R ∧
          ∀ x, -(1 / 4) ≤ ⟪e, x⟫ → ‖x‖ ≤ 2 → G (a x) = cap e x := by
      intro Q hQ h1 h2
      obtain ⟨F, hF, hFe⟩ := exists_isDomainMove_eqOn hℓ hle hchartR hconnR
        (hQ ▸ hΦa.image Q) (hQ ▸ hb.image Q) h1 h2 two_pos
      refine ⟨((Φ.trans Q).trans F).trans Q.symm, ?_, fun x hx hx2 => ?_⟩
      · show Q.symm ∘ (F ∘ (Q ∘ Φ)) '' P = R
        rw [image_comp, image_comp, image_comp, hΦ, hQ]
        have hFR : F '' R = R := by
          ext y
          exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (hF.mem_iff z).2 hz,
            fun hy => ⟨F.symm y, (hF.symm.mem_iff y).2 hy, F.apply_symm_apply y⟩⟩
        rw [hFR]
        conv_lhs => rw [← hQ]
        rw [image_image]
        simp
      · show Q.symm (F (Q (Φ (a x)))) = cap e x
        rw [show F (Q (Φ (a x))) = Q (b x) from hFe (mem_closedBall_zero_iff.2 hx2),
          Q.symm_apply_apply]
        exact hbe x hx hx2
    set Q := ρ.toContinuousLinearEquiv.toDiffeomorph
    have hQ : Q '' R = R := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (hρ z).2 hz, fun hy => ⟨ρ.symm y,
        (hρ _).1 (by rwa [ρ.apply_symm_apply]), ρ.apply_symm_apply y⟩⟩
    have hQd : ∀ c : E → E,
        (fderiv ℝ (Q ∘ c) 0).det =
          LinearMap.det (ρ.toLinearEquiv : E →ₗ[ℝ] E) * (fderiv ℝ c 0).det := fun c => by
      show (fderiv ℝ (ρ.toContinuousLinearEquiv ∘ c) 0).det = _
      rw [ρ.toContinuousLinearEquiv.comp_fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
      rfl
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hdet.ne') with hn | hp
    · exact hmove Q hQ ((hQd (Φ ∘ a)).symm ▸ mul_pos_of_neg_of_neg hρd hn)
        ((hQd b).symm ▸ mul_pos_of_neg_of_neg hρd ((neg_iff_neg_of_mul_pos hdet).1 hn))
    · exact hmove (Diffeomorph.refl _ E ∞) (image_id R) hp
        ((pos_iff_pos_of_mul_pos hdet).1 hp)
  have hne : (fderiv ℝ b 0).det ≠ 0 := hb.det_ne_zero 0
  have hnea : (fderiv ℝ (Ψ ∘ a) 0).det ≠ 0 := (ha.image Ψ).det_ne_zero 0
  rcases lt_or_gt_of_ne (mul_ne_zero hnea hne) with h | h
  · set Φ := Ψ.trans ρ.toContinuousLinearEquiv.toDiffeomorph
    refine key Φ ?_ ?_
    · show ρ ∘ Ψ '' P = R
      rw [image_comp, hΨ]
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (hρ z).2 hz,
        fun hy => ⟨ρ.symm y, (hρ _).1 (by rwa [ρ.apply_symm_apply]), ρ.apply_symm_apply y⟩⟩
    · show 0 < (fderiv ℝ (ρ.toContinuousLinearEquiv ∘ (Ψ ∘ a)) 0).det * _
      rw [ρ.toContinuousLinearEquiv.comp_fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp] at h ⊢
      rw [mul_assoc]
      exact mul_pos_of_neg_of_neg hρd h
  · exact key Ψ hΨ h

end HandleCalculus

end
