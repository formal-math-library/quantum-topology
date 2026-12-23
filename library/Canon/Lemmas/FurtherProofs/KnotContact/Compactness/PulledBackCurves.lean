/-
Holomorphic curves for targets pulled back by a diffeomorphism of space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Composite
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EllipticBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PullBackArea
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets

/-!
# Curves for pulled back targets

The cotangent lift of a diffeomorphism of space carries the curves for the pulled back target to the
curves for the target, and multiplies their energy densities and actions by one number.  It commutes
with the scalings, and changes distances relative to the covectors by a bounded factor.

## Main results

* `KnotContact.Compactness.isCurve_pullBack_iff`
* `KnotContact.Compactness.exists_relDist_cotangentLift_le`
* `KnotContact.Compactness.Target.IsSame.density_pullBack`,
  `KnotContact.Compactness.Target.IsSame.halfAction_pullBack`
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace KnotContact.Compactness

variable {L : Set Phase} {R κ : ℝ} {T : Target} {S D : Set ℂ} {u : ℂ → Phase}
  {J : Phase → Phase →L[ℝ] Phase} (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

theorem cotangentLift_symm_apply (x : Phase) : cotangentLift φ.symm (cotangentLift φ x) = x := by
  have h := congrFun (cotangentLift_comp φ φ.symm) x
  rw [φ.self_trans_symm] at h
  exact h.symm.trans (congrFun cotangentLift_id x)

theorem cotangentLift_apply_symm (x : Phase) : cotangentLift φ (cotangentLift φ.symm x) = x := by
  have h := congrFun (cotangentLift_comp φ.symm φ) x
  rw [φ.symm_trans_self] at h
  exact h.symm.trans (congrFun cotangentLift_id x)

theorem cotangentLift_mem_punctured {x : Phase} : cotangentLift φ x ∈ punctured ↔ x ∈ punctured :=
  ⟨fun h => cotangentLift_symm_apply φ x ▸ cotangentLift_snd_ne_zero φ.symm h,
    cotangentLift_snd_ne_zero φ⟩

theorem differentiableAt_cotangentLift (x : Phase) : DifferentiableAt ℝ (cotangentLift φ) x :=
  (contDiff_cotangentLift φ).differentiable (by simp) x

/-- The cotangent lift of a diffeomorphism of space as a homeomorphism. -/
def liftHomeomorph : Phase ≃ₜ Phase where
  toFun := cotangentLift φ
  invFun := cotangentLift φ.symm
  left_inv := cotangentLift_symm_apply φ
  right_inv := cotangentLift_apply_symm φ
  continuous_toFun := (contDiff_cotangentLift φ).continuous
  continuous_invFun := (contDiff_cotangentLift φ.symm).continuous

theorem fderivWithin_cotangentLift_comp {z : ℂ} (hS : UniqueDiffWithinAt ℝ S z)
    (hu : DifferentiableWithinAt ℝ u S z) : fderivWithin ℝ (cotangentLift φ ∘ u) S z =
      (fderiv ℝ (cotangentLift φ) (u z)).comp (fderivWithin ℝ u S z) :=
  fderiv_comp_fderivWithin z (differentiableAt_cotangentLift φ (u z)) hu hS

theorem fderiv_cotangentLift_injective (x : Phase) :
    Function.Injective (fderiv ℝ (cotangentLift φ) x) := fun v w h => by
  rw [← (isInvertible_fderiv_cotangentLift φ x).inverse_apply_self v, h,
    (isInvertible_fderiv_cotangentLift φ x).inverse_apply_self]

/-- Curves for the pulled back structure. -/
theorem isCurve_pullBack_iff (hS : UniqueDiffOn ℝ S) :
    IsCurve (pullBack (cotangentLift φ) J) (cotangentLift φ ⁻¹' L) S D u ↔
      IsCurve J L S D (cotangentLift φ ∘ u) := by
  have key {z : ℂ} (hz : z ∈ S) (hu : DifferentiableWithinAt ℝ u S z) :
      fderiv ℝ (cotangentLift φ) (u z) (fderivWithin ℝ u S z 1 +
        pullBack (cotangentLift φ) J (u z) (fderivWithin ℝ u S z Complex.I)) =
      fderivWithin ℝ (cotangentLift φ ∘ u) S z 1 +
        J (cotangentLift φ (u z)) (fderivWithin ℝ (cotangentLift φ ∘ u) S z Complex.I) := by
    rw [map_add, fderiv_pullBack_apply, fderivWithin_cotangentLift_comp φ (hS z hz) hu]
    rfl
  refine ⟨fun hu => ⟨hu.isOpen, (contDiff_cotangentLift φ).comp_contDiffOn hu.contDiffOn,
    fun z hz => (cotangentLift_mem_punctured φ).2 (hu.mapsTo hz), fun z hz => ?_, hu.boundary⟩,
    fun hu => ?_⟩
  · rw [Function.comp_apply, ← key hz.2 (hu.differentiableWithinAt hz), hu.holomorphic z hz,
      map_zero]
  · have h1 : u = cotangentLift φ.symm ∘ cotangentLift φ ∘ u :=
      funext fun z => (cotangentLift_symm_apply φ (u z)).symm
    have h2 {z : ℂ} (hz : z ∈ D ∩ S) : DifferentiableWithinAt ℝ u S z := by
      rw [h1]
      exact (differentiableAt_cotangentLift φ.symm _).comp_differentiableWithinAt z
        (hu.differentiableWithinAt hz)
    refine ⟨hu.isOpen, ?_, fun z hz => (cotangentLift_mem_punctured φ).1 (hu.mapsTo hz),
      fun z hz => fderiv_cotangentLift_injective φ (u z) ?_, hu.boundary⟩
    · rw [h1]
      exact (contDiff_cotangentLift φ.symm).comp_contDiffOn hu.contDiffOn
    · rw [key hz.2 (h2 hz), map_zero]
      exact hu.holomorphic z hz

/-- The actions of half circles for the pulled back target. -/
theorem Target.halfAction_pullBack {x r : ℝ} (hu : ∀ t ∈ Icc 0 Real.pi,
      DifferentiableWithinAt ℝ u upperHalf (x + r * Complex.exp (t * Complex.I)))
    (h0 : ∀ t ∈ Icc 0 Real.pi, (x + r * Complex.exp (t * Complex.I) : ℂ) ∈ upperHalf) :
    (T.pullBack φ κ).halfAction u x r = κ * T.halfAction (cotangentLift φ ∘ u) x r := by
  rw [halfAction, halfAction, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  simp only [form_pullBack,
    fderivWithin_cotangentLift_comp φ (uniqueDiffOn_upperHalf _ (h0 t ht)) (hu t ht)]
  rfl

/-- Cotangent lifts change distances relative to the covectors by a bounded factor. -/
theorem exists_relDist_cotangentLift_le (R : ℝ) : ∃ C > 0, ∀ x y : Phase, ‖x.1‖ ≤ R → ‖y.1‖ ≤ R →
    relDist (cotangentLift φ x) (cotangentLift φ y) ≤ C * relDist x y := by
  set A : Space → Space →L[ℝ] Space := fun q => (ContinuousLinearMap.adjoint (fderiv ℝ φ q)).inverse
  have hA : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun q =>
    (isInvertible_adjoint_fderiv φ q).contDiffAt_map_inverse.comp q (adjointMap.contDiff.comp
      ((contDiff_diffeomorph φ).fderiv_right (by simp))).contDiffAt
  have hB := isCompact_closedBall (0 : Space) R
  have hB' := convex_closedBall (0 : Space) R
  obtain ⟨K₁, h1⟩ := (contDiff_diffeomorph φ).contDiffOn.exists_lipschitzOnWith (by simp) hB' hB
  obtain ⟨K₂, h2⟩ := hA.contDiffOn.exists_lipschitzOnWith (by simp) hB' hB
  obtain ⟨K₃, h3⟩ := hB.exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨K₄, h4⟩ := hB.exists_bound_of_continuousOn
    ((contDiff_diffeomorph φ).continuous_fderiv (by simp)).continuousOn
  refine ⟨K₁ + |K₄| * K₂ + |K₄| * |K₃| + 1, by positivity, fun x y hx hy => ?_⟩
  have hx' : x.1 ∈ closedBall 0 R := mem_closedBall_zero_iff.2 hx
  have hy' : y.1 ∈ closedBall 0 R := mem_closedBall_zero_iff.2 hy
  have e1 : ‖φ x.1 - φ y.1‖ ≤ K₁ * ‖x.1 - y.1‖ := h1.norm_sub_le hx' hy'
  have e2 : ‖A x.1 x.2 - A y.1 y.2‖ ≤ |K₃| * ‖x.2 - y.2‖ + K₂ * ‖x.1 - y.1‖ * ‖y.2‖ := by
    have h5 : A x.1 x.2 - A y.1 y.2 = A x.1 (x.2 - y.2) + (A x.1 - A y.1) y.2 := by
      rw [map_sub, sub_apply, sub_add_sub_cancel]
    rw [h5]
    exact (norm_add_le _ _).trans (add_le_add
      ((A x.1).le_of_opNorm_le ((h3 _ hx').trans (le_abs_self _)) _)
      ((A x.1 - A y.1).le_of_opNorm_le (h2.norm_sub_le hx' hy') _))
  have e3 : ‖A y.1 y.2‖⁻¹ ≤ |K₄| * ‖y.2‖⁻¹ := by
    by_cases h : y.2 = 0
    · simp [h]
    · have h5 : ‖y.2‖ ≤ |K₄| * ‖A y.1 y.2‖ := by
        conv_lhs => rw [← (isInvertible_adjoint_fderiv φ y.1).self_apply_inverse y.2]
        refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
        rw [LinearIsometryEquiv.norm_map]
        exact (h4 _ hy').trans (le_abs_self _)
      have h6 : 0 < ‖A y.1 y.2‖ := norm_pos_iff.2 (cotangentLift_snd_ne_zero φ h)
      rwa [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 h), inv_mul_le_iff₀ h6, mul_comm]
  have e4 : ‖y.2‖⁻¹ * ‖y.2‖ ≤ 1 := inv_mul_le_one
  refine (add_le_add e1 (mul_le_mul e3 e2 (norm_nonneg _) (by positivity))).trans ?_
  rw [relDist]
  have h5 : |K₄| * K₂ * ‖x.1 - y.1‖ * (‖y.2‖⁻¹ * ‖y.2‖) ≤ |K₄| * K₂ * ‖x.1 - y.1‖ * 1 := by gcongr
  have h6 : 0 ≤ ‖y.2‖⁻¹ * ‖x.2 - y.2‖ := by positivity
  have h7 : 0 ≤ (K₁ + |K₄| * K₂) * (‖y.2‖⁻¹ * ‖x.2 - y.2‖) := by positivity
  have h8 : 0 ≤ |K₄| * |K₃| * ‖x.1 - y.1‖ := by positivity
  linarith [norm_nonneg (x.1 - y.1)]

theorem Target.IsSame.pullBack {T' : Target} (h : T.IsSame T') :
    (T.pullBack φ κ).IsSame (T'.pullBack φ κ) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Target.pullBack, KnotContact.pullBack, h.1 (cotangentLift_snd_ne_zero φ hx)]
  · simp only [Target.pullBack, h.2 (cotangentLift_snd_ne_zero φ hx)]

theorem fderiv_cotangentLift_scaleFibre (c : ℝ) (x v : Phase) :
    fderiv ℝ (cotangentLift φ) (scaleFibre c x) (scaleFibre c v) =
      scaleFibre c (fderiv ℝ (cotangentLift φ) x v) := by
  have h1 := (differentiableAt_cotangentLift φ (scaleFibre c x)).hasFDerivAt.comp x
    (hasFDerivAt_scaleFibre c x)
  have h2 := (hasFDerivAt_scaleFibre c (cotangentLift φ x)).comp x
    (differentiableAt_cotangentLift φ x).hasFDerivAt
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq
    (.of_forall fun y => cotangentLift_scaleFibre φ c y))) v

/-- Pull-backs commute with the scalings. -/
theorem Target.scale_pullBack (T : Target) {c : ℝ} (hc : c ≠ 0) :
    (T.pullBack φ κ).scale c = (T.scale c).pullBack φ κ := by
  refine congrArg₂ Target.mk (funext fun x => ContinuousLinearMap.ext fun v =>
    fderiv_cotangentLift_injective φ x ?_) (funext fun x => ?_)
  · have h1 := fderiv_cotangentLift_scaleFibre φ c⁻¹ (scaleFibre c x)
      (KnotContact.pullBack (cotangentLift φ) T.acs (scaleFibre c x) (scaleFibre c v))
    rw [scaleFibre_scaleFibre, inv_mul_cancel₀ hc, show scaleFibre 1 x = x by simp [scaleFibre],
      fderiv_pullBack_apply, fderiv_cotangentLift_scaleFibre, cotangentLift_scaleFibre] at h1
    exact h1.trans (fderiv_pullBack_apply φ (T.scale c).acs x v).symm
  · simp only [Target.pullBack, scale, cotangentLift_scaleFibre]
    ring

theorem halfCircle_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ((0 : ℝ) + r * Complex.exp (t * Complex.I) : ℂ) ≠ 0 := by
  simpa using hr.ne'

/-- The action of a half circle about the origin for a target that agrees with the pulled back
one. -/
theorem Target.IsSame.halfAction_pullBack {T' : Target} (h : T'.IsSame (T.pullBack φ κ))
    (hu : IsCurve J L upperHalf {0}ᶜ u) {r : ℝ} (hr : 0 < r) :
    T'.halfAction u 0 r = κ * T.halfAction (cotangentLift φ ∘ u) 0 r := by
  have h1 (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      ((0 : ℝ) + r * Complex.exp (t * Complex.I) : ℂ) ∈ {0}ᶜ ∩ upperHalf :=
    ⟨halfCircle_ne_zero hr t, halfCircle_mem hr.le ht 0⟩
  rw [h.halfAction_eq fun t ht => hu.mapsTo (h1 t ht)]
  exact Target.halfAction_pullBack φ (fun t ht => hu.differentiableWithinAt (h1 t ht))
    fun t ht => (h1 t ht).2

/-- The energy density for a target that agrees with the pulled back one. -/
theorem Target.IsSame.density_pullBack {T' : Target} (h : T'.IsSame (T.pullBack φ κ))
    (hT : ContDiffOn ℝ ∞ T.weight punctured) (hS : UniqueDiffOn ℝ S) (hu : IsCurve J L S D u)
    {z : ℂ} (hz : z ∈ D ∩ S) : T'.density S u z = κ * T.density S (cotangentLift φ ∘ u) z := by
  have h1 := hu.mapsTo hz
  rw [h.density_eq h1, density, density, area_pullBack φ ((hT.contDiffAt
    (isOpen_punctured.mem_nhds (cotangentLift_snd_ne_zero φ h1))).differentiableAt (by simp)),
    fderivWithin_cotangentLift_comp φ (hS z hz.2) (hu.differentiableWithinAt hz)]
  rfl

theorem IsNearTranslate.cotangentLift_comp {W : ℂ → Phase} {η C x r r' : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y : Phase, ‖x.1‖ ≤ R → ‖y.1‖ ≤ R →
      relDist (cotangentLift φ x) (cotangentLift φ y) ≤ C * relDist x y)
    (h : IsNearTranslate W η u x r r') (hu : ∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' →
      ‖(u z).1‖ ≤ R ∧ ‖(W (z - x)).1‖ ≤ R) :
    IsNearTranslate (cotangentLift φ ∘ W) (C * η) (cotangentLift φ ∘ u) x r r' := by
  obtain ⟨s, hs, h1⟩ := h
  refine ⟨s, hs, fun z hz hr hr' => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← cotangentLift_scaleFibre]
  exact (hC (u z) (scaleFibre s (W (z - x))) (hu z hz hr hr').1 (hu z hz hr hr').2).trans
    (mul_le_mul_of_nonneg_left (h1 z hz hr hr') hC0)

theorem isBoundedCurve_comp {R' : ℝ} (hR : ∀ q, ‖q‖ ≤ R' → ‖φ q‖ ≤ R) (hS : UniqueDiffOn ℝ S)
    (hu : IsBoundedCurve (T.pullBack φ κ) (cotangentLift φ ⁻¹' L) R' S D u) :
    IsBoundedCurve T L R S D (cotangentLift φ ∘ u) :=
  ⟨(isCurve_pullBack_iff φ hS).1 hu.toIsCurve, fun z hz => hR _ (hu.norm_le z hz)⟩

end KnotContact.Compactness
