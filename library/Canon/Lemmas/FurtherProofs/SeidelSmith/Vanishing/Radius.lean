/-
Levels of a positive quadratic form near the origin as spheres.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.SmoothRoot
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spheres around the origin

A function that is a positive quadratic form up to terms of higher order has levels near the origin
that each ray meets once.  This holds uniformly in parameters, and the points depend smoothly on
them.

## Main results

* `FurtherProofs.SeidelSmith.exists_radius`
-/

open Filter Metric Set Topology
open scoped ContDiff

namespace FurtherProofs.SeidelSmith

variable {Z N E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N]
  [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `w` be a family of maps with `w (z, 0) = 0`, and let the form `β` be positive on the image
of the derivative along the second factor.  Then the values of the form at `w` grow along rays. -/
theorem exists_pos_of_form {w : Z × N → E} {β : Z → E →L[ℝ] E →L[ℝ] ℝ} {z₀ : Z} {I : N →L[ℝ] E}
    (hw : ContDiffAt ℝ ∞ w (z₀, 0)) (hw₀ : ∀ᶠ z in 𝓝 z₀, w (z, 0) = 0)
    (hI : ∀ n, fderiv ℝ w (z₀, 0) (0, n) = I n) (hβ : Continuous β)
    (hpos : ∀ n ≠ 0, 0 < β z₀ (I n) (I n)) :
    ∃ r > 0, ∀ z ∈ ball z₀ r, ∀ v ∈ sphere (0 : N) 1, ∀ t ∈ Ioo 0 r,
      0 < β z (w (z, t • v)) (fderiv ℝ w (z, t • v) (0, v)) := by
  have hP : ProperSpace N := FiniteDimensional.proper ℝ N
  -- the form stays positive near the image
  have h1 : ∀ᶠ e : Z × E × E in 𝓝 (z₀, 0, 0), ∀ v ∈ sphere (0 : N) 1,
      0 < β e.1 (I v + e.2.1) (I v + e.2.2) := by
    refine (isCompact_sphere (0 : N) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : Continuous fun q : (Z × E × E) × N =>
        β q.1.1 (I q.2 + q.1.2.1) (I q.2 + q.1.2.2) := by fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using hpos v (norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hv]))
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 h1
  -- the map and its derivative are near the derivative at the origin
  have h2 : ∀ᶠ q : Z × N in 𝓝 (z₀, 0), ‖w q - w (q.1, 0) - I q.2‖ ≤ ε / 2 * ‖q.2‖ := by
    have h3 := (hw.hasStrictFDerivAt (by simp)).isLittleO.def (half_pos hε)
    have h4 : Tendsto (fun q : Z × N => (q, (q.1, (0 : N)))) (𝓝 (z₀, 0))
        (𝓝 ((z₀, 0), (z₀, 0))) := by
      have h5 : Continuous fun q : Z × N => (q, (q.1, (0 : N))) := by fun_prop
      exact h5.tendsto' _ _ rfl
    filter_upwards [h4.eventually h3] with q hq
    have h6 : q - (q.1, 0) = (0, q.2) := by ext <;> simp
    rw [h6, hI] at hq
    simpa [Prod.norm_def] using hq
  have h3 : ∀ᶠ q : Z × N in 𝓝 (z₀, 0), ‖fderiv ℝ w q - fderiv ℝ w (z₀, 0)‖ < ε := by
    have h4 : ContinuousAt (fun q => ‖fderiv ℝ w q - fderiv ℝ w (z₀, 0)‖) (z₀, 0) :=
      ((hw.fderiv_right (m := 0) (by simp)).continuousAt.sub continuousAt_const).norm
    exact h4.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem h2 h3)
    ((continuous_fst (X := Z) (Y := N)).continuousAt.eventually hw₀))
  refine ⟨min r ε, lt_min hr hε, fun z hz v hv t ht => ?_⟩
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hq : (z, t • v) ∈ ball (z₀, (0 : N)) r := by
    rw [← ball_prod_same]
    refine ⟨ball_subset_ball (min_le_left _ _) hz, ?_⟩
    rw [mem_ball_zero_iff, norm_smul, hv1, mul_one, Real.norm_of_nonneg ht.1.le]
    exact ht.2.trans_le (min_le_left _ _)
  obtain ⟨⟨h4, h5⟩, h6⟩ := hr' hq
  have h7 : ‖t⁻¹ • w (z, t • v) - I v‖ < ε := by
    have h8 : t⁻¹ • w (z, t • v) - I v = t⁻¹ • (w (z, t • v) - w (z, 0) - I (t • v)) := by
      rw [show w (z, 0) = 0 from h6, sub_zero, smul_sub, map_smul, inv_smul_smul₀ ht.1.ne']
    rw [h8, norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, inv_mul_lt_iff₀ ht.1]
    refine lt_of_le_of_lt h4 ?_
    rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1]
  have h8 : ‖fderiv ℝ w (z, t • v) (0, v) - I v‖ < ε := by
    rw [← hI, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans_lt ?_
    simpa [Prod.norm_def, hv1] using h5
  have h9 := hε' (show (z, t⁻¹ • w (z, t • v) - I v, fderiv ℝ w (z, t • v) (0, v) - I v) ∈
      ball (z₀, (0 : E), (0 : E)) ε by
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right _ _) hz, mem_ball_zero_iff.2 h7, mem_ball_zero_iff.2 h8⟩)
    v hv
  simp only [add_sub_cancel, map_smul, smul_apply, smul_eq_mul] at h9
  exact (mul_pos_iff_of_pos_left (inv_pos.2 ht.1)).1 h9

/-- **Spheres around the origin.**  In the situation of `exists_pos_of_form` each ray meets each
small level of the form once, at a distance that depends smoothly on the ray and the parameter. -/
theorem exists_radius [FiniteDimensional ℝ Z] {w : Z × N → E} {β : Z → E →L[ℝ] E →L[ℝ] ℝ} {z₀ : Z}
    {I : N →L[ℝ] E} (hw : ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q) (hw₀ : ∀ᶠ z in 𝓝 z₀, w (z, 0) = 0)
    (hI : ∀ n, fderiv ℝ w (z₀, 0) (0, n) = I n) (hβ : ContDiff ℝ ∞ β)
    (hβs : ∀ z x y, β z x y = β z y x) (hpos : ∀ n ≠ 0, 0 < β z₀ (I n) (I n)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ r > 0, ∃ r' ∈ Ioc 0 r₀, ∃ m > 0, ∀ c : Z → ℝ, ContDiff ℝ ∞ c → ∀ z ∈ ball z₀ r,
      c z ∈ Ioo 0 m → ∀ v ∈ sphere (0 : N) 1, ∃ T : Z × N → ℝ, ∀ᶠ a in 𝓝 (z, v),
        ContDiffAt ℝ ∞ T a ∧ 0 < T a ∧ ‖T a • a.2‖ < r' ∧ ∀ t, 0 < t → ‖t • a.2‖ < r' →
          (β a.1 (w (a.1, t • a.2)) (w (a.1, t • a.2)) = c a.1 ↔ t = T a) := by
  have hP : ProperSpace N := FiniteDimensional.proper ℝ N
  have hZ : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  have hN : CompleteSpace N := FiniteDimensional.complete ℝ N
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_pos_of_form hw.self_of_nhds hw₀ hI hβ.continuous hpos
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.mem_nhds_iff.1 (inter_mem hw
    ((continuous_fst (X := Z) (Y := N)).continuousAt.eventually hw₀))
  let r₃ : ℝ := min (min r₁ r₂) r₀
  have hr₃ : 0 < r₃ := by positivity
  -- the form along rays
  let f : Z → N → ℝ → ℝ := fun z v t => β z (w (z, t • v)) (w (z, t • v))
  have hsm : ∀ z ∈ ball z₀ r₃, ∀ n ∈ ball (0 : N) r₃, ContDiffAt ℝ ∞ w (z, n) ∧ w (z, 0) = 0 :=
    fun z hz n hn => hr₂' (by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz,
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hn⟩)
  have hball : ∀ v ∈ sphere (0 : N) 1, ∀ t ∈ Ico 0 r₃, t • v ∈ ball (0 : N) r₃ := by
    intro v hv t ht
    rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one,
      Real.norm_of_nonneg ht.1]
    exact ht.2
  have hder : ∀ z ∈ ball z₀ r₃, ∀ v ∈ sphere (0 : N) 1, ∀ t ∈ Ico 0 r₃, HasDerivAt (f z v)
      (2 * β z (w (z, t • v)) (fderiv ℝ w (z, t • v) (0, v))) t := fun z hz v hv t ht => by
    have h1 : HasDerivAt (fun t : ℝ => (z, t • v)) ((0 : Z), v) t :=
      (HasDerivAt.prodMk (hasDerivAt_const t z) ((hasDerivAt_id t).smul_const v)).congr_deriv
        (by simp)
    have h2 := ((hsm z hz _ (hball v hv t ht)).1.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t h1
    refine (((β z).hasFDerivAt.comp_hasDerivAt t h2).clm_apply h2).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [hβs z (fderiv ℝ w (z, t • v) (0, v)), two_mul]
  have hmono : ∀ z ∈ ball z₀ r₃, ∀ v ∈ sphere (0 : N) 1, StrictMonoOn (f z v) (Ico 0 r₃) :=
    fun z hz v hv => by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 r₃)
      (fun t ht => (hder z hz v hv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ico] at ht
    rw [(hder z hz v hv t (Ioo_subset_Ico_self ht)).deriv]
    exact mul_pos two_pos (hr₁' z (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
      v hv t ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
  have hf0 : ∀ z ∈ ball z₀ r₃, ∀ v, f z v 0 = 0 := fun z hz v => by
    simp only [f, zero_smul, (hsm z hz 0 (mem_ball_self hr₃)).2, map_zero]
  -- a bound from below
  let s₀ : ℝ := r₃ / 2
  have hs₀ : s₀ ∈ Ioo 0 r₃ := ⟨half_pos hr₃, half_lt_self hr₃⟩
  have h1 : ∀ᶠ e : Z × ℝ in 𝓝 (z₀, 0), ∀ v ∈ sphere (0 : N) 1, e.2 < f e.1 v s₀ := by
    refine (isCompact_sphere (0 : N) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have h2 : ContinuousAt w (z₀, s₀ • v) :=
      (hsm z₀ (mem_ball_self hr₃) _ (hball v hv s₀ (Ioo_subset_Ico_self hs₀))).1.continuousAt
    have h3 : ContinuousAt (fun q : (Z × ℝ) × N => w (q.1.1, s₀ • q.2)) ((z₀, 0), v) :=
      ContinuousAt.comp (f := fun q : (Z × ℝ) × N => (q.1.1, s₀ • q.2)) h2 (by fun_prop)
    have h4 : ContinuousAt (fun q : (Z × ℝ) × N => f q.1.1 q.2 s₀) ((z₀, 0), v) :=
      ((hβ.continuous.continuousAt.comp (by fun_prop)).clm_apply h3).clm_apply h3
    have h5 : ContinuousAt (fun q : (Z × ℝ) × N => q.1.2) ((z₀, 0), v) := by fun_prop
    refine h5.eventually_lt h4 ?_
    have h6 := hmono z₀ (mem_ball_self hr₃) v hv (left_mem_Ico.2 hr₃) (Ioo_subset_Ico_self hs₀)
      hs₀.1
    rwa [hf0 z₀ (mem_ball_self hr₃)] at h6
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨min r₃ ε, lt_min hr₃ hε, r₃, ⟨hr₃, min_le_right _ _⟩, ε / 2, half_pos hε,
    fun c hc z hz hcz v hv => ?_⟩
  have hz₃ : z ∈ ball z₀ r₃ := ball_subset_ball (min_le_left _ _) hz
  obtain ⟨t₁, ht₁, hft⟩ : ∃ t ∈ Ioo 0 s₀, f z v t = c z := by
    have h2 : c z < f z v s₀ := hcz.2.trans (hε' (show (z, ε / 2) ∈ ball (z₀, (0 : ℝ)) ε by
      rw [← ball_prod_same]
      refine ⟨ball_subset_ball (min_le_right _ _) hz, ?_⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε) v hv)
    exact intermediate_value_Ioo hs₀.1.le (fun t ht => (hder z hz₃ v hv t
      ⟨ht.1, ht.2.trans_lt hs₀.2⟩).continuousAt.continuousWithinAt)
      ⟨(hf0 z hz₃ v).trans_lt hcz.1, h2⟩
  have ht₁' : t₁ ∈ Ioo 0 r₃ := ⟨ht₁.1, ht₁.2.trans hs₀.2⟩
  -- the implicit function
  let Φ : (Z × N) × ℝ → ℝ := fun q => f q.1.1 q.1.2 q.2 - c q.1.1
  have hnear : ∀ᶠ q : (Z × N) × ℝ in 𝓝 ((z, v), t₁),
      q.1.1 ∈ ball z₀ r₃ ∧ q.2 • q.1.2 ∈ ball 0 r₃ := by
    have h2 : Continuous fun q : (Z × N) × ℝ => q.1.1 := by fun_prop
    have h3 : Continuous fun q : (Z × N) × ℝ => q.2 • q.1.2 := by fun_prop
    exact (h2.continuousAt.eventually (isOpen_ball.mem_nhds hz₃)).and
      (h3.continuousAt.eventually (isOpen_ball.mem_nhds
        (hball v hv t₁ (Ioo_subset_Ico_self ht₁'))))
  have hΦ : ∀ᶠ q in 𝓝 ((z, v), t₁), ContDiffAt ℝ ∞ Φ q := by
    filter_upwards [hnear] with q hq
    have h2 : ContDiffAt ℝ ∞ (fun q : (Z × N) × ℝ => w (q.1.1, q.2 • q.1.2)) q :=
      ContDiffAt.comp (f := fun q : (Z × N) × ℝ => (q.1.1, q.2 • q.1.2)) q (hsm _ hq.1 _ hq.2).1
        (by fun_prop)
    have h3 : ContDiffAt ℝ ∞ (fun q : (Z × N) × ℝ => β q.1.1) q := by fun_prop
    exact ((h3.clm_apply h2).clm_apply h2).sub (by fun_prop)
  have hΦd : fderiv ℝ Φ ((z, v), t₁) (0, 1) =
      2 * β z (w (z, t₁ • v)) (fderiv ℝ w (z, t₁ • v) (0, v)) := by
    have h2 : HasDerivAt (fun t : ℝ => ((z, v), t)) ((0 : Z × N), (1 : ℝ)) t₁ :=
      HasDerivAt.prodMk (hasDerivAt_const t₁ (z, v)) (hasDerivAt_id t₁)
    have h3 := (hΦ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₁ h2
    exact h3.unique ((hder z hz₃ v hv t₁ (Ioo_subset_Ico_self ht₁')).sub_const (c z))
  have hΦ0 : fderiv ℝ Φ ((z, v), t₁) (0, 1) ≠ 0 := by
    rw [hΦd]
    exact (mul_pos two_pos (hr₁' z (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
      hz₃) v hv t₁ ⟨ht₁'.1, ht₁'.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)).ne'
  obtain ⟨T, hT₀, hT, -⟩ := exists_smooth_root hΦ (sub_eq_zero.2 hft)
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hΦ0), by ext; simp⟩
  have hTc : ContinuousAt T (z, v) := hT.self_of_nhds.1.continuousAt
  have hTb : ContinuousAt (fun a : Z × N => T a • a.2) (z, v) := hTc.smul continuousAt_snd
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hv])
  refine ⟨T, ?_⟩
  filter_upwards [hT, hTc.eventually (lt_mem_nhds (hT₀ ▸ ht₁.1)), hTb.eventually
    (isOpen_ball.mem_nhds (hT₀ ▸ hball v hv t₁ (Ioo_subset_Ico_self ht₁'))),
    (continuousAt_snd (p := (z, v))).eventually_ne hv0,
    (continuousAt_fst (p := (z, v))).eventually (isOpen_ball.mem_nhds hz₃)] with a hroot h2 h3 h4 h5
  have h6 : 0 < ‖a.2‖ := norm_pos_iff.2 h4
  have hu : ‖a.2‖⁻¹ • a.2 ∈ sphere (0 : N) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h6.ne']
  have h7 : ∀ s, 0 < s → ‖s • a.2‖ < r₃ → s * ‖a.2‖ ∈ Ico 0 r₃ ∧
      f a.1 (‖a.2‖⁻¹ • a.2) (s * ‖a.2‖) = f a.1 a.2 s := fun s hs hsr => by
    refine ⟨⟨by positivity, by rwa [norm_smul, Real.norm_of_nonneg hs.le] at hsr⟩, ?_⟩
    simp only [f, smul_smul, mul_assoc, mul_inv_cancel₀ h6.ne', mul_one]
  rw [dist_zero_right] at h3
  refine ⟨hroot.1, h2, h3, fun t ht htr => ⟨fun h8 => ?_, ?_⟩⟩
  · have h9 := (hmono a.1 h5 _ hu).injOn (h7 t ht htr).1 (h7 (T a) h2 h3).1 (by
      rw [(h7 t ht htr).2, (h7 (T a) h2 h3).2]
      exact h8.trans (sub_eq_zero.1 hroot.2).symm)
    exact mul_right_cancel₀ h6.ne' h9
  · rintro rfl
    exact sub_eq_zero.1 hroot.2

end FurtherProofs.SeidelSmith
