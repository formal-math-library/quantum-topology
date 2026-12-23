/-
Changes of radius in the ball.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Determinant

/-!
# Changes of radius

A map `x ↦ φ x • x` with `0 < φ ≤ 1`, with `φ = 1` on the unit sphere and increasing along each ray
is a diffeomorphism of the punctured ball that keeps the orientation.  For a map `H` that fixes the
centre and has invertible differential there, a small `k > 0` and a small radius `r`, such a
`φ`, smooth in all data, is `k ‖H x‖ / ‖x‖` for `‖x‖ ≤ r / 2` and `1` for `r ≤ ‖x‖`: it carries
the images of small round spheres under the inverse of `H` to round spheres.

## Main definitions and results

* `FloerLinks.Ball.bijOn_smul_punctured`, `FloerLinks.Ball.det_fderiv_smul_pos`.
* `FloerLinks.Ball.normalFactor`, `FloerLinks.Ball.normalFactor_spec`: the factor.
* `FloerLinks.Ball.exists_normalRadius`: the radius and the bound.
-/

open Set Function Metric Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A change of radius that increases along rays keeps the orientation. -/
theorem det_fderiv_smul_pos {φ : E₄ → ℝ} {x : E₄} (hd : DifferentiableAt ℝ φ x) (h : 0 < φ x)
    (hr : 0 < φ x + fderiv ℝ φ x x) : 0 < (fderiv ℝ (fun y => φ y • y) x).det := by
  have he : fderiv ℝ (fun y => φ y • y) x =
      φ x • ContinuousLinearMap.id ℝ E₄ + (fderiv ℝ φ x).smulRight x :=
    (hd.hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  set A : ℝ → E₄ →L[ℝ] E₄ := fun t =>
    φ x • ContinuousLinearMap.id ℝ E₄ + t • (fderiv ℝ φ x).smulRight x
  have hA : Continuous fun t => (A t).det :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (A t).det ≠ 0 := by
    intro t ht h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (A t : E₄ →ₗ[ℝ] E₄)) h0).ne'
    have hv' : φ x • v + t • fderiv ℝ φ x v • x = 0 := hv
    have := congrArg (fderiv ℝ φ x) hv'
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at this
    have hmul : fderiv ℝ φ x v * (φ x + t * fderiv ℝ φ x x) = 0 := by linear_combination this
    rcases mul_eq_zero.1 hmul with h1 | h1
    · rw [h1, zero_smul, smul_zero, add_zero] at hv'
      exact hv0 ((smul_eq_zero.1 hv').resolve_left h.ne')
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith
      · nlinarith [ht.2, mul_pos ht0 hr, mul_nonneg (sub_nonneg.2 ht.2) h.le]
  have hA0 : (A 0 : E₄ →ₗ[ℝ] E₄) = φ x • LinearMap.id := LinearMap.ext fun v => by simp [A]
  have h0 : 0 < (A 0).det := by
    show 0 < LinearMap.det (A 0 : E₄ →ₗ[ℝ] E₄)
    rw [hA0, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos h _
  rw [he]
  by_contra hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hA.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa [A] using not_lt.1 hle, h0.le⟩)
  exact hne t ht ht0

/-- The derivative of the radius along a ray. -/
theorem hasDerivAt_radius {φ : E₄ → ℝ} {x : E₄} (hd : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun t : ℝ => t * φ (t • x)) (φ x + fderiv ℝ φ x x) 1 := by
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 := (show HasFDerivAt φ (fderiv ℝ φ x) ((1 : ℝ) • x) by
    rw [one_smul]; exact hd.hasFDerivAt).comp_hasDerivAt 1 h1
  exact ((hasDerivAt_id (1 : ℝ)).mul h2).congr_deriv (by simp)

/-- Along a ray the new radius increases strictly. -/
theorem strictMonoOn_radius {φ : E₄ → ℝ}
    (hd : ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, DifferentiableAt ℝ φ x)
    (hr : ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, 0 < φ x + fderiv ℝ φ x x) {u : E₄} (hu : ‖u‖ = 1) :
    StrictMonoOn (fun t => t * φ (t • u)) (Ioc 0 1) := by
  have hmem : ∀ t ∈ Ioc (0 : ℝ) 1, t • u ∈ closedBall (0 : E₄) 1 \ {0} := fun t ht =>
    ⟨mem_closedBall_zero_iff.2 (by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1.le]
                                   exact ht.2),
      smul_ne_zero ht.1.ne' (fun h => by simp [h] at hu)⟩
  have hder : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun t => t * φ (t • u))
      (φ (t • u) + fderiv ℝ φ (t • u) (t • u)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    have h2 := (hd _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1
    exact ((hasDerivAt_id t).mul h2).congr_deriv (by simp [map_smul])
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 1)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt)
    fun t ht => hr _ (hmem t (interior_subset ht))

/-- **A change of radius is a bijection of the punctured ball.** -/
theorem bijOn_smul_punctured {φ : E₄ → ℝ}
    (hd : ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, DifferentiableAt ℝ φ x)
    (hr : ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, 0 < φ x + fderiv ℝ φ x x)
    (hp : ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, 0 < φ x ∧ φ x ≤ 1)
    (h1 : ∀ x : E₄, ‖x‖ = 1 → φ x = 1) :
    BijOn (fun x => φ x • x) (closedBall 0 1 \ {0}) (closedBall 0 1 \ {0}) ∧
      ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, ‖φ x • x‖ = 1 ↔ ‖x‖ = 1 := by
  have hn : ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, ‖φ x • x‖ = φ x * ‖x‖ := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (hp x hx).1.le]
  have hnle : ∀ x ∈ closedBall (0 : E₄) 1 \ {0}, ‖φ x • x‖ ≤ ‖x‖ := fun x hx => by
    rw [hn x hx]
    exact mul_le_of_le_one_left (norm_nonneg x) (hp x hx).2
  refine ⟨⟨fun x hx => ⟨mem_closedBall_zero_iff.2 ((hnle x hx).trans
      (mem_closedBall_zero_iff.1 hx.1)), smul_ne_zero (hp x hx).1.ne' hx.2⟩, ?_, ?_⟩,
    fun x hx => ?_⟩
  · intro x hx y hy hxy
    simp only at hxy
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hny : 0 < ‖y‖ := norm_pos_iff.2 hy.2
    have hnorm := congrArg norm hxy
    rw [hn x hx, hn y hy] at hnorm
    have hu : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := by
      have := congrArg (fun v : E₄ => ‖v‖⁻¹ • v) hxy
      simp only [hn x hx, hn y hy, mul_inv, smul_smul] at this
      rw [mul_comm _ (φ x), ← mul_assoc, mul_inv_cancel₀ (hp x hx).1.ne', one_mul,
        mul_comm _ (φ y), ← mul_assoc, mul_inv_cancel₀ (hp y hy).1.ne', one_mul] at this
      exact this
    have hux : ‖x‖ • ‖x‖⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    have huy : ‖y‖ • ‖x‖⁻¹ • x = y := by
      rw [hu, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
    have := (strictMonoOn_radius hd hr (u := ‖x‖⁻¹ • x)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne'])).injOn
      ⟨hnx, mem_closedBall_zero_iff.1 hx.1⟩ ⟨hny, mem_closedBall_zero_iff.1 hy.1⟩
      (show ‖x‖ * φ (‖x‖ • ‖x‖⁻¹ • x) = ‖y‖ * φ (‖y‖ • ‖x‖⁻¹ • x) by
        rw [hux, huy]; linarith)
    rw [← huy, ← this, hux]
  · intro q hq
    have hnq : 0 < ‖q‖ := norm_pos_iff.2 hq.2
    have hu : ‖‖q‖⁻¹ • q‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnq.ne']
    set u := ‖q‖⁻¹ • q
    have hmem : ∀ t ∈ Icc ‖q‖ 1, t • u ∈ closedBall (0 : E₄) 1 \ {0} := fun t ht =>
      ⟨mem_closedBall_zero_iff.2 (by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hnq.le.trans ht.1)]; exact ht.2),
        smul_ne_zero (hnq.trans_le ht.1).ne' (fun h => by simp [h] at hu)⟩
    have hq1 := mem_closedBall_zero_iff.1 hq.1
    have hc : ContinuousOn (fun t : ℝ => t * φ (t • u)) (Icc ‖q‖ 1) := fun t ht =>
      (continuousAt_id.mul ((hd _ (hmem t ht)).continuousAt.comp (f := fun t : ℝ => t • u)
        (continuousAt_id.smul continuousAt_const))).continuousWithinAt
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hq1 hc (show ‖q‖ ∈ Icc _ _ from
      ⟨mul_le_of_le_one_right hnq.le (hp _ (hmem _ ⟨le_rfl, hq1⟩)).2, by
        rw [h1 _ (by rw [one_smul, hu]), mul_one]; exact hq1⟩)
    refine ⟨t • u, hmem t ht, ?_⟩
    show φ (t • u) • t • u = q
    beta_reduce at hte
    rw [smul_smul, mul_comm, hte, smul_smul, mul_inv_cancel₀ hnq.ne', one_smul]
  · refine ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 hx.1) (h ▸ hnle x hx), fun h => ?_⟩
    rw [h1 x h, one_smul, h]

/-- The cut-off, `0` up to `r / 2` and `1` from `r`. -/
def radialCut (r t : ℝ) : ℝ :=
  Real.smoothTransition ((t - r / 2) / (r / 2))

/-- The factor that carries the level spheres of `‖H‖` near the centre to round spheres. -/
def normalFactor (H : E₄ → E₄) (k r : ℝ) (x : E₄) : ℝ :=
  (1 - radialCut r ‖x‖) * (k * (‖H x‖ / ‖x‖)) + radialCut r ‖x‖

theorem radialCut_of_le {r t : ℝ} (hr : 0 < r) (h : r ≤ t) : radialCut r t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)

theorem radialCut_of_le_half {r t : ℝ} (hr : 0 < r) (h : t ≤ r / 2) : radialCut r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The factor is smooth jointly in a parameter and the point. -/
theorem contDiffAt_normalFactor {H : ℝ → E₄ → E₄} {k : ℝ → ℝ} {r s : ℝ} {x : E₄}
    (hH : ContDiffAt ℝ ∞ (uncurry H) (s, x)) (hk : ContDiffAt ℝ ∞ k s) (hx : x ≠ 0)
    (h : H s x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E₄ => normalFactor (H p.1) (k p.1) r p.2) (s, x) := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℝ × E₄ => ‖p.2‖) (s, x) := contDiffAt_snd.norm ℝ hx
  have hχ : ContDiffAt ℝ ∞ (fun p : ℝ × E₄ => radialCut r ‖p.2‖) (s, x) :=
    Real.smoothTransition.contDiff.contDiffAt.comp _ ((hn.sub contDiffAt_const).div_const _)
  exact ((contDiffAt_const.sub hχ).mul ((hk.comp (s, x) contDiffAt_fst).mul
    ((hH.norm ℝ h).div hn (norm_ne_zero_iff.2 hx)))).add hχ

/-- The properties of the factor at one point of the punctured ball. -/
theorem normalFactor_spec {H : E₄ → E₄} {k r : ℝ} {x : E₄} (hk : 0 < k) (hr : 0 < r) (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ H x) (hne : H x ≠ 0)
    (hsmall : ‖x‖ ≤ r → k * ‖H x‖ ≤ ‖x‖ ∧ 0 < ⟪H x, fderiv ℝ H x x⟫) :
    DifferentiableAt ℝ (normalFactor H k r) x ∧ 0 < normalFactor H k r x ∧
      normalFactor H k r x ≤ 1 ∧
      0 < normalFactor H k r x + fderiv ℝ (normalFactor H k r) x x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hdn : DifferentiableAt ℝ (fun y : E₄ => ‖y‖) x := differentiableAt_id.norm ℝ hx
  have hdH : DifferentiableAt ℝ (fun y => ‖H y‖) x := hd.norm ℝ hne
  have hdl : DifferentiableAt ℝ (fun y : E₄ => (‖y‖ - r / 2) / (r / 2)) x := by fun_prop
  have hdχ : DifferentiableAt ℝ (fun y : E₄ => radialCut r ‖y‖) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).comp x hdl
  have hD : DifferentiableAt ℝ (normalFactor H k r) x :=
    ((hdχ.const_sub _).mul ((hdH.fun_mul (hdn.inv hn.ne')).const_mul k)).add hdχ
  have hq : 0 < k * (‖H x‖ / ‖x‖) := mul_pos hk (div_pos (norm_pos_iff.2 hne) hn)
  rcases le_or_gt ‖x‖ r with hle | hlt
  · obtain ⟨hkH, hpos⟩ := hsmall hle
    have hq1 : k * (‖H x‖ / ‖x‖) ≤ 1 := by rw [← mul_div_assoc, div_le_one hn]; exact hkH
    have hc0 : 0 ≤ radialCut r ‖x‖ := Real.smoothTransition.nonneg _
    have hc1 : radialCut r ‖x‖ ≤ 1 := Real.smoothTransition.le_one _
    refine ⟨hD, ?_, ?_, ?_⟩
    · show 0 < (1 - radialCut r ‖x‖) * _ + radialCut r ‖x‖
      rcases eq_or_lt_of_le hc1 with h | h
      · rw [h]; norm_num
      · have := mul_pos (sub_pos.2 h) hq
        linarith
    · show (1 - radialCut r ‖x‖) * _ + radialCut r ‖x‖ ≤ 1
      nlinarith
    · -- the derivative along the ray
      have hχ : HasDerivAt (radialCut r) (deriv (radialCut r) ‖x‖) ((fun t : ℝ => t * ‖x‖) 1) := by
        simp only [one_mul]
        exact (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).comp _
          ((differentiableAt_id.sub_const _).div_const _)).hasDerivAt
      have hχ0 : 0 ≤ deriv (radialCut r) ‖x‖ :=
        Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone (by gcongr)
      have hray := hχ.comp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).mul_const ‖x‖)
      have hHray : HasDerivAt (fun t : ℝ => H (t • x)) (fderiv ℝ H x x) 1 :=
        (show HasFDerivAt H (fderiv ℝ H x) ((1 : ℝ) • x) by
          rw [one_smul]; exact hd.hasFDerivAt).comp_hasDerivAt 1
            (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)
      have hnray : HasDerivAt (fun t : ℝ => ‖H (t • x)‖) (⟪H x, fderiv ℝ H x x⟫ / ‖H x‖) 1 := by
        have h2 := hHray.norm_sq.sqrt (by simpa using hne)
        simp only [one_smul, Real.sqrt_sq (norm_nonneg _),
          mul_div_mul_left _ _ (two_ne_zero' ℝ)] at h2
        exact h2
      have hg := ((hray.const_sub 1).mul (hnray.const_mul (k / ‖x‖))).add
        ((hasDerivAt_id (1 : ℝ)).mul hray)
      have heq : (fun t : ℝ => t * normalFactor H k r (t • x)) =ᶠ[𝓝 1] fun t =>
          (1 - (radialCut r ∘ fun t : ℝ => t * ‖x‖) t) * (k / ‖x‖ * ‖H (t • x)‖) +
            t * (radialCut r ∘ fun t : ℝ => t * ‖x‖) t := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
        simp only [normalFactor, Function.comp_apply, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
        have : t ≠ 0 := (mem_Ioi.1 ht).ne'
        field_simp
      rw [(hasDerivAt_radius hD).unique (hg.congr_of_eventuallyEq heq)]
      simp only [Function.comp_apply, id, one_mul, one_smul]
      have h3 : 0 < k / ‖x‖ * (⟪H x, fderiv ℝ H x x⟫ / ‖H x‖) :=
        mul_pos (div_pos hk hn) (div_pos hpos (norm_pos_iff.2 hne))
      have h4 : k / ‖x‖ * ‖H x‖ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hn]; exact hkH
      rcases eq_or_lt_of_le hc1 with h | h
      · rw [h]
        nlinarith [mul_nonneg (mul_nonneg hχ0 hn.le) (sub_nonneg.2 h4)]
      · nlinarith [mul_pos (sub_pos.2 h) h3, mul_nonneg (mul_nonneg hχ0 hn.le) (sub_nonneg.2 h4)]
  · have he : normalFactor H k r =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
      simp [normalFactor, radialCut_of_le hr (le_of_lt hy)]
    refine ⟨hD, ?_, ?_, ?_⟩ <;> simp [he.eq_of_nhds, he.fderiv_eq]

/-- The differential in the point is continuous in both variables. -/
theorem continuousAt_fderiv_uncurry {H : ℝ → E₄ → E₄} {p : ℝ × E₄}
    (h : ContDiffAt ℝ ∞ (uncurry H) p) :
    ContinuousAt (fun q : ℝ × E₄ => fderiv ℝ (H q.1) q.2) p := by
  have h' : ContDiffAt ℝ ∞ (uncurry fun q : ℝ × E₄ => H q.1) (p, p.2) :=
    ContDiffAt.comp (p, p.2) (g := uncurry H) (f := fun z : (ℝ × E₄) × E₄ => (z.1.1, z.2)) h
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (n := 1) (m := 0) (h'.of_le (by simp)) contDiffAt_snd
    (by norm_num)).continuousAt

/-- The differential at a small point is near that at the centre, uniformly in time. -/
theorem eventually_norm_fderiv_sub_lt {H : ℝ → E₄ → E₄} {W : Set (ℝ × E₄)} (hW : IsOpen W)
    (hsub : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E₄) 1 ⊆ W) (hH : ContDiffOn ℝ ∞ (uncurry H) W)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ y in 𝓝 (0 : E₄), ∀ s ∈ Icc (0 : ℝ) 1,
      (s, y) ∈ W ∧ ‖fderiv ℝ (H s) y - fderiv ℝ (H s) 0‖ < η := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hsw : ((s, 0) : ℝ × E₄) ∈ W := hsub ⟨hs, mem_closedBall_self zero_le_one⟩
  have hA := continuousAt_fderiv_uncurry (hH.contDiffAt (hW.mem_nhds hsw))
  have h1 : ContinuousAt (fun q : E₄ × ℝ => fderiv ℝ (H q.2) q.1) ((0 : E₄), s) :=
    ContinuousAt.comp (x := ((0 : E₄), s)) (g := fun q : ℝ × E₄ => fderiv ℝ (H q.1) q.2)
      (f := Prod.swap) hA continuous_swap.continuousAt
  have h2 : ContinuousAt (fun q : E₄ × ℝ => fderiv ℝ (H q.2) (0 : E₄)) ((0 : E₄), s) :=
    ContinuousAt.comp (x := ((0 : E₄), s)) (g := fun q : ℝ × E₄ => fderiv ℝ (H q.1) q.2)
      (f := fun q : E₄ × ℝ => (q.2, (0 : E₄))) hA
      (continuous_snd.prodMk continuous_const).continuousAt
  exact Filter.Eventually.and
    (continuous_swap.continuousAt.preimage_mem_nhds (hW.mem_nhds hsw))
    ((h1.sub h2).norm.eventually_lt continuousAt_const (by simpa using hη))

/-- A continuous family of injective linear maps is bounded below. -/
theorem exists_pos_mul_norm_le {A : ℝ → E₄ →L[ℝ] E₄} (hA : ContinuousOn A (Icc 0 1))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective (A s)) :
    ∃ m > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : E₄, m * ‖v‖ ≤ ‖A s v‖ := by
  have hcv : ContinuousOn (fun p : ℝ × E₄ => ‖A p.1 p.2‖) (Icc 0 1 ×ˢ sphere 0 1) :=
    ((hA.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd).norm
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : E₄) 1)).exists_isMinOn
    ⟨(0, EuclideanSpace.single 0 1), ⟨le_rfl, zero_le_one⟩, by simp⟩ hcv
  refine ⟨‖A p₀.1 p₀.2‖, norm_pos_iff.2 fun h => ne_zero_of_mem_sphere one_ne_zero ⟨_, hp₀.2⟩
    (hinj _ hp₀.1 (h.trans (map_zero _).symm)), fun s hs v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have : ‖A p₀.1 p₀.2‖ ≤ ‖A s (‖v‖⁻¹ • v)‖ :=
      isMinOn_iff.1 hmin ((s, ‖v‖⁻¹ • v) : ℝ × E₄)
        (mk_mem_prod hs (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)))
    rw [map_smul, norm_smul, norm_inv, norm_norm] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hv), mul_comm] at this

/-- **The radius and the bound.** -/
theorem exists_normalRadius {H : ℝ → E₄ → E₄} {W : Set (ℝ × E₄)} (hW : IsOpen W)
    (hsub : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E₄) 1 ⊆ W) (hH : ContDiffOn ℝ ∞ (uncurry H) W)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (H s) 0)) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : E₄, x ≠ 0 → ‖x‖ ≤ r →
      ‖H s x‖ ≤ C * ‖x‖ ∧ 0 < ⟪H s x, fderiv ℝ (H s) x x⟫ := by
  set A : ℝ × E₄ → E₄ →L[ℝ] E₄ := fun p => fderiv ℝ (H p.1) p.2
  have hA : ∀ p ∈ W, ContinuousAt A p := fun p hp =>
    continuousAt_fderiv_uncurry (hH.contDiffAt (hW.mem_nhds hp))
  have hc0 : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × E₄) ∈ W := fun s hs =>
    hsub ⟨hs, mem_closedBall_self zero_le_one⟩
  have hA0 : ContinuousOn (fun s => A (s, 0)) (Icc 0 1) := fun s hs =>
    ((hA _ (hc0 s hs)).comp (f := fun s : ℝ => (s, (0 : E₄)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA0
  obtain ⟨m, hm, hlow⟩ := exists_pos_mul_norm_le hA0 hinj
  have hev : ∀ᶠ y in 𝓝 (0 : E₄), ∀ s ∈ Icc (0 : ℝ) 1,
      (s, y) ∈ W ∧ ‖A (s, y) - A (s, 0)‖ < m / 4 :=
    eventually_norm_fderiv_sub_lt hW hsub hH (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩, max 1 (M + m), le_max_left _ _,
    fun s hs x hx hxr => ?_⟩
  have hxδ : ∀ y ∈ closedBall (0 : E₄) ‖x‖, (s, y) ∈ W ∧ ‖A (s, y) - A (s, 0)‖ < m / 4 :=
    fun y hy => hball (by
      rw [dist_zero_right]
      exact lt_of_le_of_lt ((mem_closedBall_zero_iff.1 hy).trans (hxr.trans (min_le_left _ _)))
        (half_lt_self hδ)) s hs
  have hdiff : ∀ y ∈ closedBall (0 : E₄) ‖x‖, DifferentiableAt ℝ (H s) y := fun y hy =>
    ((hH.contDiffAt (hW.mem_nhds (hxδ y hy).1)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have he1 : ‖H s x - A (s, 0) x‖ ≤ m / 4 * ‖x‖ := by
    have h := (convex_closedBall (0 : E₄) ‖x‖).norm_image_sub_le_of_norm_fderiv_le' hdiff
      (φ := A (s, 0)) (fun y hy => (hxδ y hy).2.le) (mem_closedBall_self (norm_nonneg x))
      (mem_closedBall_zero_iff.2 le_rfl)
    simpa [h0 s hs] using h
  have he2 : ‖fderiv ℝ (H s) x x - A (s, 0) x‖ ≤ m / 4 * ‖x‖ := by
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hxδ x (mem_closedBall_zero_iff.2 le_rfl)).2.le (norm_nonneg x))
  set L := A (s, 0) x
  have hL : m * ‖x‖ ≤ ‖L‖ := hlow s hs x
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨?_, ?_⟩
  · have h1 : ‖H s x‖ ≤ ‖L‖ + m / 4 * ‖x‖ := by linarith [norm_le_norm_add_norm_sub' (H s x) L]
    have h2 : ‖L‖ ≤ M * ‖x‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg x))
    nlinarith [le_max_right 1 (M + m)]
  · have h1 : ⟪H s x, fderiv ℝ (H s) x x⟫ = ‖L‖ ^ 2 + ⟪L, fderiv ℝ (H s) x x - L⟫ +
        ⟪H s x - L, L⟫ + ⟪H s x - L, fderiv ℝ (H s) x x - L⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have h2 := abs_le.1 (abs_real_inner_le_norm L (fderiv ℝ (H s) x x - L))
    have h3 := abs_le.1 (abs_real_inner_le_norm (H s x - L) L)
    have h4 := abs_le.1 (abs_real_inner_le_norm (H s x - L) (fderiv ℝ (H s) x x - L))
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (norm_nonneg L),
      mul_le_mul_of_nonneg_left he2 (norm_nonneg L),
      mul_le_mul he1 he2 (norm_nonneg _) (by positivity), mul_pos hm hxp,
      mul_le_mul_of_nonneg_left hL (norm_nonneg L), mul_le_mul_of_nonneg_left hL
        (mul_pos hm hxp).le]

end FloerLinks.Ball

end
