/-
The squeeze of the southern hemisphere of the three-sphere onto a cap about the pole.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Lasagna.GlTwo.Ball.Similarity
import Canon.Lemmas.Lasagna.GlTwo.Coned.SpaceModel
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.SupportedExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The squeeze

A cone of space-time whose directions are the points `upPoint y` goes upwards and has at height
`t` the points `t • mirrorMap y`.  The squeeze is a family of diffeomorphisms of the sphere from
the identity whose last stage carries `stereoInv y` to `upPoint y` for `‖y‖ ≤ 1`: a radial map of
space that is linear far away, followed by a half turn of a plane through the two poles.

## Main definitions and results

* `Lasagna.GlTwo.upPoint`: the upward direction over a point of space, with
  `upPoint_apply_three_pos` and `inv_norm_smul_spaceTime_symm`.
* `Lasagna.GlTwo.exists_radialBlend`: the radial maps alone.
* `Lasagna.GlTwo.squeeze`: the family, with `squeeze_stereoInv`, `contMDiff_squeeze`,
  `contMDiff_squeeze_symm` and `preserves_squeeze`.
-/

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-! ### Upward directions -/

theorem sq_norm_mirror_one (y : R3) :
    ‖spaceTime.symm (Knot.mirrorMap y, (1 : ℝ))‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
  rw [spaceTime_symm_apply, Knot.norm_sq_eq_sum_four, Knot.norm_sq_eq_sum_three,
    Knot.mirrorMap_apply]
  simp
  ring

theorem norm_mirror_one (y : R3) :
    ‖spaceTime.symm (Knot.mirrorMap y, (1 : ℝ))‖ = √(1 + ‖y‖ ^ 2) := by
  rw [← sq_norm_mirror_one, sqrt_sq (norm_nonneg _)]

/-- The upward direction over the point `y`: that of `(mirrorMap y, 1)`. -/
def upPoint (y : R3) : S3 :=
  ⟨(√(1 + ‖y‖ ^ 2))⁻¹ • spaceTime.symm (Knot.mirrorMap y, (1 : ℝ)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_mirror_one, norm_inv, norm_eq_abs,
      abs_of_pos (sqrt_pos.2 (by positivity)),
      inv_mul_cancel₀ (sqrt_pos.2 (by positivity)).ne']⟩

theorem coe_upPoint (y : R3) :
    (upPoint y : E4) = (√(1 + ‖y‖ ^ 2))⁻¹ • spaceTime.symm (Knot.mirrorMap y, (1 : ℝ)) := rfl

/-- The directions over space go upwards. -/
theorem upPoint_apply_three_pos (y : R3) : 0 < (upPoint y : E4) 3 := by
  rw [coe_upPoint, spaceTime_symm_apply]
  simp
  positivity

theorem contMDiff_upPoint : ContMDiff (𝓡 3) (𝓡 3) ∞ upPoint := by
  have h : ContDiff ℝ ∞ fun y : R3 =>
      (√(1 + ‖y‖ ^ 2))⁻¹ • spaceTime.symm (Knot.mirrorMap y, (1 : ℝ)) :=
    (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity).inv
      fun y => (sqrt_pos.2 (by positivity)).ne').smul
        (spaceTime.symm.contDiff.comp (Knot.mirrorMap.contDiff.prodMk contDiff_const))
  exact h.contMDiff.codRestrict_sphere fun y => (upPoint y).2

/-- The direction of a point of space-time above the origin. -/
theorem inv_norm_smul_spaceTime_symm (x : R3) {t : ℝ} (ht : 0 < t) :
    ‖spaceTime.symm (x, t)‖⁻¹ • spaceTime.symm (x, t) =
      (upPoint (Knot.mirrorMap (t⁻¹ • x)) : E4) := by
  have hm : Knot.mirrorMap (Knot.mirrorMap (t⁻¹ • x)) = t⁻¹ • x := by
    simp only [Knot.mirrorMap_apply]
    ext i
    fin_cases i <;> simp
  have e : spaceTime.symm (x, t) = t • spaceTime.symm (t⁻¹ • x, (1 : ℝ)) := by
    rw [← map_smul, Prod.smul_mk, smul_inv_smul₀ ht.ne', smul_eq_mul, mul_one]
  have hn : ‖spaceTime.symm (t⁻¹ • x, (1 : ℝ))‖ = √(1 + ‖Knot.mirrorMap (t⁻¹ • x)‖ ^ 2) := by
    rw [← norm_mirror_one (Knot.mirrorMap (t⁻¹ • x)), hm]
  rw [coe_upPoint, hm, e, norm_smul, hn, norm_eq_abs, abs_of_pos ht, mul_inv, smul_smul]
  congr 1
  field_simp

/-! ### The radial map -/

/-- The factor of the last stage of the radial map on the unit ball. -/
private def exactFactor (u : ℝ) : ℝ := (1 + √2) / (1 + √(1 + u))

/-- The factor of the radial map as a function of the squared distance. -/
private def squeezeProfile (r u : ℝ) : ℝ :=
  1 + smoothTransition r * smoothTransition (2 - u) * (exactFactor u - 1)

private theorem squeezeProfile_of_two_le (r : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    squeezeProfile r u = 1 := by
  simp [squeezeProfile, smoothTransition.zero_of_nonpos (by linarith : 2 - u ≤ 0)]

private theorem squeezeProfile_pos (r u : ℝ) : 0 < squeezeProfile r u := by
  have h0 : 0 < exactFactor u :=
    div_pos (by positivity) (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _))
  have hσ1 : smoothTransition r * smoothTransition (2 - u) ≤ 1 :=
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)
  have hσ0 : 0 ≤ smoothTransition r * smoothTransition (2 - u) :=
    mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  unfold squeezeProfile
  rcases hσ1.eq_or_lt with h | h
  · rw [h]; linarith
  · nlinarith [mul_nonneg hσ0 h0.le]

private theorem contDiffAt_squeezeProfile {q : ℝ × ℝ} (hq : 0 ≤ q.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => squeezeProfile q.1 q.2) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => exactFactor q.2) q :=
    contDiffAt_const.div (contDiffAt_const.add ((contDiffAt_const.add contDiffAt_snd).sqrt
      (by linarith : (1 : ℝ) + q.2 ≠ 0))) (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne'
  exact contDiffAt_const.add (((smoothTransition.contDiff.contDiffAt.comp q contDiffAt_fst).mul
    (smoothTransition.contDiff.contDiffAt.comp q (contDiffAt_const.sub contDiffAt_snd))).mul
      (h1.sub contDiffAt_const))

private theorem exists_hasDerivAt_squeezeProfile (r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ d, HasDerivAt (squeezeProfile r) d u ∧ 0 < squeezeProfile r u + 2 * u * d := by
  set s := √(1 + u)
  have hs : 0 < s := sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 1 + u := sq_sqrt (by linarith)
  have hq : HasDerivAt exactFactor (-(1 + √2) * (1 / (2 * s)) / (1 + s) ^ 2) u := by
    have := ((hasDerivAt_const u (1 + √2)).div
      (((hasDerivAt_id' u).const_add 1).sqrt (by linarith : (1 : ℝ) + u ≠ 0) |>.const_add 1)
        (show 1 + s ≠ 0 by linarith))
    exact this.congr_deriv (by ring)
  set D := deriv smoothTransition (2 - u)
  have hD : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hχ : HasDerivAt (fun u => smoothTransition (2 - u)) (-D) u :=
    ((smoothTransition.contDiff.differentiable (n := ∞) (by simp) (2 - u)).hasDerivAt.comp u
      ((hasDerivAt_id' u).const_sub 2)).congr_deriv (by ring)
  set σ := smoothTransition r
  set χ := smoothTransition (2 - u)
  set q' := -(1 + √2) * (1 / (2 * s)) / (1 + s) ^ 2
  refine ⟨_, ((hχ.const_mul σ).mul (hq.sub_const 1)).const_add 1, ?_⟩
  have hkey : 0 < exactFactor u + 2 * u * q' := by
    have e : exactFactor u + 2 * u * q' = (1 + √2) / (s * (1 + s)) := by
      simp only [exactFactor, q']
      have hu' : u = s ^ 2 - 1 := by linarith
      rw [show √(1 + u) = s from rfl, hu']
      field_simp
      ring
    rw [e]
    positivity
  have hedge : 0 ≤ 2 * u * (-D * (exactFactor u - 1)) := by
    by_cases h1 : u < 1
    · have hd : D = 0 := by
        have hev : smoothTransition =ᶠ[𝓝 (2 - u)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (by linarith : (1 : ℝ) < 2 - u)] with v hv
          exact smoothTransition.one_of_one_le (le_of_lt hv)
        exact hev.deriv_eq.trans (deriv_const _ _)
      simp [hd]
    · have hle : exactFactor u ≤ 1 := by
        rw [exactFactor, div_le_one (by positivity)]
        gcongr
        linarith
      refine mul_nonneg (by linarith) ?_
      nlinarith
  have hσχ1 : σ * χ ≤ 1 :=
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)
  have hσ0 : 0 ≤ σ := smoothTransition.nonneg _
  have hσχ0 : 0 ≤ σ * χ := mul_nonneg hσ0 (smoothTransition.nonneg _)
  have e : squeezeProfile r u + 2 * u * (σ * -D * (exactFactor u - 1) + σ * χ * q') =
      (1 - σ * χ) + σ * χ * (exactFactor u + 2 * u * q') +
        σ * (2 * u * (-D * (exactFactor u - 1))) := by
    simp only [squeezeProfile, σ, χ]
    ring
  rw [e]
  have h3 := mul_nonneg hσ0 hedge
  rcases hσχ1.eq_or_lt with h | h
  · rw [h] at *; linarith
  · nlinarith [mul_nonneg hσχ0 hkey.le]

/-- The radial map, before it is extended to the sphere. -/
private def radialStage (r : ℝ) (y : R3) : R3 := squeezeProfile r (‖y‖ ^ 2) • y

private theorem contDiff_radialStage :
    ContDiff ℝ ∞ fun q : ℝ × R3 => radialStage q.1 q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  exact ((contDiffAt_squeezeProfile (q := (q.1, ‖q.2‖ ^ 2)) (sq_nonneg _)).comp q
    (contDiffAt_fst.prodMk (contDiffAt_snd.norm_sq ℝ))).smul contDiffAt_snd

private theorem bijective_radialStage (r : ℝ) : Bijective (radialStage r) := by
  set f : ℝ → ℝ := fun ρ => ρ * squeezeProfile r (ρ ^ 2)
  have hd : ∀ ρ, ∃ c, 0 < c ∧ HasDerivAt f c ρ := fun ρ => by
    obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_squeezeProfile r (sq_nonneg ρ)
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
    refine ⟨_, hpos, ((hasDerivAt_id' ρ).mul
      (HasDerivAt.comp (h := fun x : ℝ => x ^ 2) ρ hd hp)).congr_deriv ?_⟩
    simp
    ring
  have hmono : StrictMono f := strictMono_of_deriv_pos fun ρ => by
    obtain ⟨c, hc, h⟩ := hd ρ
    rwa [h.deriv]
  have hnorm : ∀ y, ‖radialStage r y‖ = f ‖y‖ := fun y => by
    simp only [radialStage, norm_smul, norm_eq_abs, abs_of_pos (squeezeProfile_pos _ _), f]
    ring
  refine ⟨fun y y' h => ?_, fun w => ?_⟩
  · have e : ‖y‖ = ‖y'‖ := hmono.injective (by rw [← hnorm, ← hnorm, h])
    simp only [radialStage, e] at h
    exact smul_right_injective R3 (squeezeProfile_pos _ _).ne' h
  · set M := max ‖w‖ 2
    have hM : f M = M := by
      have h2 : (2 : ℝ) ≤ M := le_max_right _ _
      simp [f, squeezeProfile_of_two_le r (show (2 : ℝ) ≤ M ^ 2 by nlinarith)]
    have hcont : Continuous f := continuous_iff_continuousAt.2 fun ρ => by
      obtain ⟨c, -, h⟩ := hd ρ
      exact h.continuousAt
    obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc (a := 0) (b := M)
      ((norm_nonneg w).trans (le_max_left _ 2)) hcont.continuousOn
      (show ‖w‖ ∈ Icc (f 0) (f M) from ⟨by simp [f], hM.symm ▸ le_max_left _ _⟩)
    set p := squeezeProfile r (ρ ^ 2)
    have hp : 0 < p := squeezeProfile_pos _ _
    refine ⟨p⁻¹ • w, ?_⟩
    have hn : ‖p⁻¹ • w‖ = ρ := by
      rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos hp, ← e]
      simp only [f]
      field_simp
      exact mul_comm _ _
    simp only [radialStage, hn]
    exact smul_inv_smul₀ hp.ne' w

private theorem injective_fderiv_radialStage (r : ℝ) (y : R3) :
    Injective (fderiv ℝ (radialStage r) y) := by
  obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_squeezeProfile r (sq_nonneg ‖y‖)
  have h := (HasDerivAt.comp_hasFDerivAt (f := fun z : R3 => ‖z‖ ^ 2) y hd
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt).smul (hasFDerivAt_id y)
  have h' : HasFDerivAt (radialStage r) _ y := h.congr_of_eventuallyEq
    (Eventually.of_forall fun z => rfl)
  rw [h'.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, comp_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
  set p := squeezeProfile r (‖y‖ ^ 2)
  have hin := congrArg (⟪y, ·⟫) hv
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at hin
  have h0 : ⟪y, v⟫ = 0 := by
    have h1 : (p + 2 * ‖y‖ ^ 2 * d) * ⟪y, v⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h1).resolve_left hpos.ne'
  simp only [h0, mul_zero, zero_smul, add_zero] at hv
  exact (smul_eq_zero.1 hv).resolve_left (squeezeProfile_pos _ _).ne'

/-- The radial maps as diffeomorphisms of the sphere. -/
private theorem exists_radialFamily :
    ∃ Φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => Φ q.1 q.2) ∧
      (∀ r y, Φ r (Knot.stereoInv y) = Knot.stereoInv (radialStage r y)) ∧
      ∀ r, radialStage r = id → ∀ x, Φ r x = x := by
  obtain ⟨Φ, h1, h2, h3, -⟩ := Manifold.exists_diffeomorph_family_extend (I := 𝓡 3) (J := 𝓡 3)
    Knot.isOpenEmbedding_stereoInv Knot.contMDiff_stereoInv
    (fun p => ⟨Knot.mfderiv_stereoInv_injective p, (LinearMap.injective_iff_surjective
      (f := ((show R3 →L[ℝ] R3 from mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv p) : R3 →ₗ[ℝ] R3))).1
        (Knot.mfderiv_stereoInv_injective p)⟩)
    (g := radialStage)
    (contDiff_radialStage.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    bijective_radialStage
    (fun r p => Manifold.bijective_mfderiv_of_injective (by
      rw [mfderiv_eq_fderiv]; exact injective_fderiv_radialStage r p))
    (isCompact_closedBall (0 : R3) 2) fun r p hp => by
      rw [mem_closedBall_zero_iff, not_le] at hp
      simp [radialStage, squeezeProfile_of_two_le r (show (2 : ℝ) ≤ ‖p‖ ^ 2 by nlinarith)]
  exact ⟨Φ, h1, h2, h3⟩

private theorem half_le_squeezeProfile (r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    1 / 2 ≤ squeezeProfile r u := by
  rcases le_or_gt 2 u with h | h
  · rw [squeezeProfile_of_two_le r h]; norm_num
  have hq : 1 / 2 ≤ exactFactor u := by
    rw [exactFactor, le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _))]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 1 + u by linarith), sqrt_nonneg (1 + u), sqrt_nonneg 2,
      sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h0 : 0 ≤ smoothTransition r * smoothTransition (2 - u) :=
    mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have h1 : smoothTransition r * smoothTransition (2 - u) ≤ 1 :=
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)
  unfold squeezeProfile
  nlinarith [mul_le_mul_of_nonneg_left hq h0]

/-- **The radial blend**: a family of radial maps of space from the identity, each extended to the
sphere, that at the last stage scales a point `y` of the unit ball by the exact factor. -/
theorem exists_radialBlend :
    ∃ (Φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (φ : ℝ → R3 → R3),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => (Φ q.1).symm q.2) ∧
      (∀ r, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (Φ r)) ∧
      ContDiff ℝ ∞ (fun q : ℝ × R3 => φ q.1 q.2) ∧
      (∀ r y, Φ r (Knot.stereoInv y) = Knot.stereoInv (φ r y)) ∧
      (∀ r y, φ r (Knot.mirrorMap y) = Knot.mirrorMap (φ r y)) ∧
      (∀ r y, ‖y‖ ≤ 2 * ‖φ r y‖) ∧
      (∀ r y, Injective (fderiv ℝ (φ r) y)) ∧
      (∀ r y, ‖y‖ ≤ 1 →
        φ r y = (1 + smoothTransition r * ((1 + √2) / (1 + √(1 + ‖y‖ ^ 2)) - 1)) • y) ∧
      ∀ r ≤ 0, ∀ x, Φ r x = x := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_radialFamily
  have hid : ∀ r ≤ 0, ∀ x, Φ r x = x := fun r hr => h3 r (funext fun y => by
    simp [radialStage, squeezeProfile, smoothTransition.zero_of_nonpos hr])
  have hm : ∀ y : R3, ‖Knot.mirrorMap y‖ = ‖y‖ := norm_mirrorMap
  refine ⟨Φ, radialStage, h1,
    fun _ => Manifold.contMDiffAt_symm_family h1 BoundarylessManifold.isInteriorPoint, fun r =>
      Manifold.Orientation.preserves_of_diffeomorph_family _ Φ h1
        (Diffeomorph.ext fun x => hid 0 le_rfl x) r,
    contDiff_radialStage, h2, fun r y => by simp [radialStage, hm],
    fun r y => ?_, injective_fderiv_radialStage, fun r y hy => ?_, hid⟩
  · rw [radialStage, norm_smul, norm_eq_abs, abs_of_pos (squeezeProfile_pos _ _)]
    nlinarith [half_le_squeezeProfile r (sq_nonneg ‖y‖), norm_nonneg y]
  · have hu : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    simp [radialStage, squeezeProfile, exactFactor,
      smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 - ‖y‖ ^ 2)]

/-! ### Turns of the plane of the last two coordinates -/

/-- The rotation of the plane of the last two coordinates by the angle `θ`. -/
private def planeTurnVec (θ : ℝ) (x : E4) : E4 :=
  !₂[x 0, x 1, cos θ * x 2 - sin θ * x 3, sin θ * x 2 + cos θ * x 3]

private theorem norm_planeTurnVec (θ : ℝ) (x : E4) : ‖planeTurnVec θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Knot.norm_sq_eq_sum_four,
    Knot.norm_sq_eq_sum_four]
  simp [planeTurnVec]
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * sin_sq_add_cos_sq θ

private theorem planeTurnVec_neg (θ : ℝ) (x : E4) : planeTurnVec (-θ) (planeTurnVec θ x) = x := by
  ext i
  fin_cases i <;> simp [planeTurnVec]
  · linear_combination x 2 * sin_sq_add_cos_sq θ
  · linear_combination x 3 * sin_sq_add_cos_sq θ

private theorem contDiff_planeTurnVec :
    ContDiff ℝ ∞ fun q : ℝ × E4 => planeTurnVec q.1 q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [planeTurnVec] <;> fun_prop

private theorem contMDiff_planeTurnSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold J ∞ X] {θ : X → ℝ} (hθ : ContMDiff J 𝓘(ℝ, ℝ) ∞ θ) {y : X → S3}
    (hy : ContMDiff J (𝓡 3) ∞ y) :
    ContMDiff J (𝓡 3) ∞ fun x => (⟨planeTurnVec (θ x) (y x), mem_sphere_zero_iff_norm.2
      ((norm_planeTurnVec _ _).trans (norm_eq_of_mem_sphere _))⟩ : S3) :=
  (contDiff_planeTurnVec.contMDiff.comp
    (hθ.prodMk_space ((contMDiff_coe_sphere (n := 3)).comp hy))).codRestrict_sphere _

/-- The rotation of the sphere by the angle `θ` in the plane of the last two coordinates. -/
private def planeTurn (θ : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun x := ⟨planeTurnVec θ x, mem_sphere_zero_iff_norm.2
    ((norm_planeTurnVec _ _).trans (norm_eq_of_mem_sphere _))⟩
  invFun x := ⟨planeTurnVec (-θ) x, mem_sphere_zero_iff_norm.2
    ((norm_planeTurnVec _ _).trans (norm_eq_of_mem_sphere _))⟩
  left_inv x := Subtype.ext (planeTurnVec_neg θ x)
  right_inv x := Subtype.ext (by simpa using planeTurnVec_neg (-θ) x)
  contMDiff_toFun := contMDiff_planeTurnSphere contMDiff_const contMDiff_id
  contMDiff_invFun := contMDiff_planeTurnSphere contMDiff_const contMDiff_id

private theorem coe_planeTurn (θ : ℝ) (x : S3) : (planeTurn θ x : E4) = planeTurnVec θ x := rfl

/-! ### The squeeze -/

/-- The scale of the squeeze at a time. -/
private def squeezeScale (r : ℝ) : ℝ := 1 + smoothTransition r * ((1 + √2)⁻¹ - 1)

private theorem squeezeScale_pos (r : ℝ) : 0 < squeezeScale r :=
  simScale_pos (by positivity) r

/-- Similarities are smooth in the factor and the point. -/
theorem contMDiff_simSphere_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold J ∞ X] {s : X → ℝ} (hs : ContMDiff J 𝓘(ℝ, ℝ) ∞ s)
    (hpos : ∀ x, 0 < s x)
    {y : X → S3} (hy : ContMDiff J (𝓡 3) ∞ y) :
    ContMDiff J (𝓡 3) ∞ fun x => simSphere 0 (hpos x) (y x) := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : ℝ × E4 => z.2 j := fun j =>
    (contDiff_euclidean.1 contDiff_id j).comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun z : ℝ × E4 => simWeight 0 z.2 := by
    simp only [simWeight]
    simpa using contDiff_const.add (hc 3)
  have hd : ContDiff ℝ ∞ fun z : ℝ × E4 => simDenom 0 z.1 z.2 :=
    ((contDiff_fst.pow 2).mul hw).add (contDiff_const.sub (hc 3))
  have hn : ContDiff ℝ ∞ fun z : ℝ × E4 => (!₂[2 * z.1 * z.2 0, 2 * z.1 * z.2 1,
      2 * z.1 * z.2 2, z.1 ^ 2 * simWeight 0 z.2 - (1 - z.2 3)] : E4) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;>
      first
      | exact ((contDiff_const.mul contDiff_fst).mul (hc _))
      | exact ((contDiff_fst.pow 2).mul hw).sub (contDiff_const.sub (hc 3))
  have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × E4 => simMap 0 z.1 z.2)
      {z | simDenom 0 z.1 z.2 ≠ 0} :=
    ((hd.contDiffOn.inv fun _ hz => hz).smul hn.contDiffOn).congr fun z _ => by simp [simMap]
  have h2 : ContMDiff J 𝓘(ℝ, E4) ∞ fun x => simMap 0 (s x) (y x) :=
    hmap.contMDiffOn.comp_contMDiff (hs.prodMk_space ((contMDiff_coe_sphere (n := 3)).comp hy))
      fun x => (simDenom_pos 0 (hpos x) _).ne'
  exact h2.codRestrict_sphere fun x => (simSphere 0 (hpos x) (y x)).2

/-- The similarity of factor `1` about the origin moves nothing. -/
theorem simSphere_zero_one (x : S3) {s : ℝ} (hs : 0 < s) (h : s = 1) : simSphere 0 hs x = x := by
  subst h
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [simSphere, simMap, simDenom, simWeight] <;> ring

/-- The squeeze of the southern hemisphere onto a cap about the pole, from the identity. -/
def squeeze (r : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  ((exists_radialFamily.choose r).trans (similarity 0 (squeezeScale r) (squeezeScale_pos r))).trans
    (planeTurn (π * smoothTransition r))

private theorem squeeze_apply (r : ℝ) (x : S3) :
    squeeze r x = planeTurn (π * smoothTransition r)
      (simSphere 0 (squeezeScale_pos r) (exists_radialFamily.choose r x)) := rfl

/-- The squeeze starts from the identity. -/
theorem squeeze_of_nonpos {r : ℝ} (hr : r ≤ 0) (x : S3) : squeeze r x = x := by
  have h0 : smoothTransition r = 0 := smoothTransition.zero_of_nonpos hr
  have hφ : exists_radialFamily.choose r x = x :=
    exists_radialFamily.choose_spec.2.2 r (funext fun y => by
      simp [radialStage, squeezeProfile, h0]) x
  refine Subtype.ext ?_
  rw [squeeze_apply, hφ, simSphere_zero_one x (squeezeScale_pos r) (by simp [squeezeScale, h0]),
    coe_planeTurn, h0, mul_zero]
  ext i
  fin_cases i <;> simp [planeTurnVec]

/-- The squeeze is jointly smooth. -/
theorem contMDiff_squeeze :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => squeeze q.1 q.2 :=
  contMDiff_planeTurnSphere (θ := fun q : ℝ × S3 => π * smoothTransition q.1)
    (((contDiff_const.mul smoothTransition.contDiff).contMDiff).comp contMDiff_fst)
    (contMDiff_simSphere_zero (s := fun q : ℝ × S3 => squeezeScale q.1)
      (((contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)).contMDiff).comp
        contMDiff_fst) (fun q => squeezeScale_pos q.1)
      exists_radialFamily.choose_spec.1)

/-- The inverses of the squeeze are jointly smooth. -/
theorem contMDiff_squeeze_symm :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => (squeeze q.1).symm q.2 := fun _ =>
  Manifold.contMDiffAt_symm_family contMDiff_squeeze BoundarylessManifold.isInteriorPoint

/-- From time `1` on the squeeze stands still. -/
theorem squeeze_of_one_le {r : ℝ} (hr : 1 ≤ r) (x : S3) : squeeze r x = squeeze 1 x := by
  have h1 : smoothTransition r = smoothTransition 1 := by
    rw [smoothTransition.one_of_one_le hr, smoothTransition.one_of_one_le le_rfl]
  have hφ : exists_radialFamily.choose r x = exists_radialFamily.choose 1 x := by
    by_cases hx : x = Knot.spherePole
    · have hfix : ∀ s, exists_radialFamily.choose s Knot.spherePole = Knot.spherePole := fun s => by
        by_contra h
        obtain ⟨y, hy⟩ : ∃ y, Knot.stereoInv y = exists_radialFamily.choose s Knot.spherePole :=
          ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole h⟩
        obtain ⟨z, rfl⟩ := (bijective_radialStage s).2 y
        rw [← exists_radialFamily.choose_spec.2.1] at hy
        exact Knot.stereoInv_ne_spherePole z ((exists_radialFamily.choose s).injective hy)
      rw [hx, hfix, hfix]
    · obtain ⟨y, rfl⟩ : ∃ y, Knot.stereoInv y = x :=
        ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole hx⟩
      rw [exists_radialFamily.choose_spec.2.1 r y, exists_radialFamily.choose_spec.2.1 1 y]
      simp only [radialStage, squeezeProfile, h1]
  refine Subtype.ext ?_
  simp only [squeeze_apply, coe_planeTurn, hφ, h1, simSphere, squeezeScale]

/-- **The last stage of the squeeze** carries the closed southern hemisphere onto a cap of upward
directions, by the inverse stereographic projection read as upward directions. -/
theorem squeeze_stereoInv {y : R3} (hy : ‖y‖ ≤ 1) :
    squeeze 1 (Knot.stereoInv y) = upPoint y := by
  have hσ : smoothTransition (1 : ℝ) = 1 := smoothTransition.one_of_one_le le_rfl
  have hu : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  set s := √(1 + ‖y‖ ^ 2) with hsdef
  have hs : 0 < s := sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 1 + ‖y‖ ^ 2 := sq_sqrt (by positivity)
  have hstage : squeezeScale 1 • radialStage 1 y = (1 + s)⁻¹ • y := by
    simp only [squeezeScale, radialStage, squeezeProfile, hσ,
      smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 - ‖y‖ ^ 2), exactFactor, one_mul,
      add_sub_cancel, smul_smul, ← hsdef]
    congr 1
    field_simp
  refine Subtype.ext ?_
  rw [squeeze_apply, exists_radialFamily.choose_spec.2.1, simSphere_stereoInv, sub_zero, hstage,
    coe_planeTurn, coe_upPoint, hσ, mul_one, spaceTime_symm_apply, Knot.stereoInv_apply,
    Knot.mirrorMap_apply, ← hsdef]
  have hn : ‖(1 + s)⁻¹ • y‖ ^ 2 = (s - 1) / (1 + s) := by
    rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + s), mul_pow]
    field_simp
    nlinarith [hs2]
  ext i
  fin_cases i <;> simp [planeTurnVec, hn] <;> field_simp <;> ring_nf <;> field_simp

/-- The squeeze keeps the orientation. -/
theorem preserves_squeeze (r : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (squeeze r) :=
  Manifold.Orientation.preserves_of_diffeomorph_family _ squeeze contMDiff_squeeze
    (Diffeomorph.ext fun x => squeeze_of_nonpos le_rfl x) r

end Lasagna.GlTwo

end
