/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Skein.CompressInterval
import Canon.Lemmas.Skein.HalfPlaneMoebius
import Canon.Lemmas.Skein.SLnWeb.StandardWall

/-!
# Diffeomorphisms of the half-plane with a given germ at a boundary point

A smooth map of the plane which keeps the line `x₀ = 0` near a point of it, with positive
Jacobian there, is near that point a diffeomorphism of the plane which keeps the two sides of the
line and is supported in a strip of width two around the point.

## Main statements

* `FurtherTheorems.SLnInjective.exists_isIsotopy_eq_germ`: the isotopy with compact support.
* `FurtherTheorems.SLnInjective.exists_diffeomorph_port`: the diffeomorphism; it takes the given
  values, at a smaller scale, on the whole window of half-width `1/2` around the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A map of the plane which is smooth near the origin, keeps the line there and has positive
Jacobian and nonnegative first diagonal entry at the origin is near the origin the end of an
isotopy with compact support which keeps the two sides of the line. -/
theorem exists_isIsotopy_eq_germ {Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΘ : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ Θ z) (hline : ∀ᶠ z in 𝓝 0, z 0 = 0 → Θ z 0 = 0)
    (hdet : 0 < (fderiv ℝ Θ 0).det)
    (hnn : 0 ≤ fderiv ℝ Θ 0 (EuclideanSpace.single 0 1) 0) :
    ∃ ρ > 0, ∃ C φ, CompactFamily.IsIsotopy C φ ∧
      (∀ s z, SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (φ s z)) =
        SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z)) ∧
      ∀ z, ‖z‖ ≤ ρ → φ 1 z = Θ z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.and hline)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨r / 3, r / 2, by positivity, by linarith⟩
  let Θ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => χ z • Θ z
  have hin : ∀ z, ‖z‖ ≤ r / 3 → Θ' z = Θ z := fun z hz => by
    show χ z • Θ z = Θ z
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz), one_smul]
  have hev : Θ' =ᶠ[𝓝 0] Θ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (show 0 < r / 3 by positivity)] with z hz
    exact hin z (mem_closedBall_zero_iff.1 hz)
  have hsm : ContDiff ℝ ∞ Θ' := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball 0 r
    · exact χ.contDiffAt.smul (hball z hz).1
    · have h0 : Θ' =ᶠ[𝓝 z] fun _ => 0 := by
        have hz' : z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 2))ᶜ := fun h =>
          hz (Metric.closedBall_subset_ball (by linarith) h)
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz'] with w hw
        show χ w • Θ w = 0
        rw [χ.zero_of_le_dist (not_le.1 fun h => hw (Metric.mem_closedBall.2 h)).le, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  obtain ⟨ρ, hρ, C, φ, hφ, hs, he⟩ := SLnCounit.exists_isIsotopy_eq_germ_halfPlane hsm
    (fun z hz => by
      show (χ z • Θ z) 0 = 0
      by_cases hzr : z ∈ Metric.ball 0 r
      · rw [PiLp.smul_apply, (hball z hzr).2 hz, smul_zero]
      · rw [χ.zero_of_le_dist, zero_smul]
        · rfl
        · rw [Metric.mem_ball, not_lt] at hzr
          exact le_trans (by show r / 2 ≤ r; linarith) hzr)
    (by rwa [hev.fderiv_eq]) (by rwa [hev.fderiv_eq])
  exact ⟨min ρ (r / 3), lt_min hρ (by positivity), C, φ, hφ, hs, fun z hz =>
    (he z (hz.trans (min_le_left _ _))).trans (hin z (hz.trans (min_le_right _ _)))⟩

/-- **Diffeomorphisms with a given germ at a port.**  For a germ at the origin which keeps the line
`x₀ = 0` and its two sides there are, for all small scales `ε`, diffeomorphisms of the plane which
keep the two sides of the line, are the identity off the strip `|x₁ - b| < 1`, and are the germ at
the scale `ε` on the window of half-width `1/2` around the point `b` of the line. -/
theorem exists_diffeomorph_port {Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΘ : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ Θ z) (h0 : Θ 0 = 0)
    (hline : ∀ᶠ z in 𝓝 0, z 0 = 0 → Θ z 0 = 0) (hdet : 0 < (fderiv ℝ Θ 0).det)
    (hnn : 0 ≤ fderiv ℝ Θ 0 (EuclideanSpace.single 0 1) 0) (b : ℝ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ D : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2),
        (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) D ∧
        (∀ p, SignType.sign (D p 0) = SignType.sign (p 0)) ∧ (∀ p, 1 ≤ |p 1 - b| → D p = p) ∧
        ∀ z : EuclideanSpace ℝ (Fin 2), (∀ i, |z i| ≤ 1 / 2) →
          D (!₂[0, b] + z) = !₂[0, b] + Θ (ε • z) := by
  obtain ⟨ρ, hρ, C, φ, hφ, hs, he⟩ := exists_isIsotopy_eq_germ hΘ hline hdet hnn
  -- the plane, squashed into a square
  obtain ⟨c, hc, hc', hcr, hcid⟩ := Bigon.exists_compressLineIcc (l := -1) (lo := -(1 / 2))
    (hi := 1 / 2) (r := 1) (by norm_num) (by norm_num) (by norm_num)
  have hcm : StrictMono c := strictMono_of_deriv_pos hc'
  have hc0 : c 0 = 0 := hcid 0 (by norm_num)
  let q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    !₂[0, b] + !₂[c (z 0), c (z 1)]
  have hq0 : ∀ z, q z 0 = c (z 0) := fun z => by simp [q]
  have hq1 : ∀ z, q z 1 = b + c (z 1) := fun z => by simp [q]
  have hqid : ∀ z : EuclideanSpace ℝ (Fin 2), (∀ i, |z i| ≤ 1 / 2) → q z = !₂[0, b] + z :=
    fun z hz => by
      show !₂[0, b] + !₂[c (z 0), c (z 1)] = !₂[0, b] + z
      rw [hcid _ (abs_le.1 (hz 0)), hcid _ (abs_le.1 (hz 1))]
      congr 1
      ext i
      fin_cases i <;> rfl
  have hqinj : Function.Injective q := fun z w h => by
    have h0 : c (z 0) = c (w 0) := by rw [← hq0, h, hq0]
    have h1 : b + c (z 1) = b + c (w 1) := by rw [← hq1, h, hq1]
    ext i
    fin_cases i
    · exact hcm.injective h0
    · exact hcm.injective (add_left_cancel h1)
  have hqs : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_euclidean.2 fun i => by
    fin_cases i <;>
    exact hc.comp (EuclideanSpace.proj _ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  have hqd : ∀ z, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ q z := fun z => by
    have hd : ∀ i, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => c (w i))
        (deriv c (z i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := fun i =>
      ((hc.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hD : HasFDerivAt q (HalfPlaneBand.planeMap
        (deriv c (z 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (deriv c (z 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) z := by
      refine HasFDerivAt.const_add _ (hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => ?_))
      fin_cases i
      · exact (hd 0).hasFDerivWithinAt
      · exact (hd 1).hasFDerivWithinAt
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun w => hqs.contDiffAt) hD ?_
    have hdet : LinearMap.det (HalfPlaneBand.planeMap
        (deriv c (z 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (deriv c (z 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [HalfPlaneMoebius.det_planeMap]
      have := mul_pos (hc' (z 0)) (hc' (z 1))
      simpa using this.ne'
    exact (LinearMap.equivOfDetNeZero _ hdet).bijective
  -- a radius on which the germ stays in the window
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ContinuousAt Θ 0 from hΘ.self_of_nhds.continuousAt).eventually
      (Metric.closedBall_mem_nhds (Θ 0) (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨min ρ (r / 2), lt_min hρ (by positivity), fun ε hε hε₀ => ?_⟩
  obtain ⟨C', ψ, hψ, hsψ, heψ⟩ := (CompactFamily.isLocalised_add_clm
    (ℓ := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    ((ε - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (κ := ε - 1)
    (by simpa using hε) (fun x => by simp) fun x hx => by simp [hx]) 1
  have hχ : CompactFamily.IsIsotopy _ _ := hφ.comp hψ
  obtain ⟨D, hDo, hDid, hD⟩ := Manifold.exists_diffeomorph_implantOn
    (Manifold.Orientation.euclidean 2) isOpen_univ (fun p _ => hqd p) hqinj.injOn hχ (subset_univ _)
  refine ⟨D, hDo, fun p => ?_, fun p hp => hDid p ?_, fun z hz => ?_⟩
  · by_cases hp : p ∈ range q
    · obtain ⟨z, rfl⟩ := hp
      have hsc : ∀ t, SignType.sign (c t) = SignType.sign t := fun t => by
        rcases lt_trichotomy t 0 with h | h | h
        · rw [sign_neg h, sign_neg (hc0 ▸ hcm h)]
        · rw [h, hc0]
        · rw [sign_pos h, sign_pos (hc0 ▸ hcm h)]
      rw [hD z (mem_univ z), hq0, hq0, hsc, hsc]
      exact (hs 1 _).trans (hsψ 1 z)
    · rw [hDid p fun h => hp (image_subset_range _ _ h)]
  · rintro ⟨z, -, rfl⟩
    rw [hq1, add_sub_cancel_left] at hp
    exact absurd (abs_lt.2 (hcr (z 1))) (not_lt.2 hp)
  · have hz1 : ‖z‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (hz 0) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hz 1) 2
      simp only [Real.norm_eq_abs]
      linarith
    have hεz : ‖ε • z‖ ≤ min ρ (r / 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact (mul_le_of_le_one_right hε.le hz1).trans hε₀
    have hψz : ψ 1 z = ε • z := by
      rw [heψ z hz1]
      simp [sub_smul]
    rw [← hqid z hz, hD z (mem_univ z)]
    show q (φ 1 (ψ 1 z)) = _
    rw [hψz, he _ (hεz.trans (min_le_left _ _)), hqid]
    intro i
    have h := hball (ε • z) (mem_ball_zero_iff.2
      (lt_of_le_of_lt (hεz.trans (min_le_right _ _)) (by linarith)))
    rw [h0, dist_zero_right] at h
    exact (PiLp.norm_apply_le _ i).trans h

end FurtherTheorems.SLnInjective
