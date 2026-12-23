/-
Holed round discs and the lowest point of a planar surface below a level.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Domain
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The lowest point of a planar surface

On a planar surface with Morse height and distinct critical values the height has exactly one
lowest point; it is interior, and near it the height increases strictly along the rays from it.

## Main results

* `Kirby.ExoticTrace.IsPlanarMorse.exists_min`: the lowest point.
* `Kirby.ExoticTrace.exists_pos_forall_radial`: the height increases along the rays near a
  non-degenerate local minimum.
-/

open Set Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {f : ℂ → EuclideanSpace ℝ (Fin 3)} {h : ℂ → ℝ}

theorem mem_roundHoledDisc_iff {z : ℂ} :
    z ∈ roundHoledDisc c r ↔ ‖z‖ ≤ 1 ∧ ∀ j, r j ≤ ‖z - c j‖ := by
  simp [roundHoledDisc, dist_eq_norm]

/-- The inside of a holed disc is open. -/
theorem isOpen_roundHoledDisc_inner :
    IsOpen (ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j)) :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

theorem roundHoledDisc_inner_subset :
    ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j) ⊆ roundHoledDisc c r :=
  sdiff_subset_sdiff ball_subset_closedBall (iUnion_mono fun _ => ball_subset_closedBall)

/-- A point of the holed disc is inside or on one of the circles. -/
theorem mem_inner_or_mem_sphere {z : ℂ} (hz : z ∈ roundHoledDisc c r) :
    z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j) ∨ z ∈ sphere (0 : ℂ) 1 ∨
      ∃ j, z ∈ sphere (c j) (r j) := by
  rw [mem_roundHoledDisc_iff] at hz
  by_cases h1 : ‖z‖ = 1
  · exact Or.inr (Or.inl (mem_sphere_zero_iff_norm.2 h1))
  by_cases h2 : ∃ j, ‖z - c j‖ = r j
  · obtain ⟨j, hj⟩ := h2
    exact Or.inr (Or.inr ⟨j, mem_sphere_iff_norm.2 hj⟩)
  push Not at h2
  refine Or.inl ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne hz.1 h1), ?_⟩
  simp only [mem_iUnion, mem_closedBall, dist_eq_norm, not_exists, not_le]
  exact fun j => lt_of_le_of_ne (hz.2 j) (h2 j).symm

/-- The points of the unit circle are points of the outer boundary circle. -/
theorem exists_holeCircle_zero_eq {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ t, holeCircle c r 0 t = z := by
  refine ⟨Complex.arg z, ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at this
  simpa [holeCircle] using this

/-- The points of the circle of a hole are points of its boundary circle. -/
theorem exists_holeCircle_succ_eq {z : ℂ} {j : Fin m} (hz : z ∈ sphere (c j) (r j)) :
    ∃ t, holeCircle c r j.succ t = z := by
  refine ⟨-Complex.arg (z - c j), ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I (z - c j)
  rw [mem_sphere_iff_norm.1 hz] at this
  simp only [holeCircle, Fin.cons_succ, Complex.ofReal_neg, neg_mul, neg_neg, this, add_sub_cancel]

/-- A non-degenerate interior minimum: the height increases along the rays near it. -/
theorem exists_pos_forall_radial (hh : ContDiff ℝ ∞ h) {p₀ : ℂ} (hmin : IsLocalMin h p₀)
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ h) p₀)) :
    ∃ ρ > 0, ∀ z ∈ ball p₀ ρ, z ≠ p₀ → 0 < fderiv ℝ h z (z - p₀) := by
  set H := fderiv ℝ (fderiv ℝ h) p₀ with hH
  have h2 : ContDiff ℝ 2 h := hh.of_le (by exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : HasFDerivAt (fderiv ℝ h) H p₀ :=
    ((h2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p₀).hasFDerivAt
  have hsym : ∀ v w, H v w = H w v := fun v w =>
    ((h2.contDiffAt (x := p₀)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])).eq v w
  have hpsd : ∀ v, 0 ≤ H v v := by
    intro v
    have hline : ContDiff ℝ 2 fun t : ℝ => h (p₀ + t • v) :=
      h2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p₀ + t • v) v t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p₀
    have hd1 : deriv (fun t : ℝ => h (p₀ + t • v)) = fun t => fderiv ℝ h (p₀ + t • v) v :=
      funext fun t => ((h2.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
    have hd2 : deriv (deriv fun t : ℝ => h (p₀ + t • v)) 0 = H v v := by
      rw [hd1]
      have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ h (p₀ + t • v)) (H v) 0 :=
        (hd.congr_fderiv rfl).comp_hasDerivAt_of_eq (0 : ℝ) (hl 0) (by simp)
      exact (by simpa using h3.clm_apply (hasDerivAt_const (0 : ℝ) v) :
        HasDerivAt (fun t : ℝ => fderiv ℝ h (p₀ + t • v) v) (H v v) 0).deriv
    rw [← hd2]
    refine NondegenerateCritical.deriv_deriv_nonneg_of_isLocalMin hline ?_
    have hc : ContinuousAt (fun t : ℝ => p₀ + t • v) 0 := (hl 0).continuousAt
    exact IsLocalMin.comp_continuous (by simpa using hmin) hc
  have hpos : ∀ v, v ≠ 0 → 0 < H v v := by
    intro v hv
    refine lt_of_le_of_ne (hpsd v) fun h0 => hv ?_
    apply hnd
    rw [map_zero]
    ext1 w
    show H v w = 0
    have hexp : ∀ s : ℝ, 0 ≤ s ^ 2 * H w w + 2 * s * H v w := fun s => by
      have e : H (v + s • w) (v + s • w) = s ^ 2 * H w w + 2 * s * H v w := by
        simp only [map_add, map_smul, add_apply,
          smul_apply, smul_eq_mul, hsym w v, ← h0]
        ring
      rw [← e]
      exact hpsd _
    by_contra hne
    have h3 := hexp (-H v w / (H w w + 1))
    have hw : 0 < H w w + 1 := by linarith [hpsd w]
    have e : (-H v w / (H w w + 1)) ^ 2 * H w w + 2 * (-H v w / (H w w + 1)) * H v w =
        -(H v w ^ 2 * (H w w + 2)) / (H w w + 1) ^ 2 := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity), zero_mul] at h3
    nlinarith [mul_pos (mul_self_pos.2 hne) (show (0 : ℝ) < H w w + 2 by linarith)]
  obtain ⟨v₁, hv₁, hv₁min⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (f := fun v => H v v) (by fun_prop : Continuous fun v => H v v).continuousOn
  have hα : 0 < H v₁ v₁ := hpos v₁ fun h0 => by simp [h0] at hv₁
  have h0d : fderiv ℝ h p₀ = 0 := hmin.fderiv_eq_zero
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1
    (hd.isLittleO.def (half_pos hα))
  refine ⟨ρ, hρ, fun z hz hne => ?_⟩
  have hz0 : 0 < ‖z - p₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h4 := hρball z hz
  rw [h0d, sub_zero] at h4
  have h5 : ‖(fderiv ℝ h z - H (z - p₀)) (z - p₀)‖ ≤ H v₁ v₁ / 2 * ‖z - p₀‖ * ‖z - p₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have h6 : H v₁ v₁ * (‖z - p₀‖ * ‖z - p₀‖) ≤ H (z - p₀) (z - p₀) := by
    have hu : (‖z - p₀‖⁻¹ • (z - p₀)) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
    have h7 := hv₁min hu
    simp only [mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul] at h7
    rw [← mul_assoc, ← mul_inv] at h7
    rwa [le_inv_mul_iff₀ (mul_pos hz0 hz0), mul_comm] at h7
  rw [sub_apply, Real.norm_eq_abs] at h5
  nlinarith [(abs_le.1 h5).1, mul_pos (half_pos hα) (mul_pos hz0 hz0)]

variable (hP : IsPlanarEmbedding c r f h)
include hP

/-- The heights on the circles of the holed disc. -/
theorem IsPlanarEmbedding.eq_half {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1 ∨ ∃ j, z ∈ sphere (c j) (r j)) : h z = 1 / 2 := by
  rcases hz with hz | ⟨j, hz⟩
  · obtain ⟨t, rfl⟩ := exists_holeCircle_zero_eq (c := c) (r := r) hz
    exact hP.apply_holeCircle 0 t
  · obtain ⟨t, rfl⟩ := exists_holeCircle_succ_eq hz
    exact hP.apply_holeCircle _ t

/-- The heights of the holed disc are at most `1 / 2`. -/
theorem IsPlanarEmbedding.le_half {z : ℂ} (hz : z ∈ roundHoledDisc c r) : h z ≤ 1 / 2 := by
  rcases mem_inner_or_mem_sphere hz with hz | hz
  · exact (hP.lt_half z hz).le
  · exact (hP.eq_half hz).le

/-- A point lower than `1 / 2` is inside. -/
theorem IsPlanarEmbedding.mem_inner {z : ℂ} (hz : z ∈ roundHoledDisc c r) (hlt : h z < 1 / 2) :
    z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j) := by
  rcases mem_inner_or_mem_sphere hz with hz | hz
  · exact hz
  · exact absurd (hP.eq_half hz) hlt.ne

/-- The critical points of the height in the holed disc are inside and below `1 / 2`. -/
theorem IsPlanarEmbedding.lt_half_of_fderiv_eq_zero {z : ℂ} (hz : z ∈ roundHoledDisc c r)
    (h0 : fderiv ℝ h z = 0) : h z < 1 / 2 := by
  rcases mem_inner_or_mem_sphere hz with hz | hz | ⟨j, hz⟩
  · exact hP.lt_half z hz
  · simpa [h0] using hP.outward_zero z hz
  · simpa [h0] using hP.outward_succ j z hz

omit hP

/-- **The lowest point.**  The height of a planar surface with Morse height has one lowest point,
which is inside the holed disc. -/
theorem IsPlanarMorse.exists_min (hM : IsPlanarMorse c r f h) :
    ∃ p₀ ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j), fderiv ℝ h p₀ = 0 ∧ IsLocalMin h p₀ ∧
      ∀ z ∈ roundHoledDisc c r, z ≠ p₀ → h p₀ < h z := by
  have hin : (ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have h1 : closure (ball (0 : ℂ) 1) ⊆ ⋃ j, closedBall (c j) (r j) :=
      closure_minimal hempty (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    rw [closure_ball _ one_ne_zero] at h1
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h1 (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1))
    simpa using hM.holed.subset j hj
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_roundHoledDisc c r).exists_isMinOn
    (hin.mono roundHoledDisc_inner_subset) hM.contDiff_height.continuous.continuousOn
  obtain ⟨z₁, hz₁⟩ := hin
  have hlt : h p₀ < 1 / 2 :=
    lt_of_le_of_lt (hmin (roundHoledDisc_inner_subset hz₁)) (hM.lt_half z₁ hz₁)
  have hloc : ∀ z ∈ roundHoledDisc c r, h z = h p₀ → IsLocalMin h z := by
    intro z hz he
    filter_upwards [isOpen_roundHoledDisc_inner.mem_nhds
      (hM.toIsPlanarEmbedding.mem_inner hz (he ▸ hlt))] with w hw
    rw [he]
    exact hmin (roundHoledDisc_inner_subset hw)
  refine ⟨p₀, hM.toIsPlanarEmbedding.mem_inner hp₀ hlt, (hloc p₀ hp₀ rfl).fderiv_eq_zero,
    hloc p₀ hp₀ rfl, fun z hz hne => lt_of_le_of_ne (hmin hz) fun he => hne ?_⟩
  exact hM.injOn_critical z hz p₀ hp₀ (hloc z hz he.symm).fderiv_eq_zero
    (hloc p₀ hp₀ rfl).fderiv_eq_zero he.symm

end Kirby.ExoticTrace
