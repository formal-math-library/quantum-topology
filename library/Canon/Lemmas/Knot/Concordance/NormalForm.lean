import Canon.Lemmas.Knot.Concordance.RaisingFlow
import Canon.Lemmas.Knot.Concordance.Periodize
import Canon.Lemmas.Knot.Concordance.Perturbation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The normal form of a concordance at a nondegenerate critical point

Near a nondegenerate critical point `c` of the height of a concordance `F`, the concordance may
be replaced, inside arbitrarily small discs about the deck translates of `c`, by its Taylor
model: affine in the space coordinate and quadratic in the height.  The replacement is
`F + b • (T - F)` for the Taylor model `T` and a cutoff `b` at the scale of the disc, made
periodic under the deck translation.

## Main results

* `Knot.exists_plane_cutoff`: a cutoff function on the plane with bounded derivative.
* `Knot.exists_forall_quadratic_model`: the first and second order Taylor estimates at a critical
  point.
* `Knot.IsSlabMap.exists_normalForm_of_close`: the normal form, given the stability of slab
  maps under perturbations which are small in derivative and supported in small discs about the
  deck translates of the critical point.
* `Knot.IsSlabMap.exists_normalForm`: the normal form of a slab map at a nondegenerate critical
  point of its height whose value is an inner point of the set of heights.
-/

open Set Filter Topology
open scoped NNReal ContDiff Manifold

noncomputable section

namespace Knot

/-- A smooth function on the plane with values in `[0, 1]` which is `1` on the disc of radius
`1 / 2` about the origin, vanishes outside the disc of radius `3 / 4`, and has bounded
derivative. -/
theorem exists_plane_cutoff :
    ∃ (β : ℝ × ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ β ∧ (∀ v, 0 ≤ β v) ∧ (∀ v, β v ≤ 1) ∧
      (∀ v, ‖v‖ ≤ 1 / 2 → β v = 1) ∧ (∀ v, 3 / 4 ≤ ‖v‖ → β v = 0) ∧ 0 ≤ M ∧
      ∀ v, ‖fderiv ℝ β v‖ ≤ M := by
  obtain ⟨χ, hχ, hχ0, hχ1, hχone, hχzero⟩ :=
    exists_contDiff_cutoff_Icc (-(1 / 2)) (1 / 2) (show (0 : ℝ) < 1 / 4 by norm_num)
  set β : ℝ × ℝ → ℝ := fun v => χ v.1 * χ v.2 with hβ
  have hβsm : ContDiff ℝ ∞ β := (hχ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hzero : ∀ v : ℝ × ℝ, 3 / 4 ≤ ‖v‖ → β v = 0 := fun v hv => by
    rw [Prod.norm_def, le_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hv
    rcases hv with hv | hv
    · have : χ v.1 = 0 := hχzero _ fun hmem => by
        have h3 : |v.1| < 3 / 4 := abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        linarith
      simp only [hβ, this, zero_mul]
    · have : χ v.2 = 0 := hχzero _ fun hmem => by
        have h3 : |v.2| < 3 / 4 := abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        linarith
      simp only [hβ, this, mul_zero]
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
    (hβsm.continuous_fderiv (by simp)).continuousOn
  refine ⟨β, max M₀ 0, hβsm, fun v => mul_nonneg (hχ0 _) (hχ0 _),
    fun v => mul_le_one₀ (hχ1 _) (hχ0 _) (hχ1 _), fun v hv => ?_, hzero, le_max_right _ _,
    fun v => ?_⟩
  · have h1 : |v.1| ≤ 1 / 2 := (norm_fst_le v).trans hv
    have h2 : |v.2| ≤ 1 / 2 := (norm_snd_le v).trans hv
    have e1 : χ v.1 = 1 := hχone _ ⟨by linarith [(abs_le.1 h1).1], (abs_le.1 h1).2⟩
    have e2 : χ v.2 = 1 := hχone _ ⟨by linarith [(abs_le.1 h2).1], (abs_le.1 h2).2⟩
    simp only [hβ, e1, e2, mul_one]
  · by_cases hv : ‖v‖ ≤ 1
    · exact (hM₀ v (by simpa using hv)).trans (le_max_left _ _)
    · have hev : β =ᶠ[𝓝 v] fun _ => 0 := by
        have hopen : IsOpen {w : ℝ × ℝ | 3 / 4 < ‖w‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (show (3 : ℝ) / 4 < ‖v‖ by linarith [not_le.1 hv])]
          with w hw
        exact hzero w (le_of_lt hw)
      rw [hev.fderiv_eq]
      simp

/-- A smooth map which vanishes at `c` together with its derivative has small derivative near
`c` and is small compared with the distance to `c`. -/
theorem exists_forall_norm_fderiv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ × ℝ → V} {c : ℝ × ℝ} (hR : ContDiff ℝ ∞ R) (h0 : R c = 0)
    (h1 : fderiv ℝ R c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p, ‖p - c‖ ≤ δ → ‖fderiv ℝ R p‖ ≤ ε ∧ ‖R p‖ ≤ ε * ‖p - c‖ := by
  have hcont : ContinuousAt (fderiv ℝ R) c := (hR.continuous_fderiv (by simp)).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont ε hε
  have hbound : ∀ p ∈ Metric.closedBall c (δ / 2), ‖fderiv ℝ R p‖ ≤ ε := fun p hp => by
    have h2 : dist p c < δ := lt_of_le_of_lt (Metric.mem_closedBall.1 hp) (by linarith)
    have h3 := hδ' h2
    rw [h1, dist_zero_right] at h3
    exact h3.le
  refine ⟨δ / 2, by positivity, fun p hp => ?_⟩
  have hp' : p ∈ Metric.closedBall c (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hp
  refine ⟨hbound p hp', ?_⟩
  have h2 := (convex_closedBall c (δ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hR.differentiable (by simp) x) hbound
    (Metric.mem_closedBall_self (by positivity)) hp'
  rwa [h0, sub_zero] at h2

/-- The derivative of the quadratic Taylor model of a smooth function at a point `c` is the
second derivative of the function at `c`, applied to the displacement from `c`. -/
theorem hasFDerivAt_quadratic_model {g : ℝ × ℝ → ℝ} (c : ℝ × ℝ) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) :
    HasFDerivAt (fun p => g c + fderiv ℝ (fderiv ℝ g) c (p - c) (p - c) / 2)
      (fderiv ℝ (fderiv ℝ g) c (p - c)) p := by
  have hsymm : IsSymmSndFDerivAt ℝ g c := hg.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  have hu : HasFDerivAt (fun p : ℝ × ℝ => p - c) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).sub_const c
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ g) c (p - c))
      ((fderiv ℝ (fderiv ℝ g) c).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    (fderiv ℝ (fderiv ℝ g) c).hasFDerivAt.comp p hu
  have h2 := ((h1.clm_apply hu).mul_const (2⁻¹ : ℝ)).const_add (g c)
  have e : (fun p : ℝ × ℝ => g c + fderiv ℝ (fderiv ℝ g) c (p - c) (p - c) / 2) =
      fun p : ℝ × ℝ => g c + fderiv ℝ (fderiv ℝ g) c (p - c) (p - c) * 2⁻¹ := by
    funext q
    rw [div_eq_mul_inv]
  rw [e]
  have e2 : fderiv ℝ (fderiv ℝ g) c (p - c) = (2⁻¹ : ℝ) •
      ((fderiv ℝ (fderiv ℝ g) c (p - c)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) +
        ((fderiv ℝ (fderiv ℝ g) c).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))).flip (p - c)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hsymm v (p - c)]
    ring
  rw [e2]
  exact h2

/-- Near a critical point `c` of a smooth function `g`, the derivative of `g` is the second
derivative at `c` applied to the displacement, and `g` is its quadratic Taylor model, up to
errors which are small compared with the displacement and with its square. -/
theorem exists_forall_quadratic_model {g : ℝ × ℝ → ℝ} {c : ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : fderiv ℝ g c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p, ‖p - c‖ ≤ δ →
      ‖fderiv ℝ g p - fderiv ℝ (fderiv ℝ g) c (p - c)‖ ≤ ε * ‖p - c‖ ∧
      |g c + fderiv ℝ (fderiv ℝ g) c (p - c) (p - c) / 2 - g p| ≤ ε * ‖p - c‖ ^ 2 := by
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) c) c :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) c).hasFDerivAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hd.isLittleO.def hε)
  have hfirst : ∀ p, ‖p - c‖ ≤ δ / 2 →
      ‖fderiv ℝ g p - fderiv ℝ (fderiv ℝ g) c (p - c)‖ ≤ ε * ‖p - c‖ := fun p hp => by
    have h2 : dist p c < δ := by
      rw [dist_eq_norm]
      linarith
    have h3 := hδ' h2
    rwa [hc, sub_zero] at h3
  refine ⟨δ / 2, by positivity, fun p hp => ⟨hfirst p hp, ?_⟩⟩
  -- the remainder of the quadratic model
  set R : ℝ × ℝ → ℝ := fun p => g c + fderiv ℝ (fderiv ℝ g) c (p - c) (p - c) / 2 - g p with hR
  have hRd : ∀ q, HasFDerivAt R (fderiv ℝ (fderiv ℝ g) c (q - c) - fderiv ℝ g q) q := fun q =>
    (hasFDerivAt_quadratic_model c hg q).sub (hg.differentiable (by simp) q).hasFDerivAt
  have hbound : ∀ q ∈ Metric.closedBall c ‖p - c‖, ‖fderiv ℝ R q‖ ≤ ε * ‖p - c‖ := fun q hq => by
    have hq' : ‖q - c‖ ≤ ‖p - c‖ := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hq
    rw [(hRd q).fderiv, norm_sub_rev]
    exact (hfirst q (hq'.trans hp)).trans (mul_le_mul_of_nonneg_left hq' hε.le)
  have h2 := (convex_closedBall c ‖p - c‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hRd x).differentiableAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg _)) (show p ∈ Metric.closedBall c ‖p - c‖ by
      rw [Metric.mem_closedBall, dist_eq_norm])
  have h3 : R c = 0 := by simp [hR]
  rw [h3, sub_zero, Real.norm_eq_abs] at h2
  calc |R p| ≤ ε * ‖p - c‖ * ‖p - c‖ := h2
    _ = ε * ‖p - c‖ ^ 2 := by ring

/-- The derivative of a function with derivative bounded by `M`, rescaled by the factor `ρ⁻¹`
about a point, is bounded by `M / ρ`. -/
theorem norm_fderiv_comp_smul_sub_le {β : ℝ × ℝ → ℝ} {M : ℝ} (hβ : ContDiff ℝ ∞ β)
    (hM : ∀ v, ‖fderiv ℝ β v‖ ≤ M) (c : ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fun p => β (ρ⁻¹ • (p - c))) p‖ ≤ M / ρ := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ => ρ⁻¹ • (p - c))
      (ρ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    ((hasFDerivAt_id p).sub_const c).const_smul ρ⁻¹
  have h := (hβ.differentiable (by simp) (ρ⁻¹ • (p - c))).hasFDerivAt.comp p hu
  have h1 : fderiv ℝ (fun p => β (ρ⁻¹ • (p - c))) p =
      (fderiv ℝ β (ρ⁻¹ • (p - c))).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) := h.fderiv
  rw [h1]
  have h2 : ‖ρ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ ρ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    calc ρ⁻¹ * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ ρ⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_pos.2 hρ).le
      _ = ρ⁻¹ := mul_one _
  calc ‖(fderiv ℝ β (ρ⁻¹ • (p - c))).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))‖
      ≤ ‖fderiv ℝ β (ρ⁻¹ • (p - c))‖ * ‖ρ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * ρ⁻¹ := mul_le_mul (hM _) h2 (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
    _ = M / ρ := (div_eq_mul_inv M ρ).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × ℝ → E × ℝ}

/-- **Normal form at a nondegenerate critical point**, given the stability of slab maps under
small local perturbations: if every map which agrees with the slab map `F` outside small discs
about the deck translates of `c` and is close to `F` in derivative on these discs is again a
slab map for the same set of heights, then for every small `ρ` there is such a slab map which
agrees with `F` outside the discs of radius `ρ`, is the Taylor model (affine in the space
coordinate, quadratic in the height) on the disc of radius `ρ / 2` about `c`, has the same
critical points, and whose height stays within a multiple of `ρ ^ 2` of the critical value on
the disc of radius `ρ`. -/
theorem IsSlabMap.exists_normalForm_of_close {S : Set ℝ} (hF : IsSlabMap F S) {c : ℝ × ℝ}
    (hc : fderiv ℝ (fun p => (F p).2) c = 0)
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) c))
    (hpert : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ F' : ℝ × ℝ → E × ℝ, ContDiff ℝ ∞ F' → (∀ p, F' (p + deck 1) = F' p) →
      (∀ p, (∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖) → F' p = F p) →
      (∀ p, ‖p - c‖ < ρ → ‖fderiv ℝ F' p - fderiv ℝ F p‖ ≤ ε₀) → IsSlabMap F' S) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ F' : ℝ × ℝ → E × ℝ, IsSlabMap F' S ∧
      (∀ p, (∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖) → F' p = F p) ∧
      (∀ w : ℝ × ℝ, ‖w‖ ≤ ρ / 2 → F' (c + w) = ((F c).1 + fderiv ℝ (fun p => (F p).1) c w,
        (F c).2 + fderiv ℝ (fderiv ℝ fun p => (F p).2) c w w / 2)) ∧
      (∀ p, fderiv ℝ (fun p => (F' p).2) p = 0 ↔ fderiv ℝ (fun p => (F p).2) p = 0) ∧
      ∀ p, ‖p - c‖ < ρ → |(F' p).2 - (F c).2| ≤ C * ρ ^ 2 := by
  obtain ⟨ρP, hρP, ε₀, hε₀, hP⟩ := hpert
  obtain ⟨β, M, hβsm, hβ0, hβ1, hβone, hβzero, hM0, hβM⟩ := exists_plane_cutoff
  have hFsm : ContDiff ℝ ∞ F := hF.contDiff
  set g : ℝ × ℝ → ℝ := fun p => (F p).2 with hgdef
  have hgsm : ContDiff ℝ ∞ g := contDiff_snd.comp hFsm
  have hgd : ∀ p, HasFDerivAt g (fderiv ℝ g p) p := fun p =>
    (hgsm.differentiable (by simp) p).hasFDerivAt
  set H : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ g) c with hH
  set A : ℝ × ℝ →L[ℝ] E := fderiv ℝ (fun p => (F p).1) c with hA
  -- the second derivative is bounded below
  obtain ⟨K, hK, hanti⟩ := (H : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →L[ℝ] ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hnd)
  have hlow : ∀ w : ℝ × ℝ, ‖w‖ ≤ K * ‖H w‖ := fun w => by
    have := hanti.le_mul_dist w 0
    simpa [dist_eq_norm] using this
  -- the Taylor model and its remainder
  set T : ℝ × ℝ → E × ℝ :=
    fun p => ((F c).1 + A (p - c), g c + H (p - c) (p - c) / 2) with hT
  set R : ℝ × ℝ → E × ℝ := fun p => T p - F p with hR
  have hsub : ContDiff ℝ ∞ fun p : ℝ × ℝ => p - c := contDiff_id.sub contDiff_const
  have hTsm : ContDiff ℝ ∞ T := (contDiff_const.add (A.contDiff.comp hsub)).prodMk
    (contDiff_const.add (((H.contDiff.comp hsub).clm_apply hsub).div_const 2))
  have hRsm : ContDiff ℝ ∞ R := hTsm.sub hFsm
  have hRd : ∀ p, HasFDerivAt R (fderiv ℝ R p) p := fun p =>
    (hRsm.differentiable (by simp) p).hasFDerivAt
  have hRc : R c = 0 := by
    simp only [hR, hT, sub_self, map_zero, add_zero, zero_div]
    exact sub_self _
  have hR2 : ∀ p, (R p).2 = g c + H (p - c) (p - c) / 2 - g p := fun p => rfl
  have hR2d : ∀ p, HasFDerivAt (fun p => (R p).2) (H (p - c) - fderiv ℝ g p) p := fun p =>
    (hasFDerivAt_quadratic_model c hgsm p).sub (hgd p)
  have hRd0 : fderiv ℝ R c = 0 := by
    have hA1 : HasFDerivAt (fun p : ℝ × ℝ => (F c).1 + A (p - c)) A c := by
      have hu : HasFDerivAt (fun p : ℝ × ℝ => p - c) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) c :=
        (hasFDerivAt_id c).sub_const c
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => A (p - c))
          (A.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) c := A.hasFDerivAt.comp c hu
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1.const_add _
    have hTd : HasFDerivAt T (A.prod (H (c - c))) c :=
      hA1.prodMk (hasFDerivAt_quadratic_model c hgsm c)
    have hFd : HasFDerivAt F (A.prod (fderiv ℝ g c)) c :=
      (((contDiff_fst.comp hFsm).differentiable (by simp) c).hasFDerivAt).prodMk (hgd c)
    have hRd' : HasFDerivAt R (A.prod (H (c - c)) - A.prod (fderiv ℝ g c)) c := hTd.sub hFd
    rw [hRd'.fderiv, sub_self, map_zero, hc, sub_self]
  -- the constants
  have hM1 : 0 < M + 1 := by linarith
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set ε : ℝ := min (min 1 (ε₀ / (M + 1))) (1 / (2 * K * (M + 1))) with hεdef
  have hεpos : 0 < ε := by
    have h1 : 0 < ε₀ / (M + 1) := div_pos hε₀ hM1
    have h2 : (0 : ℝ) < 1 / (2 * K * (M + 1)) := by positivity
    exact lt_min (lt_min one_pos h1) h2
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε * (M + 1) ≤ ε₀ := by
    have h1 : ε ≤ ε₀ / (M + 1) := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hM1] at h1
  have hε3 : K * (ε * (M + 1)) ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * K * (M + 1)) := min_le_right _ _
    have h2 : (0 : ℝ) < 2 * K * (M + 1) := by positivity
    rw [le_div_iff₀ h2] at h1
    linarith
  obtain ⟨δ₁, hδ₁, h1st⟩ := exists_forall_norm_fderiv_le hRsm hRc hRd0 hεpos
  obtain ⟨δ₂, hδ₂, h2nd⟩ := exists_forall_quadratic_model hgsm hc hεpos
  refine ⟨min (min δ₁ δ₂) (min ρP 1), by positivity, ‖H‖ + 2, by positivity,
    fun ρ hρ hρle => ?_⟩
  have hρ1 : ρ ≤ δ₁ := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ δ₂ := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ ρP := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ 1 := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the cutoff at the scale `ρ`
  set b : ℝ × ℝ → ℝ := fun p => β (ρ⁻¹ • (p - c)) with hb
  have hbsm : ContDiff ℝ ∞ b := hβsm.comp (hsub.const_smul ρ⁻¹)
  have hbd : ∀ p, HasFDerivAt b (fderiv ℝ b p) p := fun p =>
    (hbsm.differentiable (by simp) p).hasFDerivAt
  have hbM : ∀ p, ‖fderiv ℝ b p‖ ≤ M / ρ := norm_fderiv_comp_smul_sub_le hβsm hβM c hρ
  have hnormsc : ∀ p : ℝ × ℝ, ‖ρ⁻¹ • (p - c)‖ = ‖p - c‖ / ρ := fun p => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_eq_div]
  have hbone : ∀ p, ‖p - c‖ ≤ ρ / 2 → b p = 1 := fun p hp =>
    hβone _ (by rw [hnormsc, div_le_iff₀ hρ]; linarith)
  have hbzero : ∀ p, 3 * ρ / 4 ≤ ‖p - c‖ → b p = 0 := fun p hp =>
    hβzero _ (by rw [hnormsc, le_div_iff₀ hρ]; linarith)
  have hb1 : ∀ p, ‖b p‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hβ0 _)]
    exact hβ1 _
  -- the perturbation
  obtain ⟨P, hPsm, hPper, hPeq, hPzero⟩ := exists_periodization (c := c) (r := 3 * ρ / 4)
    (by linarith) (show ContDiff ℝ ∞ fun p => b p • R p from hbsm.smul hRsm) (fun q hq => by
      show b q • R q = 0
      rw [hbzero q hq, zero_smul])
  set F' : ℝ × ℝ → E × ℝ := fun p => F p + P p with hF'
  have hF'sm : ContDiff ℝ ∞ F' := hFsm.add hPsm
  have hball : ∀ p, ‖p - c‖ < ρ → F' p = F p + b p • R p := fun p hp => by
    have h1 : |p.1 - c.1| ≤ ‖p - c‖ := norm_fst_le (p - c)
    have h2 := Real.two_le_pi
    show F p + P p = F p + b p • R p
    rw [hPeq p (by linarith)]
  have hopen : IsOpen {q : ℝ × ℝ | ‖q - c‖ < ρ} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hballev : ∀ p, ‖p - c‖ < ρ → F' =ᶠ[𝓝 p] fun q => F q + b q • R q := fun p hp => by
    filter_upwards [hopen.mem_nhds hp] with q hq using hball q hq
  have hF'd : ∀ p, ‖p - c‖ < ρ → fderiv ℝ F' p =
      fderiv ℝ F p + (b p • fderiv ℝ R p + (fderiv ℝ b p).smulRight (R p)) := fun p hp => by
    rw [(hballev p hp).fderiv_eq]
    have h1 : HasFDerivAt F (fderiv ℝ F p) p := (hFsm.differentiable (by simp) p).hasFDerivAt
    exact (h1.add ((hbd p).smul (hRd p))).fderiv
  have hclose : ∀ p, ‖p - c‖ < ρ → ‖fderiv ℝ F' p - fderiv ℝ F p‖ ≤ ε₀ := fun p hp => by
    rw [hF'd p hp, add_sub_cancel_left]
    obtain ⟨e1, e2⟩ := h1st p (hp.le.trans hρ1)
    have t1 : ‖b p • fderiv ℝ R p‖ ≤ ε := by
      rw [norm_smul]
      calc ‖b p‖ * ‖fderiv ℝ R p‖ ≤ 1 * ε := mul_le_mul (hb1 p) e1 (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have t2 : ‖(fderiv ℝ b p).smulRight (R p)‖ ≤ M * ε := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ b p‖ * ‖R p‖ ≤ M / ρ * (ε * ρ) :=
            mul_le_mul (hbM p) (e2.trans (mul_le_mul_of_nonneg_left hp.le hεpos.le))
              (norm_nonneg _) (div_nonneg hM0 hρ.le)
        _ = M * ε := by
          field_simp
    calc ‖b p • fderiv ℝ R p + (fderiv ℝ b p).smulRight (R p)‖
        ≤ ‖b p • fderiv ℝ R p‖ + ‖(fderiv ℝ b p).smulRight (R p)‖ := norm_add_le _ _
      _ ≤ ε + M * ε := add_le_add t1 t2
      _ = ε * (M + 1) := by ring
      _ ≤ ε₀ := hε2
  have hout : ∀ p, (∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖) → F' p = F p := fun p h => by
    have := hPzero p fun k => by linarith [h k]
    simp only [hF', this, add_zero]
  have hF'per : ∀ p, F' (p + deck 1) = F' p := fun p => by
    simp only [hF', hF.apply_add_deck, hPper]
  have hF'conc : IsSlabMap F' S := hP ρ hρ hρ3 F' hF'sm hF'per hout hclose
  -- the height of the new concordance on the disc
  have hheight : ∀ p, ‖p - c‖ < ρ → (F' p).2 = g p + b p * (R p).2 := fun p hp => by
    rw [hball p hp]
    rfl
  have hformula : ∀ q, ‖q - c‖ < ρ → fderiv ℝ (fun p => (F' p).2) q =
      fderiv ℝ g q + (b q • (H (q - c) - fderiv ℝ g q) + (R q).2 • fderiv ℝ b q) := fun q hq => by
    have hev : (fun p => (F' p).2) =ᶠ[𝓝 q] fun p => g p + b p * (R p).2 := by
      filter_upwards [hopen.mem_nhds hq] with p hp using hheight p hp
    rw [hev.fderiv_eq]
    exact ((hgd q).add ((hbd q).mul (hR2d q))).fderiv
  -- a point of the disc at which the second derivative is small is the centre
  have hcentre : ∀ q, ‖H (q - c)‖ ≤ ε * (M + 1) * ‖q - c‖ → q = c := fun q hq => by
    have h1 := hlow (q - c)
    have h2 : ‖q - c‖ ≤ 1 / 2 * ‖q - c‖ := by
      calc ‖q - c‖ ≤ K * ‖H (q - c)‖ := h1
        _ ≤ K * (ε * (M + 1) * ‖q - c‖) := mul_le_mul_of_nonneg_left hq hK'.le
        _ = K * (ε * (M + 1)) * ‖q - c‖ := by ring
        _ ≤ 1 / 2 * ‖q - c‖ := mul_le_mul_of_nonneg_right hε3 (norm_nonneg _)
    have h3 : ‖q - c‖ ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  refine ⟨F', hF'conc, hout, fun w hw => ?_, fun p => ?_, fun p hp => ?_⟩
  · -- the normal form
    have hw' : ‖c + w - c‖ < ρ := by
      rw [add_sub_cancel_left]
      linarith
    rw [hball _ hw', hbone _ (by rw [add_sub_cancel_left]; exact hw), one_smul]
    show F (c + w) + (T (c + w) - F (c + w)) = _
    rw [add_sub_cancel]
    simp only [hT, add_sub_cancel_left]
    rfl
  · -- the critical points
    have hg' : IsAnnulusHeight fun p => (F' p).2 := hF'conc.isAnnulusHeight
    have hg : IsAnnulusHeight g := hF.isAnnulusHeight
    by_cases hcase : ∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖
    · have hev : (fun p => (F' p).2) =ᶠ[𝓝 p] g := by
        have hopen' : IsOpen {q : ℝ × ℝ | ‖q - p‖ < ρ / 4} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        have hmem : p ∈ {q : ℝ × ℝ | ‖q - p‖ < ρ / 4} := by
          show ‖p - p‖ < ρ / 4
          rw [sub_self, norm_zero]
          positivity
        filter_upwards [hopen'.mem_nhds hmem] with q hq
        have hq' : ‖q - p‖ < ρ / 4 := hq
        have hzero : P q = 0 := hPzero q fun k => by
          have h1 := hcase k
          have h2 := norm_sub_le (q - (c + deck k)) (q - p)
          rw [show q - (c + deck k) - (q - p) = p - (c + deck k) by abel] at h2
          linarith
        show (F q + P q).2 = g q
        rw [hzero, add_zero]
      rw [hev.fderiv_eq]
    · obtain ⟨k, hk'⟩ := not_forall.1 hcase
      have hk : ‖p - (c + deck k)‖ < ρ := not_le.1 hk'
      have hpq : p = (p - deck k) + deck k := by abel
      have hqc : ‖p - deck k - c‖ < ρ := by
        rw [show p - deck k - c = p - (c + deck k) by abel]
        exact hk
      rw [hpq, hg'.fderiv_add_deck, hg.fderiv_add_deck]
      obtain ⟨e3, e4⟩ := h2nd (p - deck k) (hqc.le.trans hρ2)
      rw [← hR2] at e4
      have hmain := hformula (p - deck k) hqc
      constructor
      · intro h0
        have hq : p - deck k = c := by
          apply hcentre
          -- the second derivative in terms of the error terms
          have e5 : H (p - deck k - c) =
              (1 - b (p - deck k)) • (H (p - deck k - c) - fderiv ℝ g (p - deck k)) -
                (R (p - deck k)).2 • fderiv ℝ b (p - deck k) := by
            rw [h0] at hmain
            refine ContinuousLinearMap.ext fun v => ?_
            have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) hmain
            simp only [zero_apply, add_apply, smul_apply, sub_apply,
              smul_eq_mul] at h5 ⊢
            linarith
          rw [e5]
          have t1 : ‖(1 - b (p - deck k)) • (H (p - deck k - c) - fderiv ℝ g (p - deck k))‖ ≤
              ε * ‖p - deck k - c‖ := by
            rw [norm_smul, norm_sub_rev (H (p - deck k - c))]
            have hb' : ‖1 - b (p - deck k)‖ ≤ 1 := by
              rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hβ1 (ρ⁻¹ • (p - deck k - c))])]
              linarith [hβ0 (ρ⁻¹ • (p - deck k - c))]
            calc ‖1 - b (p - deck k)‖ * ‖fderiv ℝ g (p - deck k) - H (p - deck k - c)‖
                ≤ 1 * (ε * ‖p - deck k - c‖) :=
                  mul_le_mul hb' e3 (norm_nonneg _) zero_le_one
              _ = ε * ‖p - deck k - c‖ := one_mul _
          have t2 : ‖(R (p - deck k)).2 • fderiv ℝ b (p - deck k)‖ ≤
              ε * M * ‖p - deck k - c‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            calc |(R (p - deck k)).2| * ‖fderiv ℝ b (p - deck k)‖
                ≤ ε * ‖p - deck k - c‖ ^ 2 * (M / ρ) :=
                  mul_le_mul e4 (hbM _) (norm_nonneg _) (by positivity)
              _ = ε * M * ‖p - deck k - c‖ * (‖p - deck k - c‖ / ρ) := by
                field_simp
              _ ≤ ε * M * ‖p - deck k - c‖ * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one hρ).2 hqc.le) (by positivity)
              _ = ε * M * ‖p - deck k - c‖ := mul_one _
          calc ‖(1 - b (p - deck k)) • (H (p - deck k - c) - fderiv ℝ g (p - deck k)) -
                (R (p - deck k)).2 • fderiv ℝ b (p - deck k)‖
              ≤ ε * ‖p - deck k - c‖ + ε * M * ‖p - deck k - c‖ :=
                (norm_sub_le _ _).trans (add_le_add t1 t2)
            _ = ε * (M + 1) * ‖p - deck k - c‖ := by ring
        rw [hq]
        exact hc
      · intro h0
        have hq : p - deck k = c := by
          apply hcentre
          rw [h0, zero_sub, norm_neg] at e3
          calc ‖H (p - deck k - c)‖ ≤ ε * ‖p - deck k - c‖ := e3
            _ ≤ ε * (M + 1) * ‖p - deck k - c‖ := by
              have : ε ≤ ε * (M + 1) := by nlinarith
              exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        rw [hq]
        have hcc : ‖c - c‖ < ρ := by
          rw [sub_self, norm_zero]
          exact hρ
        rw [hformula c hcc, hc, sub_self, map_zero, sub_zero, smul_zero, zero_add, zero_add,
          hRc]
        simp
  · -- the values on the disc
    obtain ⟨e3, e4⟩ := h2nd p (hp.le.trans hρ2)
    rw [← hR2] at e4
    have hbound : ∀ x ∈ Metric.closedBall c ‖p - c‖, ‖fderiv ℝ g x‖ ≤ (‖H‖ + 1) * ‖p - c‖ := by
      intro x hx
      have hx' : ‖x - c‖ ≤ ‖p - c‖ := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.1 hx
      obtain ⟨e5, -⟩ := h2nd x (hx'.trans (hp.le.trans hρ2))
      have e6 : ‖H (x - c)‖ ≤ ‖H‖ * ‖x - c‖ := H.le_opNorm _
      have e7 : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ g x - H (x - c)‖ + ‖H (x - c)‖ := by
        have := norm_add_le (fderiv ℝ g x - H (x - c)) (H (x - c))
        rwa [sub_add_cancel] at this
      have e8 : ε * ‖x - c‖ ≤ 1 * ‖x - c‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)
      have e9 : (‖H‖ + 1) * ‖x - c‖ ≤ (‖H‖ + 1) * ‖p - c‖ :=
        mul_le_mul_of_nonneg_left hx' (by positivity)
      linarith
    have h2 := (convex_closedBall c ‖p - c‖).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hgd x).differentiableAt) hbound
      (Metric.mem_closedBall_self (norm_nonneg _)) (show p ∈ Metric.closedBall c ‖p - c‖ by
        rw [Metric.mem_closedBall, dist_eq_norm])
    rw [Real.norm_eq_abs] at h2
    have h3 : |b p * (R p).2| ≤ ε * ‖p - c‖ ^ 2 := by
      rw [abs_mul]
      calc |b p| * |(R p).2| ≤ 1 * (ε * ‖p - c‖ ^ 2) :=
            mul_le_mul (hb1 p) e4 (abs_nonneg _) zero_le_one
        _ = ε * ‖p - c‖ ^ 2 := one_mul _
    have h4 : ‖p - c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp.le 2
    have h5 : (F' p).2 - (F c).2 = (g p - g c) + b p * (R p).2 := by
      rw [hheight p hp]
      ring
    rw [h5]
    calc |g p - g c + b p * (R p).2| ≤ |g p - g c| + |b p * (R p).2| := abs_add_le _ _
      _ ≤ (‖H‖ + 1) * ‖p - c‖ * ‖p - c‖ + ε * ‖p - c‖ ^ 2 := add_le_add h2 h3
      _ = (‖H‖ + 1 + ε) * ‖p - c‖ ^ 2 := by ring
      _ ≤ (‖H‖ + 2) * ρ ^ 2 := by
        have h6 : ‖H‖ + 1 + ε ≤ ‖H‖ + 2 := by linarith
        exact mul_le_mul h6 h4 (by positivity) (by positivity)

/-- **Normal form of a slab map at a nondegenerate critical point.**  Let `c` be a nondegenerate
critical point of the height of a slab map `F` whose critical value is an inner point of the set
of heights `S`.  For every small `ρ` there is a slab map for the same set of heights which
agrees with `F` outside the discs of radius `ρ` about the deck translates of `c`, is the Taylor
model (affine in the space coordinate, quadratic in the height) on the disc of radius `ρ / 2`
about `c`, has the same critical points, and whose height stays within a multiple of `ρ ^ 2` of
the critical value on the disc of radius `ρ`. -/
theorem IsSlabMap.exists_normalForm {S : Set ℝ} (hF : IsSlabMap F S) {c : ℝ × ℝ}
    (hc : fderiv ℝ (fun p => (F p).2) c = 0)
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) c))
    (hcS : S ∈ 𝓝 (F c).2) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ F' : ℝ × ℝ → E × ℝ, IsSlabMap F' S ∧
      (∀ p, (∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖) → F' p = F p) ∧
      (∀ w : ℝ × ℝ, ‖w‖ ≤ ρ / 2 → F' (c + w) = ((F c).1 + fderiv ℝ (fun p => (F p).1) c w,
        (F c).2 + fderiv ℝ (fderiv ℝ fun p => (F p).2) c w w / 2)) ∧
      (∀ p, fderiv ℝ (fun p => (F' p).2) p = 0 ↔ fderiv ℝ (fun p => (F p).2) p = 0) ∧
      ∀ p, ‖p - c‖ < ρ → |(F' p).2 - (F c).2| ≤ C * ρ ^ 2 :=
  hF.exists_normalForm_of_close hc hnd
    (hF.exists_forall_isSlabMap_of_close (hF.isAnnulusHeight.snd_mem_Ioo_of_fderiv_eq_zero hc).1
      (hF.isAnnulusHeight.snd_mem_Ioo_of_fderiv_eq_zero hc).2 hcS)

end Knot
