/-
The difference of two singular connections along thin meridians of a link.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.Divergence
import Canon.Lemmas.InstantonFloer.HopfModel.Irreducible
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Coordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Arc

/-!
# Thin meridians

An orbifold metric with cone angle `π` along a link makes the meridians of radius `r` as short as
`√r`.  So two connections in the configuration space of a singular model differ little along them.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_mul_gram_le`: the growth of the metric.
* `FurtherProofs.InstantonKnot.exists_mul_norm_le`: the growth of a defining function.
* `FurtherProofs.InstantonKnot.exists_norm_alongCurve_meridian_le`: the difference.
-/

open scoped ContDiff Manifold Quaternion Real Topology
open Metric Set SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ B : Form} {G : Gram}

/-- **The growth of an orbifold metric** near the link. -/
theorem exists_norm_mul_gram_le (hG : IsOrbifoldMetric Γ G) : ∃ ζ, IsDefiningFunction Γ ζ ∧
    ∃ C, ∀ x, ‖x‖ = 1 → ζ x ≠ 0 → ∀ a, ‖ζ x‖ * G x a a ≤ C := by
  obtain ⟨ζ, hζ, -, Q, hQ, hQr, hQG, -⟩ := hG
  obtain ⟨R, hR⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn (f := fun x =>
    (√‖ζ x‖, fun a => frameDeriv a ζ x)) ((hζ.1.continuousOn le_rfl).norm.sqrt.prodMk
      (continuousOn_pi.2 fun a => continuousOn_frameDeriv hζ.1 a))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (ℍ[ℝ] × ℂ) × (ℍ[ℝ] × ℂ))
    (max 1 R)).exists_bound_of_continuousOn hQ.continuous.continuousOn
  refine ⟨ζ, hζ, C, fun x hx hx0 a => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = ζ x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hwn : ‖w‖ = √‖ζ x‖ := by rw [← hw, norm_pow, Real.sqrt_sq (norm_nonneg w)]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hw.symm)
  have h1 : G x a a = Q ((x, w), (x * imUnit a, frameDeriv a ζ x / (2 * w))) := by
    simpa [Pi.single_apply] using hQG x w hx hw hw0 (Pi.single a 1)
  have h2 := norm_prod_le_iff.1 (hR x (mem_sphere_zero_iff_norm.2 hx))
  have h3 := (norm_le_pi_norm _ a).trans h2.2
  have h4 : ‖w‖ ≤ R := by
    rw [hwn]
    exact (le_abs_self _).trans h2.1
  rw [← hw, norm_pow, h1, ← hQr]
  refine (le_abs_self _).trans (hC _ (mem_closedBall_zero_iff.2 ?_))
  have h5 : ‖w‖ * (‖frameDeriv a ζ x‖ / (2 * ‖w‖)) ≤ R := by
    have h6 : ‖w‖ * (‖frameDeriv a ζ x‖ / (2 * ‖w‖)) = ‖frameDeriv a ζ x‖ / 2 := by
      have := norm_ne_zero_iff.2 hw0
      field_simp
    exact h6.trans_le ((half_le_self (norm_nonneg _)).trans h3)
  simp only [norm_prod_le_iff, Prod.smul_mk, norm_smul, norm_norm, norm_mul, norm_imUnit, norm_div,
    hx, mul_one, Complex.norm_two]
  exact ⟨⟨le_max_left _ _, h4.trans (le_max_right _ _)⟩, h4.trans (le_max_right _ _),
    h5.trans (le_max_right _ _)⟩

/-- The parametrisation of a tube as a map to the unit quaternions. -/
private theorem contDiff_tube (N : Knot.Tube Γ.link) (i : Fin n) :
    ContDiff ℝ ∞ fun p => toQuaternion (N i p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contDiff_toQuaternion.comp
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (N.contMDiff_self i)))

private theorem norm_tube (N : Knot.Tube Γ.link) (i : Fin n) (p : ℝ × ℂ) :
    ‖toQuaternion (N i p)‖ = 1 := by
  simp [norm_toQuaternion]

/-- **The growth of a defining function** in a tube round the link. -/
theorem exists_mul_norm_le {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ) (N : Knot.Tube Γ.link)
    (i : Fin n) : ∃ c > 0, ∀ θ ∈ Icc (-π) π, ∀ w : ℂ, ‖w‖ ≤ 1 →
      c * ‖w‖ ≤ ‖ζ (toQuaternion (N i (θ, w)))‖ := by
  set φ : ℝ × ℂ → ℂ := fun p => ζ (toQuaternion (N i p)) with hφdef
  have hφ : ContDiff ℝ ∞ φ := by
    have h := hζ.1.comp_contDiff (contDiff_tube N i) fun p => by simp [norm_tube]
    rwa [show (fun x => ζ (‖x‖⁻¹ • x)) ∘ (fun p => toQuaternion (N i p)) = φ from
      funext fun p => by simp [φ, norm_tube]] at h
  have h0 (θ : ℝ) : φ (θ, 0) = 0 := (hζ.2.1 _ (norm_tube N i _)).2 ⟨i, θ, by rw [N.core]⟩
  have hne (p : ℝ × ℂ) (hp : φ p = 0) : p.2 = 0 := by
    obtain ⟨j, t, h⟩ := (hζ.2.1 _ (norm_tube N i p)).1 hp
    rw [toQuaternion_eq_symm, toQuaternion_eq_symm, EmbeddingLike.apply_eq_iff_eq, Subtype.coe_inj,
      ← N.core] at h
    exact (N.injective h).2.1
  -- the derivative in the direction of the disc
  have hd (θ : ℝ) (e : ℂ) (he : fderiv ℝ φ (θ, 0) (0, e) = 0) : e = 0 := by
    by_contra he0
    have hN {c : ℝ → ℝ × ℂ} {c' p : ℝ × ℂ} {s : ℝ} (hc : HasDerivAt c c' s) (hp : c s = p) :
        HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun s => N i (c s)) s
          ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (N i) p).comp
            (ContinuousLinearMap.toSpanSingleton ℝ c')) := by
      subst hp
      exact ((N.contMDiff_self i).mdifferentiable (by simp) (c s)).hasMFDerivAt.comp s
        hc.hasFDerivAt.hasMFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => ((θ, (s : ℂ) * e) : ℝ × ℂ)) (0, e) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) θ).prodMk
        ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const e)
    have h2 : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (1, 0) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ 0)
    have h3 := hN h1 (p := (θ, 0)) (by simp)
    have h4 := (hN h2 rfl).congr_of_eventuallyEq (f₁ := Γ.link i) (.of_forall fun t =>
      (N.core i t).symm)
    refine deriv_definingFunction_ne_zero hζ h3.mdifferentiableAt (i := i) (t := θ)
      (by simp [N.core]) (fun r hr => he0 ?_) ?_
    · rw [h3.mfderiv, h4.mfderiv] at hr
      have h5 (v : ℝ × ℂ) := congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (N i) (θ, 0)) (one_smul ℝ v)
      have h6 := N.mfderiv_self_injective i (θ, 0) ((h5 (0, e)).symm.trans (hr.trans
        ((congrArg (r • ·) (h5 (1, 0))).trans (map_smul _ r _).symm)))
      exact (congrArg Prod.snd h6).trans (smul_zero r)
    · have h5 := (hφ.differentiable (by simp) (θ, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
        (by simp)
      exact h5.deriv.trans he
  have key (p : ℝ × ℂ) : (fun q : ℝ × ℂ => q.2) =O[𝓝 p] φ := by
    obtain ⟨θ, w⟩ := p
    rcases eq_or_ne w 0 with rfl | hw
    · let L := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (fderiv ℝ φ (θ, 0))
      have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ h => by
        obtain ⟨rfl, h1⟩ := Prod.ext_iff.1 h
        exact Prod.ext rfl (hd θ b h1)
      have h1 : HasStrictFDerivAt (fun p : ℝ × ℂ => (p.1, φ p)) L (θ, 0) :=
        hasStrictFDerivAt_fst.prodMk (hφ.contDiffAt.hasStrictFDerivAt (by simp))
      have h2 := (h1.isTheta_sub (LinearMap.isClosedEmbedding_of_injective (f := L.toLinearMap)
        (LinearMap.ker_eq_bot.2 hL)).isInducing).isBigO_symm
      have h3 : Filter.Tendsto (fun p : ℝ × ℂ => (p, ((p.1, 0) : ℝ × ℂ))) (𝓝 (θ, 0))
          (𝓝 ((θ, 0), (θ, 0))) := Continuous.tendsto' (by fun_prop) _ _ rfl
      exact ((h2.comp_tendsto h3).norm_norm.congr (fun p => by simp [Prod.norm_def])
        fun p => by simp [Prod.norm_def, h0]).of_norm_norm
    · refine Asymptotics.isBigO_of_div_tendsto_nhds (.of_forall hne) _
        (continuous_snd.continuousAt.div hφ.continuous.continuousAt fun h => hw (hne _ h))
  obtain ⟨C, hC, h⟩ : ∃ C > 0, ∀ p ∈ Icc (-π) π ×ˢ closedBall (0 : ℂ) 1, ‖p.2‖ ≤ C * ‖φ p‖ := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).induction_on
      (p := fun s => ∃ C > 0, ∀ p ∈ s, ‖p.2‖ ≤ C * ‖φ p‖) ⟨1, one_pos, by simp⟩
      (fun s t hst ⟨C, hC, h⟩ => ⟨C, hC, fun p hp => h p (hst hp)⟩)
      (fun s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨C + C', by positivity, fun p hp => ?_⟩) fun p hp => ?_
    · rw [add_mul]
      have := norm_nonneg (φ p)
      rcases hp with hp | hp
      · exact (h p hp).trans (le_add_of_nonneg_right (by positivity))
      · exact (h' p hp).trans (le_add_of_nonneg_left (by positivity))
    · obtain ⟨C, hC, h⟩ := (key p).exists_pos
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h.bound, C, hC, fun q hq => hq⟩
  refine ⟨C⁻¹, inv_pos.2 hC, fun θ hθ w hw => (inv_mul_le_iff₀ hC).2 (h (θ, w) ⟨hθ, ?_⟩)⟩
  exact mem_closedBall_zero_iff.2 hw

/-- **The difference of two connections** along thin meridians. -/
theorem exists_norm_alongCurve_meridian_le (hG : IsOrbifoldMetric Γ G)
    (hB : B ∈ configurationSpace Γ.complement G A₀) (N : Knot.Tube Γ.link) (i : Fin n) :
    ∃ K, ∀ θ w, w ≠ 0 → ‖w‖ ≤ 1 → toQuaternion (N i (θ, w)) ∈ Γ.complement →
      ‖alongCurve (B - A₀) (fun s : ℝ => toQuaternion
        (N i (θ, w * Complex.exp ((2 * π * s : ℝ) * Complex.I)))) 0‖ ≤ K * √‖w‖ := by
  obtain ⟨ζ, hζ, C, hC⟩ := exists_norm_mul_gram_le hG
  obtain ⟨c, hc, hcζ⟩ := exists_mul_norm_le hζ N i
  obtain ⟨D, hD⟩ := hB.2.2.2 0
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (s := Icc (-π) π ×ˢ closedBall (0 : ℂ) 1)
    ((contDiff_tube N i).continuous_fderiv (by simp)).continuousOn
  refine ⟨3 * (√(C / c) * |D| * (|M| * (2 * π))), fun θ w hw hw1 hx => ?_⟩
  obtain ⟨θ', hθ', h⟩ : ∃ θ' ∈ Icc (-π) π, ∀ w, N i (θ, w) = N i (θ', w) :=
    ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, fun w => (N.apply_arg_exp i θ w).symm⟩
  simp only [h] at hx ⊢
  have hw0 := norm_pos_iff.2 hw
  have h1 := hcζ θ' hθ' w hw1
  have h2 := GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx
  have h3 (a : Fin 3) : ‖(B - A₀) a (toQuaternion (N i (θ', w)))‖ ≤ √(C / c / ‖w‖) * |D| := by
    refine (norm_snd_le_pairNorm h2 (0, B - A₀) a).trans (mul_le_mul (Real.sqrt_le_sqrt ?_)
      ((hD _ hx).trans (le_abs_self D)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [div_div, le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right h1 h2.diag_pos.le).trans (hC _ hx.1
      (norm_pos_iff.1 ((by positivity : 0 < c * ‖w‖).trans_le h1)) a)
  have h4 : ‖deriv (fun s : ℝ => toQuaternion
      (N i (θ', w * Complex.exp ((2 * π * s : ℝ) * Complex.I)))) 0‖ ≤ |M| * (2 * π * ‖w‖) := by
    have h5 : HasDerivAt
        (fun s : ℝ => ((θ', w * Complex.exp ((2 * π * s : ℝ) * Complex.I)) : ℝ × ℂ))
        (0, w * (2 * π * Complex.I)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) θ').prodMk ((((hasDerivAt_id
        (0 : ℝ)).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp.const_mul w)
    have h6 := ((contDiff_tube N i).differentiable (by simp)
      (θ', w)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h5 (by simp)
    refine (congrArg norm h6.deriv).trans_le ((ContinuousLinearMap.le_of_opNorm_le _
      ((hM (θ', w) ⟨hθ', mem_closedBall_zero_iff.2 hw1⟩).trans (le_abs_self M)) _).trans_eq ?_)
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    simp [abs_of_pos Real.pi_pos, mul_comm]
  refine (norm_alongCurve_le (by simp [norm_tube]) (C := √(C / c / ‖w‖) * |D|)
    fun a => by simpa using h3 a).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4
      (by positivity)) zero_le_three).trans_eq ?_)
  have h5 : √(C / c / ‖w‖) * ‖w‖ = √(C / c) * √‖w‖ := by
    rw [Real.sqrt_div' _ hw0.le, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 hw0).ne',
      mul_assoc, Real.mul_self_sqrt hw0.le]
  linear_combination 3 * |D| * |M| * (2 * π) * h5

end FurtherProofs.InstantonKnot
