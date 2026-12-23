/-
The Sobolev inequality on Euclidean four-space and on its balls.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Embedding
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Cutoff

/-!
# The Sobolev inequality in dimension four

## Main results

* `FurtherProofs.PropertyP.Local.exists_integral_pow_four_le`: the fourth powers of a function
  with compact support are bounded by its energy.
* `FurtherProofs.PropertyP.Local.exists_integral_pow_four_ball_le`: on a smaller ball the fourth
  powers of a function are bounded by its derivatives and its values.
-/

open MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Local

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The Sobolev inequality** for functions with compact support. -/
theorem exists_integral_pow_four_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ a : EuclideanSpace ℝ (Fin 4) → F,
    ContDiff ℝ 1 a → HasCompactSupport a → ∫ x, ‖a x‖ ^ 4 ≤ (S * ∫ x, gradSq a x) ^ 2 := by
  obtain ⟨S, hS, hSle⟩ := DiracSystem.exists_integral_pow_four_le (F := F)
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (by simp)
  refine ⟨√S, Real.sqrt_nonneg _, fun a ha hs => (hSle a ha hs).trans_eq ?_⟩
  rw [mul_pow, Real.sq_sqrt hS]
  simp only [gradSq, pd, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [integral_finsetSum]
  exact fun i _ => ((continuous_pd ha i).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hs fun x hx => by simp [pd_eq_zero_of_notMem hx])

/-- **The Sobolev inequality on balls**, with loss of domain. -/
theorem exists_integral_pow_four_ball_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ (a : EuclideanSpace ℝ (Fin 4) → F) (c : EuclideanSpace ℝ (Fin 4)) (ρ : ℝ), 0 < ρ →
      ContDiffOn ℝ ∞ a (ball c ρ) → IntegrableOn (fun x => ‖a x‖ ^ 2) (ball c ρ) →
      IntegrableOn (gradSq a) (ball c ρ) →
      ∫ x in ball c (θ * ρ), ‖a x‖ ^ 4 ≤
        (S * ∫ x in ball c ρ, ((ρ ^ 2)⁻¹ * ‖a x‖ ^ 2 + gradSq a x)) ^ 2 := by
  obtain ⟨M, hM, hcut⟩ := exists_cutoff hθ hθ'
  obtain ⟨S, hS, hSle⟩ := exists_integral_pow_four_le F
  refine ⟨S * (2 * (M + 1)), by positivity, fun a c ρ hρ ha hi hg => ?_⟩
  obtain ⟨χ, hχ, hχs, hχ01, hχ1, hχB, hχM⟩ := hcut c ρ hρ
  have hb : ContDiff ℝ ∞ fun x => χ x • a x :=
    contDiff_smul_of_tsupport_subset isOpen_ball hχ hχB ha
  set b : EuclideanSpace ℝ (Fin 4) → F := fun x => χ x • a x with hbdef
  have hb0 : ∀ x ∉ tsupport χ, b x = 0 := fun x hx => by
    simp [hbdef, image_eq_zero_of_notMem_tsupport hx]
  have hbs : HasCompactSupport b := HasCompactSupport.intro hχs hb0
  have hbB : ∀ x ∉ ball c ρ, gradSq b x = 0 := fun x hx =>
    gradSq_eq_zero_of_notMem fun h => hx (hχB (closure_minimal (fun y hy => by
      by_contra h'
      exact hy (hb0 y h')) (isClosed_tsupport χ) h))
  have hgb : ∫ x, gradSq b x ≤
      2 * (M + 1) * ∫ x in ball c ρ, ((ρ ^ 2)⁻¹ * ‖a x‖ ^ 2 + gradSq a x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hbB, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_ball (continuous_gradSq (hb.of_le (by simp))) c ρ)
      (((hi.const_mul _).add hg).const_mul _) measurableSet_ball fun x hx => ?_
    have h1 : ∀ i, ‖pd i b x‖ ^ 2 ≤ 2 * (‖pd i χ x‖ ^ 2 * ‖a x‖ ^ 2) + 2 * ‖pd i a x‖ ^ 2 :=
      fun i => by
        have h2 : pd i b x = pd i χ x • a x + χ x • pd i a x :=
          pd_smul (hχ.differentiable (by simp) x)
            ((ha.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)) i
        have h3 : ‖pd i b x‖ ≤ ‖pd i χ x‖ * ‖a x‖ + ‖pd i a x‖ := by
          rw [h2]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχ01 x).1]
          gcongr
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2,
          sq_nonneg (‖pd i χ x‖ * ‖a x‖ - ‖pd i a x‖)]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at h2
    have h3 : gradSq χ x * ‖a x‖ ^ 2 ≤ M * ((ρ ^ 2)⁻¹ * ‖a x‖ ^ 2) := by
      rw [← mul_assoc, ← div_eq_mul_inv]
      gcongr
      exact hχM x
    have h4 : 0 ≤ (ρ ^ 2)⁻¹ * ‖a x‖ ^ 2 := by positivity
    have h5 := mul_nonneg hM (gradSq_nonneg a x)
    simp only [gradSq] at h2 h3 h5 ⊢
    linarith
  calc ∫ x in ball c (θ * ρ), ‖a x‖ ^ 4 = ∫ x in ball c (θ * ρ), ‖b x‖ ^ 4 :=
        setIntegral_congr_fun measurableSet_ball fun x hx => by
          simp only [hbdef, hχ1 x hx, one_smul]
    _ ≤ ∫ x, ‖b x‖ ^ 4 := setIntegral_le_integral ((hb.continuous.norm.pow
        4).integrable_of_hasCompactSupport (HasCompactSupport.intro hχs fun x hx => by
          simp [hb0 x hx])) (ae_of_all _ fun x => by positivity)
    _ ≤ (S * ∫ x, gradSq b x) ^ 2 := hSle b (hb.of_le (by simp)) hbs
    _ ≤ _ := by
        have h0 : 0 ≤ ∫ x, gradSq b x := integral_nonneg fun x => gradSq_nonneg b x
        rw [mul_assoc]
        gcongr

end FurtherProofs.PropertyP.Local
