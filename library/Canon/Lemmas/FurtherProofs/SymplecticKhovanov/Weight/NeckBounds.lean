/-
Bounds for solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DerivComparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckSolution
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PathAction

/-!
# Bounds on long necks

A solution on a neck lies in a bounded part of the manifold, as long as its pole is not near.  So
one constant bounds the Hamiltonian, its vector field and the structures along all such solutions.

## Main results

* `SymplecticKhovanov.exists_neck_constant`: the constant of a bounded part.
* `SymplecticKhovanov.IsNeckSolution.exists_bounds`: **the bounds along a neck**.
* `SeidelSmith.IsTermSolution.integral_rectDeriv_le`: the energy of the first segment.
* `SeidelSmith.IsTermSolution.integral_mul_le`: the mean of the Hamiltonian over it.
-/

open Set Filter Function HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {V : Set X} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {H : X → ℝ}
  {Y : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {F : ℝ → X → X} {χ : ℝ → ℝ}
  {c c₁ m κ₀ σ R S T T₁ : ℝ} {p : ℝ × ℝ} {v : ℝ × ℝ → X}

/-- **The constants of a bounded part** of a submanifold and of a Hamiltonian. -/
theorem exists_neck_constant [FiniteDimensional ℂ W] (he : IsKahlerEmbedding (d := d) e)
    (hV : IsExactSubset (d := d) e V)
    (hVf : GLUB.IsFlattened (d := d) V) (hVc : IsClosed V)
    (hH : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ H)
    (hYH : ∀ p (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) p),
      symplecticForm (derivAt e p (Y p)) (derivAt e p a) = derivAt H p a)
    (hχ : ContDiff ℝ ∞ χ) (c R : ℝ) :
    ∃ c₁ > 0, c ≤ c₁ ∧ (∃ k, IsSquarePrimitive k (e '' (V ∩ e ⁻¹' closedBall 0 R)) c₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |deriv χ t| ≤ c₁) ∧
      ∀ x, ‖e x‖ ≤ R → |H x| ≤ c₁ ∧ ‖derivAt e x (Y x)‖ ≤ c₁ := by
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have hpr : ProperSpace W := FiniteDimensional.proper ℂ W
  have hC : IsCompact (e ⁻¹' closedBall 0 R) :=
    Topology.IsClosedEmbedding.isCompact_preimage ⟨he.1.isEmbedding, he.2.1⟩
      (isCompact_closedBall _ _)
  obtain ⟨k, hk, hkV⟩ := hV
  obtain ⟨k', C₁, hC₁, -, hk'⟩ := exists_isSquarePrimitive he hVf hk hkV
    (hC.inter_left hVc) inter_subset_left
  obtain ⟨C₂, hC₂⟩ := hC.exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hχ.continuous_deriv (by simp)).continuousOn
  obtain ⟨C₄, hC₄, hHe⟩ := exists_norm_derivAt_le isOpen_univ hH.contMDiffOn
    he.1.contMDiff.contMDiffOn (fun x _ => he.1.isImmersion.injective_mfderiv (by simp) x) hC
    (subset_univ _)
  have h2 := abs_nonneg C₂
  have h3 := abs_nonneg C₃
  have h0 := le_max_right c 1
  refine ⟨max c 1 + C₁ + |C₂| + |C₃| + C₄, by positivity, by linarith [le_max_left c 1],
    ⟨k', fun a ha b hb => (hk' a ha b hb).trans ?_⟩,
    fun t ht => (hC₃ t ht).trans (by linarith [le_abs_self C₃]), fun x hx => ⟨?_, ?_⟩⟩
  · gcongr
    linarith
  · exact (hC₂ x (mem_closedBall_zero_iff.2 hx)).trans (by linarith [le_abs_self C₂])
  · let y : Fin d → ℂ := Y x
    have h5 : derivAt e x (Complex.I • y) = Complex.I • derivAt e x (Y x) := he.2.2 x y
    have h4 : ‖symplecticForm (derivAt e x (Y x)) (Complex.I • derivAt e x (Y x))‖ ≤
        C₄ * ‖Complex.I • derivAt e x (Y x)‖ := by
      rw [← h5]
      exact (congrArg norm (hYH x (Complex.I • y))).trans_le
        (hHe x (mem_closedBall_zero_iff.2 hx) (Complex.I • y))
    have h6 : symplecticForm (derivAt e x (Y x)) (Complex.I • derivAt e x (Y x)) =
        ‖derivAt e x (Y x)‖ ^ 2 := by
      rw [symplecticForm, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [h6, norm_smul, Complex.norm_I, one_mul, Real.norm_of_nonneg (by positivity),
      sq] at h4
    rcases (norm_nonneg (derivAt e x (Y x))).eq_or_lt with h7 | h7
    · rw [← h7]
      positivity
    · linarith [le_of_mul_le_mul_right h4 h7]

/-- Bounds for the structures of a neck hold for larger constants, too. -/
theorem norm_le_and_norm_sq_le {a b : W} (h1 : ‖b‖ ≤ c * ‖a‖)
    (h2 : ‖a‖ ^ 2 ≤ c * symplecticForm a b) (hc : c ≤ c₁) :
    ‖b‖ ≤ c₁ * ‖a‖ ∧ ‖a‖ ^ 2 ≤ c₁ * symplecticForm a b := by
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg a)), ?_⟩
  rcases le_or_gt c 0 with h3 | h3
  · have h4 : ‖a‖ = 0 := by
      rcases h3.eq_or_lt with rfl | h3
      · simpa using h2
      · have := (norm_nonneg b).trans h1
        nlinarith [norm_nonneg a]
    rw [norm_eq_zero.1 h4]
    simp [symplecticForm]
  · refine h2.trans (mul_le_mul_of_nonneg_right hc ?_)
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h2) h3

/-- **The bounds along a neck**, up to a time at which the pole is not near. -/
theorem IsNeckSolution.exists_bounds (hv : IsNeckSolution V K e Y F χ c σ R S T p v) (hσ : 0 < σ)
    (hT : T₁ ≤ T) (hp : ∀ z ∈ timeRect 0 T₁, 1 ≤ dist z p) (hc : c ≤ c₁)
    (hχ : ∀ t ∈ Icc (0 : ℝ) 1, |deriv χ t| ≤ c₁)
    (hH : ∀ x, ‖e x‖ ≤ R → |H x| ≤ c₁ ∧ ‖derivAt e x (Y x)‖ ≤ c₁) :
    ∃ (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
      (κ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)), IsTermSolution V V J Y κ U v ∧ timeRect 0 T₁ ⊆ U ∧
        (∀ z ∈ timeRect 0 T₁, v z ∈ e ⁻¹' closedBall 0 R) ∧
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 T₁, |H (v z)| ≤ c₁ ∧ |deriv χ z.1| ≤ c₁ ∧
          ‖derivAt e (v z) (Y (v z))‖ ≤ c₁ ∧
          |fderiv ℝ κ z (1, 0)| ≤ c₁ * σ ∧ |fderiv ℝ κ z (0, 1)| ≤ c₁ * σ ∧
          ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) (v z),
            ‖derivAt e (v z) (J z (v z) a)‖ ≤ c₁ * ‖derivAt e (v z) a‖ ∧ ‖derivAt e (v z) a‖ ^ 2 ≤
              c₁ * symplecticForm (derivAt e (v z) a) (derivAt e (v z) (J z (v z) a))) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici S, κ z = σ * χ z.1 := by
  obtain ⟨J, κ, U, h1, h2, h3, h4⟩ := hv.exists_isTermSolution
  have hsub : timeRect 0 T₁ ⊆ timeRect 0 T := prod_mono_right (Icc_subset_Icc_right hT)
  have hne : ∀ z ∈ timeRect 0 T₁, z ≠ p := by
    rintro z hz rfl
    have := hp z hz
    rw [dist_self] at this
    linarith
  have hball : ∀ z ∈ timeRect 0 T₁, ‖e (v z)‖ ≤ R := fun z hz => by
    have := hv.norm_le z (hsub hz)
    rwa [min_eq_left (hp z hz), one_mul] at this
  refine ⟨J, κ, U, h1, fun z hz => h2 ⟨hsub hz, hne z hz⟩, fun z hz =>
    mem_closedBall_zero_iff.2 (hball z hz), fun z hz => ?_, h3⟩
  have hz' : z ∈ timeRect 0 T₁ := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  obtain ⟨h5, h6, h7⟩ := h4 z ⟨hz.1, Icc_subset_Icc_right hT hz.2⟩ (hne z hz')
  have h8 := mul_le_mul_of_nonneg_right hc hσ.le
  exact ⟨(hH _ (hball z hz')).1, hχ _ hz'.1, (hH _ (hball z hz')).2, h5.trans h8, h6.trans h8,
    fun a => norm_le_and_norm_sq_le (h7 a).1 (h7 a).2 hc⟩

section Segment

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

variable {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {κ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hv : IsTermSolution V V J Y κ U v)
  (hU : ∀ t ∈ Icc (0 : ℝ) 1, (t, 0) ∈ U)
include hv hU

/-- **The energy of the first segment**, in terms of the derivative within the strip. -/
theorem _root_.SeidelSmith.IsTermSolution.integral_rectDeriv_le
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hT : 0 < T)
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (fun z => e (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0)‖ ^ 2 ≤ κ₀) :
    ∫ s in (0 : ℝ)..1, ‖rectDeriv (e ∘ v) 0 T (1, 0) (s, 0)‖ ^ 2 ≤ κ₀ := by
  have h1 : ∀ t ∈ uIoc (0 : ℝ) 1, ‖‖rectDeriv (e ∘ v) 0 T (1, 0) (t, 0)‖ ^ 2‖ ≤ κ₀ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := Ioc_subset_Icc_self ht
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
      (hv.contMDiffOn (t, 0) ⟨hU t ht', ht', mem_univ _⟩).mono_of_mem_nhdsWithin
        (inter_comm _ _ ▸ inter_mem_nhdsWithin _ (hv.isOpen.mem_nhds (hU t ht')))
    have h3 : DifferentiableWithinAt ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
      (contMDiffWithinAt_iff_contDiffWithinAt.1
        ((he _).comp_contMDiffWithinAt (t, 0) h2)).differentiableWithinAt (by simp)
    have h4 : UniqueDiffWithinAt ℝ (timeRect 0 T) (t, 0) :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hT)) _ ⟨ht', le_rfl, hT.le⟩
    have h5 : timeRect 0 T ⊆ Icc (0 : ℝ) 1 ×ˢ univ := prod_mono_right (subset_univ _)
    rw [rectDeriv, fderivWithin_subset h5 h4 h3, Real.norm_of_nonneg (by positivity)]
    exact h t ht'
  simpa using (le_abs_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const h1)

/-- **The mean of the Hamiltonian** over the first segment is at most its maximum. -/
theorem _root_.SeidelSmith.IsTermSolution.integral_mul_le (hH : Continuous H) (hχ : ContDiff ℝ ∞ χ)
    (hχ' : MonotoneOn χ (Icc 0 1)) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, H (v (t, 0)) ≤ m) :
    ∫ s in (0 : ℝ)..1, deriv χ s * H (v (s, 0)) ≤ m := by
  have hd : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hc : ContinuousOn (fun s : ℝ => v (s, 0)) (Icc 0 1) :=
    hv.contMDiffOn.continuousOn.comp (by fun_prop) fun t ht => ⟨hU t ht, ht, mem_univ _⟩
  have h1 : ∫ s in (0 : ℝ)..1, deriv χ s * m = m := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hχ.differentiable (by simp)) x) (hd.intervalIntegrable _ _), hχ0, hχ1]
    simp
  refine le_of_le_of_eq (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((hd.continuousOn.mul (hH.comp_continuousOn hc)).intervalIntegrable_of_Icc zero_le_one)
    ((hd.mul continuous_const).intervalIntegrable _ _) fun t ht => ?_) h1
  have h2 : 0 ≤ deriv χ t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hχ'.derivWithin_nonneg
  exact mul_le_mul_of_nonneg_left (h t (Ioo_subset_Icc_self ht)) h2

end Segment

end SymplecticKhovanov
