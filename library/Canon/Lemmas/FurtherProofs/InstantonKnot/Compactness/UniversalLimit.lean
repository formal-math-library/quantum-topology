/-
Solutions of problems with variable perturbations for parameters which converge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.FamilyLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Universal

/-!
# Solutions with variable perturbations for parameters which converge

The solutions of a family of equations with variable perturbations, for parameters and perturbations
which converge, are approximate solutions for the limit.

## Main results

* `FurtherProofs.InstantonKnot.PerturbationSpace.eventually_norm_toFun_sub_le`: perturbations which
  converge.
* `FurtherProofs.InstantonKnot.Family.isApproximateSolution_universal`: **approximate solutions**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- Perturbations which converge, at any connections. -/
theorem PerturbationSpace.eventually_norm_toFun_sub_le (D : PerturbationSpace F X) (w₀ : X) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ w in 𝓝 w₀, ∀ A : M → FormSpace, F.IsConnection A → ∀ x,
      ‖(D.perturbation w).toFun A x - (D.perturbation w₀).toFun A x‖ ≤ δ := by
  obtain ⟨η, hη, h⟩ := D.exists_small (ε := δ.toNNReal) (by simpa using hδ)
  filter_upwards [Metric.closedBall_mem_nhds w₀ (show (0 : ℝ) < η from hη)] with w hw A hA x
  obtain ⟨R, hR, -, -, -, hRδ, -⟩ := h (w - w₀) (by
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← dist_eq_norm]
    exact hw)
  have h1 : (D.perturbation w).toFun A x - (D.perturbation w₀).toFun A x = R.toFun A x := by
    have h2 := D.perturbation_add_toFun hA (w - w₀) w₀
    rw [sub_add_cancel] at h2
    rw [h2, hR, Pi.add_apply, add_sub_cancel_right]
  have h3 := (R.enorm_le x hA).trans (ENNReal.coe_le_coe.2 hRδ)
  rw [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hδ.le] at h3
  rw [h1]
  exact h3

variable [T2Space M] [SigmaCompactSpace M] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {D : PerturbationSpace F X} {κ : Type} [Fintype κ]
  {b : κ → Λ → ℝ} {c : Λ → (M → FormSpace) → Φ} {ι : Type*} {𝓁 : Filter ι}

/-- **Solutions with variable perturbations for parameters which converge** are approximate
solutions for the limit. -/
theorem Family.isApproximateSolution_universal (hPD : Disjoint P.core D.domain)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) {l₀ : Λ} {w₀ : κ → X} {Q : Perturbation (F.stretch (P.metric l₀))}
    (hQ : Q.toFun = ((P.withTerms D w₀ hPD hb).rebase l₀).term l₀)
    {z : ι → (Λ × (κ → X)) × (M → FormSpace)} (hz : Tendsto (fun n => (z n).1) 𝓁 (𝓝 (l₀, w₀)))
    (hA : ∀ n, F.IsConnection (z n).2) {𝓠 : Set (Perturbation (F.stretch (P.metric l₀)))}
    {τ : M → ℝ} {ε : ℝ} (hε : 0 < ε) (hC : ∃ C : ℝ≥0, ∀ᶠ n in 𝓁,
      ∫⁻ x, (F.stretch (P.metric l₀)).endDensity τ ((P.metric l₀).components (z n).2) x
        ∂(T.stretch (P.metric l₀)).volume ≤ C)
    (h𝓠 : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in 𝓁, ∃ Q ∈ 𝓠, ∀ x, t₀ < τ x → τ x < t →
      Q.equation ((P.metric l₀).components (z n).2) x = 0)
    (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V, (P.universal D b c).equation (z n) y = 0) :
    Q.IsApproximateSolution 𝓠 τ ε 𝓁 fun n => (P.metric l₀).components (z n).2 := by
  have hl : Tendsto (fun n => (z n).1.1) 𝓁 (𝓝 l₀) := hz.fst_nhds
  refine (P.withTerms D w₀ hPD hb).isApproximateSolution hQ hl hA hε hC h𝓠 fun x => ?_
  obtain ⟨V, hV, h⟩ := h x
  -- the left side for the limit of the perturbations
  have h1 : ∀ᶠ n in 𝓁, ∀ y ∈ V, F.theory.equation (P.metric (z n).1.1) (z n).2 y +
      (P.withTerms D w₀ hPD hb).term (z n).1.1 (z n).2 y =
        ∑ i, b i (z n).1.1 • ((D.perturbation (w₀ i)).toFun (z n).2 y -
          (D.perturbation ((z n).1.2 i)).toFun (z n).2 y) := by
    filter_upwards [h] with n hn y hy
    have h1 (w : κ → X) : (P.universal D b c).equation (((z n).1.1, w), (z n).2) y =
        F.theory.equation (P.metric (z n).1.1) (z n).2 y + (P.term (z n).1.1 (z n).2 y +
          ∑ i, b i (z n).1.1 • (D.perturbation (w i)).toFun (z n).2 y) := by
      simp [Problem.equation]
    have h2 := congrFun (P.withTerms_equation (c := c) D w₀ hPD hb (z n).1.1 (z n).2) y
    refine h2.trans (((sub_zero _).symm.trans (congrArg _ (hn y hy).symm)).trans ?_)
    rw [h1]
    refine (congrArg (_ - ·) (h1 (z n).1.2)).trans ?_
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have h2 : ∀ δ > 0, ∀ᶠ n in 𝓁, ∀ y ∈ V, ‖F.theory.equation (P.metric (z n).1.1) (z n).2 y +
      (P.withTerms D w₀ hPD hb).term (z n).1.1 (z n).2 y‖ ≤ δ := fun δ hδ => by
    set N : ℝ := 1 + ∑ i, (|b i l₀| + 1)
    have hN : 0 < N := by positivity
    have h3 (i : κ) : ∀ᶠ n in 𝓁, |b i (z n).1.1| ≤ |b i l₀| + 1 :=
      ((((hb i).continuous.tendsto l₀).comp hl).abs).eventually_le_const (lt_add_one _)
    have h4 (i : κ) := (((continuous_apply i).tendsto w₀).comp hz.snd_nhds).eventually
      (D.eventually_norm_toFun_sub_le (w₀ i) (div_pos hδ hN))
    filter_upwards [h1, eventually_all.2 h3, eventually_all.2 h4] with n h1 h3 h4 y hy
    rw [h1 y hy]
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans (b := ∑ i, (|b i l₀| + 1) * (δ / N)) ?_
    · rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul (h3 i) (h4 i (z n).2 (hA n) y) (norm_nonneg _) (by positivity)
    · rw [← Finset.sum_mul, mul_div_assoc', div_le_iff₀ hN, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le
  by_cases hx : x ∈ D.domain
  · refine ⟨V, hV, h2, .inl ?_⟩
    have h3 : ∀ᶠ z : Λ × M in 𝓝 (l₀, x), z.2 ∉ P.core :=
      (P.isCompact_core.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hPD.notMem_of_mem_left h hx
    exact h3.mono fun z hz => (P.metric_eq_one _ hz).trans (P.metric_eq_one _ hz).symm
  · refine ⟨V ∩ D.domainᶜ, inter_mem hV (D.isSummable.isCompact.isClosed.isOpen_compl.mem_nhds hx),
      fun δ hδ => (h2 δ hδ).mono fun n hn y hy => hn y hy.1, .inr ?_⟩
    filter_upwards [h1] with n h1 y hy
    refine (h1 y hy.1).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [(D.perturbation _).eq_zero hy.2, (D.perturbation _).eq_zero hy.2, sub_zero, smul_zero]

end FurtherProofs.InstantonKnot
