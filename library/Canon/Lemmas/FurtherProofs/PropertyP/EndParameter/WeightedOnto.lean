/-
The deformation operator with a weight is onto if no solution of the adjoint equation grows slowly.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.WeightedCokernel

/-!
# The range of the deformation operator with a weight

## Main result

* `FurtherProofs.PropertyP.surjective_weightedDeformation_of_forall_eq_zero`: the operator is onto
  if the solutions of the adjoint equation vanish which the weight bounds.
-/

open scoped ContDiff ENNReal Manifold NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {σ : M → ℝ} {δ : ℝ}
  {A : Fin 4 → M → ℍ[ℝ]}

/-- **The deformation operator with a weight is onto** if the solutions of the adjoint equation
vanish which the weight bounds. -/
theorem surjective_weightedDeformation_of_forall_eq_zero (ht : IsTwist e q)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hσ : IsExhaustion e σ) (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (htr : HasTranslations e σ) {S : ℝ≥0}
    (hS : ∀ J : ↥(frameSobolevJets FormSpace he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
    (hF : (weightedDeformation ht hA hm hσ hσG δ).IsFredholm)
    (hco : ∀ w : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
      IsCarried (twistForm q) imaginaryForms w → (∀ x, deformationAdjointAt he A w x = 0) →
      (∃ C, ∀ x, ‖w x‖ ≤ C * Real.exp (δ * σ x)) → w = 0) :
    Function.Surjective (weightedDeformation ht hA hm hσ hσG δ) := by
  have h0 : IsWeightFunction e G fun _ => (0 : ℝ) :=
    ⟨contMDiff_const, ⟨0, fun x i => by rw [frameDeriv_fun_const, abs_zero]⟩, fun _ _ => rfl⟩
  have h1 : gradientTerm ht he h0 = 0 := by
    refine ContinuousLinearMap.ext fun f => Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_twistedField (h0.memLp_top he) (h0.isTwistedField ht) f,
      Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp [symbolAt, frameDeriv_fun_const]
  have h2 : weightedDeformation ht hA hm hσ hσG δ + gradientTerm ht he h0 ∘L
      twistedValue (twistForm q) imaginaryForms he = weightedDeformation ht hA hm hσ hσG δ := by
    rw [h1, ContinuousLinearMap.zero_comp, add_zero]
  rw [← h2]
  refine h0.surjective_of_forall_eq_zero ht hA hm hσ hσG hN htr hS (by rwa [h2])
    fun w hw hwc hD hlim => hco w hw hwc hD ?_
  obtain ⟨K, hK, hK1⟩ := mem_cocompact.1 (hlim.norm.eventually_le_const
    (norm_zero.trans_lt one_pos))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((Real.continuous_exp.comp
    (h0.sub_mul hσ hσG δ).contMDiff.continuous).smul hw.continuous).continuousOn
  refine ⟨max C 1, fun x => ?_⟩
  have h3 : ‖Real.exp (0 - δ * σ x) • w x‖ ≤ max C 1 := by
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_left _ _)
    · exact (hK1 hx).trans (le_max_right _ _)
  rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, zero_sub, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at h3

end FurtherProofs.PropertyP
