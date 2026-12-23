/-
Multiplication of jets of class `L²_1` by bounded smooth fields of linear maps.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Manifold.SobolevJets

/-!
# Fields of linear maps acting on jets

On a framed manifold a smooth field of linear maps, bounded with its derivatives along the frame,
maps the space `L²_1` to itself, by the rule of Leibniz.

## Main definitions

* `FurtherProofs.PropertyP.IsBoundedField`: smooth, bounded, with bounded derivatives.
* `FurtherProofs.PropertyP.jetMul`: the action on jets.

## Main results

* `FurtherProofs.PropertyP.coeFn_jetMul`: the rule of Leibniz.
* `FurtherProofs.PropertyP.jetMul_jetMul`: composition.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A smooth field of linear maps, bounded with its derivatives along the frame. -/
structure IsBoundedField (e : ι → (x : M) → TangentSpace I x) (S : M → V →L[ℝ] W) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ S
  exists_bound : ∃ C, ∀ x, ‖S x‖ ≤ C ∧ ∀ i, ‖frameDeriv e i S x‖ ≤ C

/-- The derivative of a composition of fields. -/
theorem frameDeriv_clm_comp {S : M → V →L[ℝ] W} {R : M → U →L[ℝ] V} {x : M}
    (hS : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) S x)
    (hR : MDifferentiableAt I 𝓘(ℝ, U →L[ℝ] V) R x) (i : ι) :
    frameDeriv e i (fun y => (S y).comp (R y)) x =
      (frameDeriv e i S x).comp (R x) + (S x).comp (frameDeriv e i R x) :=
  frameDeriv_fun_bilin e i (ContinuousLinearMap.compL ℝ U V W) hS hR

/-- Compositions of bounded fields. -/
theorem IsBoundedField.comp {S : M → V →L[ℝ] W} {R : M → U →L[ℝ] V} (hS : IsBoundedField e S)
    (hR : IsBoundedField e R) : IsBoundedField e fun x => (S x).comp (R x) := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨D, hD⟩ := hR.exists_bound
  refine ⟨contMDiff_bilin (ContinuousLinearMap.compL ℝ U V W) hS.contMDiff hR.contMDiff,
    C * D + C * D, fun x => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x).1
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x).1
  refine ⟨((S x).opNorm_comp_le (R x)).trans ?_, fun i => ?_⟩
  · nlinarith [mul_le_mul (hC x).1 (hD x).1 (norm_nonneg _) hC0, mul_nonneg hC0 hD0]
  · rw [frameDeriv_clm_comp (hS.contMDiff.mdifferentiableAt (by simp))
      (hR.contMDiff.mdifferentiableAt (by simp))]
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((hC x).2 i) (hD x).1 (norm_nonneg _) hC0))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hC x).1 ((hD x).2 i) (norm_nonneg _) hC0)))

/-- The map on jets at a point of the action of a field. -/
def prolong (e : ι → (x : M) → TangentSpace I x) (S : M → V →L[ℝ] W) (x : M) :
    V × (ι → V) →L[ℝ] W × (ι → W) :=
  ((S x).comp (.fst ℝ V (ι → V))).prod (.pi fun i =>
    (S x).comp ((ContinuousLinearMap.proj i).comp (.snd ℝ V (ι → V))) +
      (frameDeriv e i S x).comp (.fst ℝ V (ι → V)))

theorem prolong_apply (S : M → V →L[ℝ] W) (x : M) (J : V × (ι → V)) :
    prolong e S x J = (S x J.1, fun i => S x (J.2 i) + frameDeriv e i S x J.1) := rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]

/-- A bounded field is essentially bounded. -/
theorem IsBoundedField.memLp_top {S : M → V →L[ℝ] W} (hS : IsBoundedField e S)
    [SecondCountableTopologyEither M (V →L[ℝ] W)] : MemLp S ∞ (frameVolume e) := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  exact memLp_top_of_bound hS.contMDiff.continuous.aestronglyMeasurable C
    (ae_of_all _ fun x => (hC x).1)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ U]

/-- The action on jets at a point is an essentially bounded field. -/
theorem IsBoundedField.memLp_top_prolong (he : IsLocalFrameOn I E ∞ e univ)
    {S : M → V →L[ℝ] W} (hS : IsBoundedField e S) : MemLp (prolong e S) ∞ (frameVolume e) := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  have hd : ∀ i, Continuous (frameDeriv e i S) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hS.contMDiff
      (by simp)
  have hc : Continuous (prolong e S) := continuous_clm_apply.2 fun J => by
    simp only [prolong_apply]
    exact (hS.contMDiff.continuous.clm_apply continuous_const).prodMk (continuous_pi fun i =>
      (hS.contMDiff.continuous.clm_apply continuous_const).add
        ((hd i).clm_apply continuous_const))
  refine memLp_top_of_bound hc.aestronglyMeasurable (2 * C) (ae_of_all _ fun x => ?_)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x).1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  have h1 : ‖S x J.1‖ ≤ C * ‖J‖ :=
    ((S x).le_opNorm _).trans (mul_le_mul (hC x).1 (norm_fst_le J) (norm_nonneg _) hC0)
  refine norm_prod_le_iff.2 ⟨h1.trans (by nlinarith [norm_nonneg J]),
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_add_le _ _).trans ?_⟩
  have h2 : ‖S x (J.2 i)‖ ≤ C * ‖J‖ := ((S x).le_opNorm _).trans
    (mul_le_mul (hC x).1 ((norm_le_pi_norm J.2 i).trans (norm_snd_le J)) (norm_nonneg _) hC0)
  have h3 : ‖frameDeriv e i S x J.1‖ ≤ C * ‖J‖ := ((frameDeriv e i S x).le_opNorm _).trans
    (mul_le_mul ((hC x).2 i) (norm_fst_le J) (norm_nonneg _) hC0)
  exact (add_le_add h2 h3).trans_eq (by ring)

variable [BoundarylessManifold I M] [T2Space M]

/-- The image of a jet is a jet. -/
theorem fieldMulL_prolong_mem (he : IsLocalFrameOn I E ∞ e univ) {S : M → V →L[ℝ] W}
    (hS : IsBoundedField e S) (J : ↥(frameSobolevJets V he)) :
    fieldMulL (frameVolume e) (prolong e S) (hS.memLp_top_prolong he) J.1 ∈
      frameSobolevJets W he := fun i => by
  have := isLocallyFiniteMeasure_frameVolume he
  have hf : LocallyIntegrable (fun x => (J.1 x).1) (frameVolume e) :=
    ((ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1)).locallyIntegrable one_le_two
  refine ((J.2 i).bilin_left (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hS.contMDiff hf).congr ?_ ?_
  all_goals
    filter_upwards [coeFn_fieldMulL (hS.memLp_top_prolong he) J.1] with x hx
    rw [hx, prolong_apply]
    rfl

/-- The action of a bounded field on jets. -/
def jetMul (he : IsLocalFrameOn I E ∞ e univ) {S : M → V →L[ℝ] W} (hS : IsBoundedField e S) :
    ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets W he) :=
  (fieldMulL (frameVolume e) (prolong e S) (hS.memLp_top_prolong he) ∘L
    (frameSobolevJets V he).subtypeL).codRestrict (frameSobolevJets W he) fun J => by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      exact fieldMulL_prolong_mem he hS J

/-- **The rule of Leibniz.** -/
theorem coeFn_jetMul (he : IsLocalFrameOn I E ∞ e univ) {S : M → V →L[ℝ] W}
    (hS : IsBoundedField e S) (J : ↥(frameSobolevJets V he)) :
    (jetMul he hS J).1 =ᵐ[frameVolume e] fun x =>
      (S x (J.1 x).1, fun i => S x ((J.1 x).2 i) + frameDeriv e i S x (J.1 x).1) :=
  coeFn_fieldMulL (hS.memLp_top_prolong he) J.1

/-- The actions of two fields compose. -/
theorem jetMul_jetMul (he : IsLocalFrameOn I E ∞ e univ) {S : M → V →L[ℝ] W} {R : M → U →L[ℝ] V}
    (hS : IsBoundedField e S) (hR : IsBoundedField e R) (J : ↥(frameSobolevJets U he)) :
    jetMul he hS (jetMul he hR J) = jetMul he (hS.comp hR) J := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_jetMul he hS (jetMul he hR J), coeFn_jetMul he hR J,
    coeFn_jetMul he (hS.comp hR) J] with x h1 h2 h3
  rw [h1, h2, h3]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [frameDeriv_clm_comp (hS.contMDiff.mdifferentiableAt (by simp))
    (hR.contMDiff.mdifferentiableAt (by simp)), map_add, add_apply, ContinuousLinearMap.comp_apply]
  abel

end FurtherProofs.PropertyP
