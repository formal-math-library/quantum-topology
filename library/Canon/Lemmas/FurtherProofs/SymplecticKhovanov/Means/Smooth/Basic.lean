/-
First lemmas: smoothness of means.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Smoothness of means: first lemmas

## Main results

* `SeidelSmith.contDiffOn_integral`: smoothness of the mean in the map.
-/

open Set Metric MeasureTheory HeegaardFloer FloerAnalysis Filter
open FloerAnalysis.TR (StripSections)
open scoped Manifold ContDiff ENNReal BoundedContinuousFunction Topology

noncomputable section

namespace SeidelSmith

section Mean

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Means of bounded continuous functions over a finite measure, as a linear map. -/
theorem exists_meanMap {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (c : α →ᵇ F →L[ℝ] G) :
    ∃ L : (α →ᵇ F) →L[ℝ] G, ∀ φ, L φ = ∫ a, c a (φ a) ∂μ := by
  borelize G
  have h : ∀ φ : α →ᵇ F, Integrable (fun a => c a (φ a)) μ := fun φ =>
    (fibreApply c φ).integrable μ
  refine ⟨LinearMap.mkContinuous ⟨⟨fun φ => ∫ a, c a (φ a) ∂μ, fun φ ψ => ?_⟩, fun r φ => ?_⟩
    (‖c‖ * μ.real univ) fun φ => ?_, fun φ => rfl⟩
  · rw [← integral_add (h φ) (h ψ)]
    exact integral_congr_ae (.of_forall fun a => by simp)
  · rw [RingHom.id_apply, ← integral_smul]
    exact integral_congr_ae (.of_forall fun a => by simp)
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun a => ?_)).trans_eq
      (mul_right_comm _ ‖φ‖ _)
    exact ((c a).le_opNorm _).trans (mul_le_mul (c.norm_coe_le_norm a) (φ.norm_coe_le_norm a)
      (norm_nonneg _) (norm_nonneg c))

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The mean of a smooth function** along maps of a compact set is smooth in the map. -/
theorem contDiffOn_integral {K : Set Q} (hK : IsCompact K) {μ : Measure Q} [IsFiniteMeasure μ]
    (hμ : μ Kᶜ = 0) {c : Q → F →L[ℝ] G} (hc : Continuous c) {O : Set (Q × E)} (hO : IsOpen O)
    {g : Q × E → F} (hg : ContDiffOn ℝ ∞ g O) (j : W →L[ℝ] Q →ᵇ E) :
    IsOpen {w | ∀ q ∈ K, (q, j w q) ∈ O} ∧
      ContDiffOn ℝ ∞ (fun w => ∫ q, c q (g (q, j w q)) ∂μ) {w | ∀ q ∈ K, (q, j w q) ∈ O} ∧
      ∀ w, (∀ q ∈ K, (q, j w q) ∈ O) → ∀ v,
        fderiv ℝ (fun w => ∫ q, c q (g (q, j w q)) ∂μ) w v =
          ∫ q, c q (fderiv ℝ (fun e => g (q, e)) (j w q) (j v q)) ∂μ := by
  have key : ∀ w, (∀ q ∈ K, (q, j w q) ∈ O) → ∃ N ∈ 𝓝 w, N ⊆ {w | ∀ q ∈ K, (q, j w q) ∈ O} ∧
      ContDiffAt ℝ ∞ (fun w => ∫ q, c q (g (q, j w q)) ∂μ) w ∧ ∀ v,
        fderiv ℝ (fun w => ∫ q, c q (g (q, j w q)) ∂μ) w v =
          ∫ q, c q (fderiv ℝ (fun e => g (q, e)) (j w q) (j v q)) ∂μ := fun w hw => by
    -- the functions near the map `j w` on `K`
    let κ : K → Q × E := fun q => (q, j w q)
    have hκ : Continuous κ := by fun_prop
    have := isCompact_iff_compactSpace.1 hK
    obtain ⟨δ, hδ, hδO⟩ := (isCompact_range hκ).exists_thickening_subset_open hO
      (range_subset_iff.2 fun q => hw q q.2)
    have hadd : ∀ z ∈ thickening (δ / 2) (range κ), ∀ e ∈ ball (0 : E) (δ / 2),
        (z.1, z.2 + e) ∈ O := fun z hz e he => by
      obtain ⟨a, ha, haz⟩ := mem_thickening_iff.1 hz
      refine hδO (mem_thickening_iff.2 ⟨a, ha, (dist_triangle _ z _).trans_lt ?_⟩)
      have : dist (z.1, z.2 + e) z < δ / 2 := by
        rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left]
        exact max_lt (half_pos hδ) (mem_ball_zero_iff.1 he)
      linarith
    have hfam : IsSmoothFibreFamily (fun (q : K) e => g (q.1, j w q + e)) (δ / 2) :=
      isSmoothFibreFamily_of_contDiffOn (f := fun z e => g (z.1, z.2 + e))
        isOpen_thickening.uniqueDiffOn (hg.comp (by fun_prop) fun z hz => hadd z.1 hz.1 z.2 hz.2)
        hκ (fun q => self_subset_thickening (half_pos hδ) _ (mem_range_self q)) isCompact_univ
        fun q => ⟨q, mem_univ _, rfl⟩
    let i : W →L[ℝ] K →ᵇ E :=
      (BoundedContinuousFunction.compContinuousCLM E ℝ ⟨Subtype.val, continuous_subtype_val⟩).comp j
    let c' : K →ᵇ F →L[ℝ] G := .mkOfCompact ⟨fun q => c q, by fun_prop⟩
    obtain ⟨L, hL⟩ := exists_meanMap (μ.comap ((↑) : K → Q)) c'
    have hsub : ∀ f : Q → G, ∫ q, f q ∂μ = ∫ q : K, f q ∂μ.comap (↑) := fun f => by
      rw [integral_subtype_comap hK.measurableSet, Measure.restrict_eq_self_of_ae_mem
        (mem_ae_iff.2 hμ)]
    have hnorm : ∀ w', ∀ q ∈ K, ‖j w' q - j w q‖ ≤ ‖i (w' - w)‖ := fun w' q hq => by
      have h := (i (w' - w)).norm_coe_le_norm ⟨q, hq⟩
      rwa [show i (w' - w) ⟨q, hq⟩ = j w' q - j w q by simp [i]] at h
    have hN : {w' | ‖i (w' - w)‖ < δ / 2} ∈ 𝓝 w :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [half_pos hδ])
    have heq : (fun w' => ∫ q, c q (g (q, j w' q)) ∂μ) =ᶠ[𝓝 w]
        L ∘ fibreMap (fun (q : K) e => g (q.1, j w q + e)) ∘ fun w' => i (w' - w) := by
      filter_upwards [hN] with w' hw'
      rw [Function.comp_apply, hL, hsub]
      refine integral_congr_ae (.of_forall fun q => ?_)
      have h := hfam.fibreMap_apply hw' q
      rw [show i (w' - w) q = j w' q - j w q by simp [i], add_sub_cancel] at h
      exact congrArg (c q) h.symm
    have hi : HasFDerivAt (fun w' => i (w' - w)) i w :=
      i.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const w)
    have h0 : ‖i (w - w)‖ < δ / 2 := by simp [half_pos hδ]
    have hd := L.hasFDerivAt.comp w ((hfam.hasFDerivAt_fibreMap h0).comp w hi)
    have hs : ContDiffAt ℝ ∞ (fun w' => i (w' - w)) w := by fun_prop
    refine ⟨_, hN, fun w' hw' q hq => ?_, ContDiffAt.congr_of_eventuallyEq
      (L.contDiff.contDiffAt.comp w (((contDiffOn_fibreMap hfam).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h0))).comp w hs)) heq, fun v => ?_⟩
    · have h := hadd (q, j w q) (self_subset_thickening (half_pos hδ) _ ⟨⟨q, hq⟩, rfl⟩)
        (j w' q - j w q) (mem_ball_zero_iff.2 ((hnorm w' q hq).trans_lt hw'))
      rwa [add_sub_cancel] at h
    · refine (DFunLike.congr_fun (heq.fderiv_eq.trans hd.fderiv) v).trans ((hL _).trans (Eq.trans
        (integral_congr_ae (.of_forall fun q => ?_)) (hsub _).symm))
      have h := hfam.fderiv.fibreMap_apply h0 q
      rw [show i (w - w) q = 0 by simp, fderiv_comp_add_left (f := fun e => g (q.1, e)),
        add_zero] at h
      exact congrArg (fun T : E →L[ℝ] F => c q (T (j v q))) h
  refine ⟨isOpen_iff_mem_nhds.2 fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨N, hN, hNO, -⟩ := key w hw
    exact mem_of_superset hN hNO
  · obtain ⟨N, hN, -, h, -⟩ := key w hw
    exact h.contDiffWithinAt
  · exact (key w hw).choose_spec.2.2.2

end Mean

end SeidelSmith
