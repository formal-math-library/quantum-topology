/-
The derivative of the gradient along paths of perturbations and connections is a path of order zero.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Linearise

/-!
# The derivative of the gradient along two paths

For a path of perturbations that is bounded smooth in their norm and a smooth path of connections
whose fields are bounded smooth in every order, the derivatives of the gradients form a path of
order zero at the trivial connection: on an order they are the derivative in the field of one
smooth map of the perturbation and the field.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isZeroOrderPath_gradientDerivEnd`: the path.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The derivative in the second variable of a smooth map along two bounded smooth paths. -/
theorem isBddSmooth_fderiv_inr {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X × Y → Y} (hG : ContDiff ℝ ∞ G)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G p‖ ≤ C) {x : ℝ → X}
    {y : ℝ → Y} {j : ℕ} (hx : IsBddSmooth j x) (hy : IsBddSmooth j y) :
    IsBddSmooth j fun t => fderiv ℝ G (x t, y t) ∘L ContinuousLinearMap.inr ℝ X Y := by
  have hpair : IsBddSmooth j fun t => (x t, y t) := by
    simpa using (hx.map (ContinuousLinearMap.inl ℝ X Y)).add
      (hy.map (ContinuousLinearMap.inr ℝ X Y))
  exact (hpair.comp_contDiff (hG.fderiv_right (m := ∞) (by simp))
    (exists_bound_iteratedFDeriv_fderiv hb)).map
      ((ContinuousLinearMap.compL ℝ Y (X × Y) Y).flip (ContinuousLinearMap.inr ℝ X Y))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  {η : ℝ → P.Element} {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

include hA in
/-- The derivative of the gradient is continuous along the two paths in square mean. -/
theorem continuous_extension_gradientDerivEnd (hη : Continuous η) (hs : IsSmoothPath A) :
    Continuous fun t => (isJetBounded_gradientDerivEnd P (η t) (hA t)).extension := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_le_mul P
  refine continuous_iff_continuousAt.2 fun s => ?_
  obtain ⟨C, hC0, hC⟩ := exists_norm_gradientDerivEnd_sub_le P (η s)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hρ : 0 < ε / (2 * (C + 1)) := by positivity
  have h1 : ∀ᶠ t in 𝓝 s, ‖η t - η s‖ < ε / (2 * (K + 1)) := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (hη.tendsto s) _
      (show (0 : ℝ) < ε / (2 * (K + 1)) by positivity)
  filter_upwards [h1, eventually_forall_norm_sub_le (fun a => (hs a).continuous) s hρ]
    with t ht hd
  rw [dist_eq_norm]
  refine (norm_le_of_forall_coe (C := K * ‖η t - η s‖ + C * (ε / (2 * (C + 1)))) (by positivity)
    fun u => ?_).trans_lt ?_
  · rw [sub_apply, IsJetBounded.extension_coe, IsJetBounded.extension_coe, ← Completion.coe_sub,
      Completion.norm_coe, add_mul]
    have hsplit : gradientDerivEnd P (η t) (hA t) u - gradientDerivEnd P (η s) (hA s) u =
        gradientDerivEnd P (η t - η s) (hA t) u +
          (gradientDerivEnd P (η s) (hA t) u - gradientDerivEnd P (η s) (hA s) u) := by
      rw [← add_sub_assoc, ← gradientDerivEnd_add_element, sub_add_cancel]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hK _ (hA t) u) (hC (hA s) (hA t) _ hρ hd u))
  · have hK' : K * ‖η t - η s‖ < ε / 2 := by
      refine (mul_le_mul_of_nonneg_left ht.le hK0).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    have hC' : C * (ε / (2 * (C + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **The path of order zero.**  Along a bounded smooth path of perturbations and a smooth path of
connections with bounded smooth fields the derivatives of the gradients form a path of order
zero. -/
theorem exists_isZeroOrderPath_gradientDerivEnd (hη : ∀ j, IsBddSmooth j η) (hs : IsSmoothPath A)
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => formField e (A t) (hA t)) :
    ∃ B, IsZeroOrderPath isConnection_trivial
      (fun t => gradientDerivEnd P (η t) (hA t)) B := by
  set hJ := fun t => isJetBounded_gradientDerivEnd P (η t) (hA t)
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_le_mul P
  obtain ⟨Cη, hCη⟩ := (hη 0).exists_bound
  have hbd : ∀ t, ‖(hJ t).extension‖ ≤ K * |Cη| := fun t =>
    norm_le_of_forall_coe (by positivity) fun u => by
      rw [IsJetBounded.extension_coe, Completion.norm_coe]
      exact (hK _ (hA t) u).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hCη t).trans (le_abs_self Cη)) hK0) (norm_nonneg _))
  refine ⟨.ofNormedAddCommGroup (fun t => (hJ t).extension)
      (continuous_extension_gradientDerivEnd P hA (hη 0).continuous hs) _ hbd,
    fun t u => (hJ t).extension_coe u,
    fun n t => if hn : 2 ≤ n then
      SolvableOperator.scaleMap ((hJ t).isScaleBounded isConnection_trivial hn) else 0,
    fun n hn j => ?_, fun n hn t x => ?_⟩
  · simp only [dif_pos hn]
    obtain ⟨G, hGc, hGb, -, hGd⟩ :=
      exists_contDiff_gradientMap P (isConnection_trivial (M := M)) hn
    set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
    set x := fun t => hT.embed n (formField e (A t) (hA t))
    have hlift := isBddSmooth_fderiv_inr hGc hGb (hη j) (hp n j)
    convert hlift using 1
    refine funext fun t => SolvableOperator.ext_embed (hT := hT) (m := n) fun u => ?_
    rw [SolvableOperator.scaleMap_embed]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [hGd (η t) 0 (formField e (A t) (hA t)) u]
    have h2 : 0 + (toPair (formField e (A t) (hA t))).2 = A t := by
      rw [show toPair (formField e (A t) (hA t)) = (0, A t) from toPair_ofPair _ _, zero_add]
    refine congrArg _ ?_
    rw [(hessianEnd_apply_congr P (η t) (hA t)
      (isConnection_add_snd_toPair isConnection_trivial (formField e (A t) (hA t))) h2 u).2]
    refine (add_eq_right.2 ?_).symm
    refine toPair_injective ?_
    rw [show toPair (formField e _ _) = ((0 : M → ℍ[ℝ]), _) from toPair_ofPair _ _, map_zero]
    refine Prod.ext rfl (funext fun a => funext fun y => ?_)
    exact (tsum_congr fun i => zero_smul ℝ _).trans tsum_zero
  · simp only [dif_pos hn]
    exact (hJ t).inclusion_pow_scaleMap isConnection_trivial hn x

end FarTopology.InstantonClosed.Cylinder
