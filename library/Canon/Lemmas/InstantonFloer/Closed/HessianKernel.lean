/-
Non-degenerate critical points: the kernel of the Hessian is tangent to the gauge orbit.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.SmoothCovDeriv
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DampedAdjoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FormFieldPair
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd
import Canon.Lemmas.GaugeAnalysis.ClosedVariation

/-!
# The kernel of the Hessian at a critical point

A critical point `A` of the perturbed Chern-Simons functional is non-degenerate in the directions
transverse to its gauge orbit: the kernel of the Hessian on 1-forms is the tangent space of the
orbit, the covariant derivatives `d_A f` of functions.

## Main results

* `InstantonFloer.Closed.isNondegenerate_iff_exists_covDeriv`: for the extended Hessian.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory FarTopology.InstantonClosed GaugeAnalysis

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {A : Form M}

omit [T2Space M] in
/-- The directions of the gauge transformations lie in the kernel of the Hessian at a critical
point. -/
theorem hessian_covDeriv_eq_zero (hA : A ∈ criticalSet P π) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hre : ∀ x, (f x).re = 0) :
    (hessian P π A (0, covDeriv e A f)).2 = 0 := by
  rw [hessian_form_snd]
  funext i x
  refine (Cylinder.starCovCurl_add_gradientDeriv_covDeriv P π hA.1 hf hre i x).trans ?_
  rw [hA.2]
  simp [Ring.lie_def]

/-- **Non-degenerate in the directions transverse to the gauge orbit.**  A critical point `A` is
non-degenerate exactly if the kernel of the Hessian `b ↦ * d_A b + D(grad π)_A b` on 1-forms is the
tangent space of the gauge orbit, which consists of the covariant derivatives `d_A f`. -/
theorem isNondegenerate_iff_exists_covDeriv (hA : A ∈ criticalSet P π) :
    IsNondegenerate P π A ↔ ∀ b, IsConnection b →
      starCovCurl e A b + P.gradientDeriv π A b = 0 → ∃ f : M → ℍ[ℝ],
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f ∧ (∀ x, (f x).re = 0) ∧ covDeriv e A f = b := by
  have hT := solvableOperator_hessianEnd P π hA.1
  set T := hessianEnd P π hA.1 with hT_def
  have hsnd : ∀ u : Pair M, (hessian P π A u).2 = covDeriv e A u.1 + (hessian P π A (0, u.2)).2 :=
    fun u => by
      rw [hessian_form_snd]
      funext a x
      exact add_assoc _ _ _
  constructor
  · intro h b hb hb0
    have hK := hT.toRegularOperator.finiteDimensional_ker_sub 0
    obtain ⟨k, hk, r, hr, hkr⟩ := (LinearMap.ker
      (T - (0 : ℝ) • LinearMap.id)).exists_add_mem_mem_orthogonal (formField e b hb)
    have hk0 : T k = 0 := by simpa using hk
    obtain ⟨w, hw, -⟩ := hT.exists_apply_sub_eq 0 (f := r) fun z hz => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hr z (by simpa using hz)
    rw [zero_smul, sub_zero] at hw
    obtain ⟨hf, hf0, hv⟩ := isSmoothPair_toPair w
    have hfc := Casson.isConnection_covDeriv_of_smooth (e := e) hA.1 hf hf0
    have hkp := h (toPair k) (isSmoothPair_toPair k) (by
      rw [← toPair_hessianEnd P π hA.1, ← hT_def, hk0, map_zero])
    set c := b - covDeriv e A (toPair w).1 with hc
    have hcc : IsConnection c := fun a =>
      ⟨(hb a).1.sub (hfc a).1, fun x => by simp [hc, (hb a).2 x, (hfc a).2 x]⟩
    have h1 : (hessian P π A (0, (toPair w).2)).2 = c := by
      have h2 := congrArg (fun v => (toPair v).2) hkr
      simp only [← hw, map_add, toPair_formField, hT_def, toPair_hessianEnd, Prod.snd_add, hkp.1,
        zero_add] at h2
      rw [hsnd] at h2
      rw [hc, h2, add_sub_cancel_left]
    have h2 : (hessian P π A (0, c)).2 = 0 := by
      have h3 : formField e c hcc = formField e b hb - formField e _ hfc :=
        toPair_injective <| by simp only [map_sub, toPair_formField, Prod.mk_sub_mk, sub_zero, hc]
      rw [← toPair_formField (e := e) hcc, ← toPair_hessianEnd P π hA.1, h3, map_sub, map_sub,
        toPair_hessianEnd, toPair_hessianEnd, toPair_formField, toPair_formField, Prod.snd_sub,
        hessian_covDeriv_eq_zero hA hf hf0, hessian_form_snd, hb0, sub_zero]
    have h3 : c = 0 := eq_zero_of_l2Inner_self e (fun i => (hcc i).1.continuous) <| by
      nth_rw 1 [← h1]
      rw [l2Inner_hessian_comm P π hA.1 hv hcc, h2]
      simp [l2Inner]
    exact ⟨(toPair w).1, hf, hf0, (sub_eq_zero.1 h3).symm⟩
  · intro h u hu hu0
    have hfc := Casson.isConnection_covDeriv_of_smooth (e := e) hA.1 hu.1 hu.2.1
    have h1 : covDeriv e A u.1 + (hessian P π A (0, u.2)).2 = 0 := by rw [← hsnd, hu0]; rfl
    have h2 : covDeriv e A u.1 = 0 := by
      refine eq_zero_of_l2Inner_self e (fun i => (hfc i).1.continuous) ?_
      have h3 := l2Inner_hessian_comm P π hA.1 hu.2.2 hfc
      rw [hessian_covDeriv_eq_zero hA hu.1 hu.2.1] at h3
      nth_rw 1 [eq_neg_of_add_eq_zero_left h1]
      simpa [l2Inner, integral_neg] using h3
    rw [h2, zero_add, hessian_form_snd] at h1
    obtain ⟨f, hf, hf0, hfb⟩ := h _ hu.2.2 h1
    refine ⟨eq_zero_of_l2Inner_self e (fun i => (hu.2.2 i).1.continuous) ?_, h2⟩
    have h4 : covAdjoint e A u.2 = 0 := (add_zero _).symm.trans (congrArg Prod.fst hu0)
    nth_rw 2 [← hfb]
    rw [← Cylinder.integral_inner_covAdjoint_eq_l2Inner e hA.1 (fun a => (hu.2.2 a).1) hf, h4]
    simp

end InstantonFloer.Closed
