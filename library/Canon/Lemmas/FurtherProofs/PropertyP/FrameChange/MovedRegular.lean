/-
Regular critical points in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CriticalKernel

/-!
# Regular critical points in another frame

The gauge fixing depends on the metric, but the kernel of the Hessian does not: at a regular
critical point it consists of the directions of the gauge transformations.  So regular critical
points are regular for every invariant frame.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsRegular.moved`: regular critical points.
* `FurtherProofs.PropertyP.SliceTerm.exists_gaugeTransform_eq_of_moved`: representatives of the
  critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold FarTopology.InstantonClosed GaugeAnalysis
open InstantonFloer.Closed (Form OrientedFrame matForm l2Inner starCovCurl hessian)

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}

/-- Gauge transformations in another frame. -/
theorem gaugeTransform_matForm_transition (u : N → ℍ[ℝ]) (A : Form N) :
    gaugeTransform f.toFun u (matForm (e.transition f) A) =
      matForm (e.transition f) (gaugeTransform e.toFun u A) := by
  funext i x
  simp only [gaugeTransform, matForm, frameDeriv_eq_sum_frameMatrix_smul e.isFrame f.toFun,
    Finset.mul_sum, Finset.sum_mul, smul_add, Finset.sum_add_distrib, mul_smul_comm, smul_mul_assoc]
  rfl

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] {S : SliceTerm e.isFrame q}
  {A : Form N}

/-- **Representatives of the critical points** in another frame. -/
theorem SliceTerm.exists_gaugeTransform_eq_of_moved {κ : Type*} {x : κ → Form N}
    {ht : IsTwist e.toFun q} {ht' : IsTwist f.toFun q} (hx : ∀ A, S.IsCritical A →
      ∃ k, ∃ u ∈ gaugeGroup (𝓡 3) q, gaugeTransform e.toFun u A = x k)
    (hA : (S.moved ht ht').IsCritical A) : ∃ k, ∃ u ∈ gaugeGroup (𝓡 3) q,
      gaugeTransform f.toFun u A = matForm (e.transition f) (x k) := by
  rw [← matForm_transition_symm f e A] at hA ⊢
  obtain ⟨k, u, hu, h⟩ := hx _ (isCritical_moved_iff.1 hA)
  exact ⟨k, u, hu, by rw [gaugeTransform_matForm_transition, h]⟩

/-- **Regular critical points** are regular in every frame. -/
theorem SliceTerm.IsRegular.moved [Finite G] (hreg : S.IsRegular A) (hS : S.IsHolonomyGradient)
    (hA : S.IsCritical A) (ht : IsTwist e.toFun q) (ht' : IsTwist f.toFun q) :
    (S.moved ht ht').IsRegular (matForm (e.transition f) A) := by
  intro φ b hφ hφ0 hφt hb hdiv heq
  obtain ⟨P, π, hP⟩ := hS.exists_gradient_eq
  set a := matForm (f.transition e) b
  have hab : matForm (e.transition f) a = b := matForm_transition_symm f e b
  have ha : IsConnection (𝓡 3) q a := hb.matForm (contMDiff_transition f e) (ht'.transition_smul ht)
  have hd := hA.1.covDeriv ht e.isFrame hφ hφ0 hφt
  have h1 : matForm (cofactorField e f) (starCovCurl e A a + S.deriv A a) =
      matForm (e.transition f) (covDeriv e.toFun A φ) := by
    have h1 := starCovCurl_matForm_transition e f A fun l => (ha l).1
    have h2 := S.moved_deriv ht ht' (matForm (e.transition f) A) b
    rw [matForm_transition_symm] at h2
    rw [matForm_add, ← h1, ← h2, hab]
    funext i x
    exact (heq i x).trans (congrFun (congrFun (covDeriv_matForm e f A φ) i) x)
  have h2 : matForm (e.transition f) (covDeriv e.toFun A φ) = 0 := by
    refine eq_zero_of_l2Inner_self f (fun i => ?_) ?_
    · exact ((hd.matForm (contMDiff_transition e f) (ht.transition_smul ht')) i).1.continuous
    nth_rw 1 [← h1]
    rw [l2Inner_matForm_cofactorField, matForm_transition_symm, ← gradientDeriv_eq hP hA.1 ha,
      ← hessian_form_snd, l2Inner_hessian_comm P π hA.1.closed ha.closed hd.closed,
      hA.hessian_covDeriv hP hφ hφ0]
    simp [l2Inner]
  have h3 : covDeriv e.toFun A φ = 0 := by
    rw [← matForm_transition_symm e f (covDeriv e.toFun A φ), h2, matForm_zero_right]
  have h4 : starCovCurl e A a + S.deriv A a = 0 := by
    rw [← matForm_cofactorField_symm e f (starCovCurl e A a + S.deriv A a), h1, h2,
      matForm_zero_right]
  have h5 : IsConnection (𝓡 3) q (0 : Form N) := by
    simpa using hb.sub hb
  have h6 : S.deriv A 0 = 0 := by
    simpa using S.deriv_smul 0 hA.1 ha
  obtain ⟨ψ, hψ, -, -, hψa⟩ := hreg.exists_covDeriv_eq ht hS hA ha h4
  refine ⟨(hreg φ 0 hφ hφ0 hφt h5 (fun x => ?_) fun i x => ?_).1,
    eq_zero_of_l2Inner_self f (fun i => (hb i).1.continuous) ?_⟩
  · simp [covDivergence, Pi.zero_def, frameDeriv_fun_const, Ring.lie_def]
  · rw [h6, h3]
    simp [covExtDeriv, extDeriv, Pi.zero_def, frameDeriv_fun_const, Ring.lie_def]
  · have h7 : covDeriv f.toFun (matForm (e.transition f) A) ψ = b := by
      rw [← hab, ← hψa]
      exact covDeriv_matForm e f A ψ
    have h8 := integral_sum_inner_covDeriv f.isFrame
      (hA.1.matForm (contMDiff_transition e f) (ht.transition_smul ht')) hb hψ
    simp only [h7, hdiv, inner_zero_left] at h8
    simpa [l2Inner] using h8

end FurtherProofs.PropertyP
