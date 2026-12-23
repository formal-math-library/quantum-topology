/-
The unperturbed Chern-Simons functional of an integral homology 3-sphere.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.Closed.ClosedForms
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.HomologySphere

/-!
# The unperturbed functional of a homology sphere

* `InstantonFloer.Closed.criticalSet_zero_eq_flat`: the critical points are the flat connections.
* `InstantonFloer.Closed.hasOnlyTrivialReducible_zero`: on an integral homology 3-sphere the
  trivial connection is non-degenerate and, up to gauge, the only reducible critical point.

Non-degeneracy is Hodge theory: `d γ + *d b = 0` and `d* b = 0` give `d γ = 0` and `d b = 0` by
Stokes, so `b = d f`, and `d* b = 0` makes `b = 0`.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- The fundamental group of an integral homology 3-sphere is perfect. -/
theorem commutator_eq_top_of_isIntegralHomologySphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (x : M) :
    _root_.commutator (FundamentalGroup M x) = ⊤ := by
  obtain ⟨-, -, -, -, hc, hH⟩ := hM
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 hc
  exact (Hurewicz.subsingleton_homology_one_iff_commutator ULift.moduleEquiv x).1 hH

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e)

/-- The gradient of the zero perturbation vanishes. -/
theorem PerturbationFamily.gradient_zero_eq (A : Form M) : P.gradient P.zero A = 0 := by
  funext a x
  simp [PerturbationFamily.gradient, PerturbationFamily.zero]

/-- **The critical points of the unperturbed functional are the flat connections.** -/
theorem criticalSet_zero_eq_flat :
    criticalSet P P.zero = {A | IsConnection A ∧ starCurvature e A = 0} := by
  ext A
  simp [criticalSet, vectorField, P.gradient_zero_eq]

/-- The trivial connection is a critical point of the unperturbed functional. -/
theorem zero_mem_criticalSet_zero : (0 : Form M) ∈ criticalSet P P.zero := by
  rw [criticalSet_zero_eq_flat]
  refine ⟨fun a => ⟨contMDiff_const, fun x => rfl⟩, ?_⟩
  funext a x
  have hd : ∀ b, e.deriv b (0 : M → ℍ[ℝ]) x = 0 := fun b => by
    simp only [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
    rfl
  simp [starCurvature, hd, Ring.lie_def]

variable [T2Space M] [CompactSpace M]

omit [CompactSpace M] [T2Space M] in
/-- A continuous non-negative function with integral zero for the volume of the frame vanishes. -/
theorem eq_zero_of_integral_eq_zero {φ : M → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (hint : Integrable φ (Manifold.frameVolume e.toFun))
    (h : ∫ x, φ x ∂Manifold.frameVolume e.toFun = 0) : φ = 0 := by
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  exact (hφ.ae_eq_iff_eq (Manifold.frameVolume e.toFun) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg h0 hint).1 h)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The derivatives along the frame of a smooth real function are smooth. -/
theorem contMDiff_frameDeriv_real {φ : M → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ) (k : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (Manifold.frameDeriv e.toFun k φ) :=
  Manifold.contMDiff_frameDeriv (contMDiffOn_univ.1 (e.isFrame.contMDiffOn k)) hφ

variable [ConnectedSpace M] {x₀ : M}

/-- A pair of a real function `φ` and a real one-form `μ` with `dφ + *dμ = 0` and `d* μ = 0` on
a manifold with perfect fundamental group has `dφ = 0` and `μ = 0`. -/
theorem eq_zero_of_real_harmonic (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤)
    {φ : M → ℝ} {μ : Fin 3 → M → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    (hμ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (μ k))
    (h1 : ∀ k x, Manifold.frameDeriv e.toFun k φ x + Manifold.frameCurl e.isFrame μ k x = 0)
    (h2 : ∀ x, ∑ i, (Manifold.frameDeriv e.toFun i (μ i) x +
      Manifold.frameDivergence e.isFrame i x * μ i x) = 0) :
    (∀ k x, Manifold.frameDeriv e.toFun k φ x = 0) ∧ ∀ k x, μ k x = 0 := by
  have hη := fun k => contMDiff_frameDeriv_real (e := e) hφ k
  have hcl := Manifold.frameCurl_frameDeriv e.isFrame hφ
  obtain ⟨hi, hI⟩ := Manifold.integral_sum_mul_frameCurl e.isFrame hη hμ hcl
  have hsq : ∀ x, ∑ k, Manifold.frameDeriv e.toFun k φ x * Manifold.frameCurl e.isFrame μ k x =
      -∑ k, Manifold.frameDeriv e.toFun k φ x ^ 2 := fun x => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_neg_of_add_eq_zero_right (h1 k x)]
    ring
  simp only [hsq] at hi hI
  rw [integral_neg, neg_eq_zero] at hI
  have hzero := eq_zero_of_integral_eq_zero (e := e)
    (continuous_finsetSum _ fun k _ => ((hη k).continuous.pow 2))
    (fun x => Finset.sum_nonneg fun k _ => sq_nonneg _) (by simpa using hi.neg) hI
  have hdφ : ∀ k x, Manifold.frameDeriv e.toFun k φ x = 0 := fun k x => by
    have h := congrFun hzero x
    simp only [Pi.pow_apply, Pi.zero_apply] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (h k (Finset.mem_univ k))
  refine ⟨hdφ, ?_⟩
  obtain ⟨f, hf, hfd⟩ := exists_frameDeriv_eq_of_frameCurl_eq_zero e hπ hμ fun k x => by
    have h := h1 k x
    rwa [hdφ, zero_add] at h
  obtain ⟨hj, hJ⟩ := Manifold.integral_sum_frameDeriv_mul_eq_zero e.isFrame hf hμ h2
  simp only [hfd] at hj hJ
  have hzero' := eq_zero_of_integral_eq_zero (e := e)
    (continuous_finsetSum _ fun k _ => ((hμ k).continuous.mul (hμ k).continuous))
    (fun x => Finset.sum_nonneg fun k _ => mul_self_nonneg _) hj hJ
  intro k x
  have h := congrFun hzero' x
  simp only [Pi.mul_apply, Pi.zero_apply] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h
  exact mul_self_eq_zero.1 (h k (Finset.mem_univ k))

/-- **The trivial connection is non-degenerate over a perfect fundamental group.** -/
theorem isNondegenerate_zero_of_perfect (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    IsNondegenerate P P.zero 0 := by
  intro u hu hhess
  obtain ⟨hu1, -, hu2⟩ := hu
  have hgd : P.gradientDeriv P.zero 0 u.2 = 0 := by
    funext a x
    simp [PerturbationFamily.gradientDeriv, P.gradient_zero_eq]
  simp only [hessian, hgd, extendedHessian, Prod.mk_add_mk, add_zero, Prod.mk_eq_zero] at hhess
  have hL : ∀ L : ℍ[ℝ] →L[ℝ] ℝ, (∀ k x, L (e.deriv k u.1 x) = 0) ∧ ∀ k x, L (u.2 k x) = 0 := by
    intro L
    have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ k x,
        Manifold.frameDeriv e.toFun k (fun y => L (f y)) x = L (e.deriv k f x) := fun hf k x =>
      deriv_clm_comp e L ((hf x).mdifferentiableAt (by simp)) k
    have h := eq_zero_of_real_harmonic (e := e) hπ (φ := fun x => L (u.1 x))
      (μ := fun k x => L (u.2 k x)) (L.contDiff.comp_contMDiff hu1)
      (fun k => L.contDiff.comp_contMDiff (hu2 k).1) (fun k x => by
        have h := congrArg L (congrFun (congrFun hhess.2 k) x)
        simp only [covDeriv, starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self,
          add_zero, sub_zero, map_add,
          map_sub, map_sum, map_smul, map_zero, smul_eq_mul] at h
        simp only [Manifold.frameCurl, hd hu1, hd (hu2 _).1]
        exact h) (fun x => by
        have h := congrArg L (congrFun hhess.1 x)
        simp only [covAdjoint, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero,
          map_neg, map_add, map_sum,
          map_smul, map_zero, neg_eq_zero, smul_eq_mul] at h
        simp only [hd (hu2 _).1]
        exact h)
    refine ⟨fun k x => ?_, h.2⟩
    rw [← hd hu1]
    exact h.1 k x
  have hzero : ∀ q : ℍ[ℝ], (∀ L : ℍ[ℝ] →L[ℝ] ℝ, L q = 0) → q = 0 := fun q hq =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) hq
  refine ⟨funext fun k => funext fun x => hzero _ fun L => (hL L).2 k x, ?_⟩
  funext k x
  simp only [covDeriv, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero]
  exact hzero _ fun L => (hL L).1 k x

omit [ConnectedSpace M] in
/-- **The trivial connection is the only reducible flat connection of a homology sphere, and it
is non-degenerate.** -/
theorem hasOnlyTrivialReducible_zero (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    HasOnlyTrivialReducible P P.zero := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hπ := commutator_eq_top_of_isIntegralHomologySphere hM x₀
  refine ⟨zero_mem_criticalSet_zero P, isNondegenerate_zero_of_perfect P hπ, fun A hA hirr => ?_⟩
  rw [criticalSet_zero_eq_flat] at hA
  exact exists_eq_gaugeTransform_zero hπ hA.1 hA.2 hirr

end InstantonFloer.Closed

end
