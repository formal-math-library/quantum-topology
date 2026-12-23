/-
Parametrices and closed smooth kernels.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelForm
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties

/-!
# Parametrices and smooth kernels

On smooth kernels the action of an operator on functionals through its formal transpose is the
action of the operator.  A parametrix plus a symmetric closed smooth kernel of degree one with
compact support is a parametrix; its propagator moves by that of the kernel.

## Main results

* `FurtherTheory.BV.sum_kernelIntegral_applyAt`: the transposed operator on a smooth kernel.
* `FurtherTheory.BV.exists_parametrix_add`: the shifted parametrix and its propagator.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function BVTheory

noncomputable section

universe u

namespace FurtherTheory.BV

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **On a smooth kernel a transposed operator acts as the operator**, summed over the places. -/
theorem sum_kernelIntegral_applyAt {E : FieldBundle n M} {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {d : ℤ} {A B : FieldOp E} (hA : IsFieldOperator d A)
    (hB : IsTranspose μ A B) (d' : ℤ) {K t : Kernel E 2} (hK : IsSmoothKernel K)
    (ht : IsTestKernel t) :
    ∑ i, kernelIntegral μ K (applyAt d' B i t) =
      kernelIntegral μ (∑ i, applyAt d' A i K) t := by
  have hBc : ∀ i, applyAt d' B i t = applyAt d' (BVTheory.transpose μ A) i t := fun i =>
    applyAt_congr_op (fun _ hu => hB.eq_apply hμ (hA.isTranspose_transpose hμ) hu) d' i ht.1
  simp only [hBc, Fin.sum_univ_two]
  rw [kernelIntegral_add_left hμ (hA.isSmoothKernel_applyAt d' 0 hK)
      (hA.isSmoothKernel_applyAt d' 1 hK) ht,
    (hA.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hA (hA.isFieldOperator_transpose hμ)
      d' 0 hK ht,
    (hA.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hA (hA.isFieldOperator_transpose hμ)
      d' 1 hK ht]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- The functional of a smooth kernel is supported in the support of the kernel. -/
theorem distSupport_kernelIntegral_subset {E : FieldBundle n M} (μ : Measure M) (K : Kernel E 2) :
    distSupport (kernelIntegral μ K) ⊆ tsupport K :=
  distSupport_subset_of_eq_zero (isClosed_tsupport K) fun t _ hd => by
    have h0 : ∀ x α, K x α * t x α = 0 := fun x α => by
      by_cases hx : x ∈ tsupport K
      · rw [congrFun (image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hd h hx) α]
        simp
      · rw [congrFun (image_eq_zero_of_notMem_tsupport hx) α]
        simp
    simp [kernelIntegral, h0]

/-- **A parametrix plus a closed smooth kernel is a parametrix**, if the kernel is symmetric, of
degree one, with values in the fields and with compact support. -/
theorem exists_parametrix_add (Φ : Parametrix G) {K : Kernel T.bundle 2} (hK : IsSmoothKernel K)
    (hKc : HasCompactSupport K) (hKP : T.bundle.projectKernel K = K)
    (hKs : reindex (Equiv.swap (0 : Fin 2) 1) K = K)
    (hKd : ∀ x α, T.bundle.wordDegree α ≠ 1 → K x α = 0)
    (hKQ : ∑ i, applyAt 1 T.differential i K = 0) :
    ∃ Ψ : Parametrix G, (∀ t, IsTestKernel t → Ψ.1 t = Φ.1 t + kernelIntegral T.density K t) ∧
      distSupport Ψ.1 ⊆ distSupport Φ.1 ∪ tsupport K ∧
      ∀ t, IsTestKernel t → propagator Ψ t =
        propagator Φ t + (1 / 2 : ℝ) * kernelIntegral T.density (∑ i, applyAt 1 G.op i K) t := by
  have hμ := T.isSmoothPositiveDensity
  have hQ := T.isFieldOperator_transpose
  have hH : IsTestFunctional (Φ.1 + kernelIntegral T.density K) :=
    Φ.2.isDistribution.isTestFunctional.add (isTestFunctional_kernelIntegral hμ hK hKP)
  obtain ⟨hd, hS⟩ := hH.extendTest_spec
  have hval : ∀ t, IsTestKernel t → extendTest (Φ.1 + kernelIntegral T.density K) t =
      Φ.1 t + kernelIntegral T.density K t := fun t ht => hH.extendTest_apply_testKernel ht
  have hsub : distSupport (extendTest (Φ.1 + kernelIntegral T.density K)) ⊆
      distSupport Φ.1 ∪ tsupport K := by
    rw [hS]
    refine distSupport_subset_of_eq_zero ((isClosed_distSupport _).union (isClosed_tsupport K))
      fun t ht hdisj => ?_
    rw [Pi.add_apply, Φ.2.isDistribution.isTestFunctional.apply_of_disjoint ht
      (hdisj.mono_right subset_union_left), zero_add]
    by_contra h
    obtain ⟨x, hx⟩ : ∃ x, x ∈ tsupport t ∧ x ∈ distSupport (kernelIntegral T.density K) := by
      by_contra hne
      exact h ((isTestFunctional_kernelIntegral hμ hK hKP).apply_of_disjoint ht
        (disjoint_left.2 fun x h1 h2 => hne ⟨x, h1, h2⟩))
    exact disjoint_left.1 hdisj hx.1 (.inr (distSupport_kernelIntegral_subset _ _ hx.2))
  have hpar : IsParametrix G (extendTest (Φ.1 + kernelIntegral T.density K)) := by
    refine ⟨hd, fun π t ht => ?_, fun t ht h => ?_, fun j C hC => ?_, fun t ht => ?_, ?_⟩
    · rcases perm_two_eq π with rfl | rfl
      · rw [reindex_one_two]
      · rw [hval _ ht.reindex_two, hval _ ht, Φ.2.isSymmetric _ t ht,
          ← kernelIntegral_reindex hμ hK ht, hKs]
    · rw [hval _ ht, Φ.2.isOfDegree t ht h, zero_add]
      have h0 : ∀ x α, K x α * t x α = 0 := fun x α => by
        by_cases hα : T.bundle.wordDegree α = 1
        · rw [h x α (by omega), mul_zero]
        · rw [hKd x α hα, zero_mul]
      simp [kernelIntegral, h0]
    · refine ((Φ.2.hasProperSupport j C hC).union
        (hKc.inter_right (hC.isClosed.preimage (continuous_apply j)))).of_isClosed_subset
        ((isClosed_distSupport _).inter (hC.isClosed.preimage (continuous_apply j))) ?_
      rintro x ⟨hx, hxC⟩
      exact (hsub hx).imp (fun h => ⟨h, hxC⟩) fun h => ⟨h, hxC⟩
    · show ∑ i, extendTest _ (applyAt 1 (BVTheory.transpose T.density T.differential) i t) = 0
      simp only [hval _ (hQ.isTestKernel_applyAt 1 _ ht), Finset.sum_add_distrib]
      rw [show ∑ i, Φ.1 (applyAt 1 (BVTheory.transpose T.density T.differential) i t) = 0 from
        Φ.2.closed t ht, zero_add, sum_kernelIntegral_applyAt hμ T.isEllipticComplex.isFieldOperator
          (T.isEllipticComplex.isFieldOperator.isTranspose_transpose hμ) 1 hK ht, hKQ,
        kernelIntegral_zero_left]
    · obtain ⟨k, hk, hkt⟩ := Φ.2.exists_smooth
      obtain ⟨hDf, hBf⟩ := G.isFieldOperator_laplacian
      refine ⟨k + applyAt 0 G.laplacian 0 K, hk.add (hDf.isSmoothKernel_applyAt 0 0 hK),
        fun t ht => ?_⟩
      show extendTest _ (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) - _ = _
      have e : Φ.1 (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) -
          diagonalIntegral T.density T.coevaluation t = kernelIntegral T.density k t := hkt t ht
      rw [hval _ (hBf.isTestKernel_applyAt 0 0 ht),
        kernelIntegral_add_left hμ hk (hDf.isSmoothKernel_applyAt 0 0 hK) ht, ← e,
        (hDf.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hDf hBf 0 0 hK ht]
      ring
  refine ⟨⟨_, hpar⟩, hval, hsub, fun t ht => ?_⟩
  show (1 / 2 : ℝ) * ∑ i, extendTest _ (applyAt 1 (BVTheory.transpose T.density G.op) i t) =
    (1 / 2 : ℝ) * ∑ i, Φ.1 (applyAt 1 (BVTheory.transpose T.density G.op) i t) + _
  simp only [hval _ (G.isFieldOperator_transpose.isTestKernel_applyAt 1 _ ht),
    Finset.sum_add_distrib]
  rw [sum_kernelIntegral_applyAt hμ G.isFieldOperator
    (G.isFieldOperator.isTranspose_transpose hμ) 1 hK ht, mul_add]

end FurtherTheory.BV
