/-
The ends of the linearised operator of a constant path of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrderZero
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel

/-!
# Gaps of weights at a constant connection

At a connection the end `v' - L v = f` of the perturbed Hessian `L`, written with the extended
Hessian as the operator and the derivative of the gradient as the term of order zero, has gaps of
weights on both sides of zero, also where `L` has a kernel, and one around zero where `L` is
injective.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isEndGap_constant`: the gaps beside zero.
* `FarTopology.InstantonClosed.Cylinder.exists_isEndGap_of_injective`: the gap around zero.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {A : Form M} (hA : IsConnection A)

/-- The operator and the term of order zero of the end have an eigenbasis, of the negatives of the
eigenvalues of the perturbed Hessian. -/
theorem exists_endEigenBasis :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (PairFields e))) (ev : ι → PairFields e)
      (lam : ι → ℝ), (∀ k, toCompletion (ev k) = b k) ∧
        (∀ k, hessianEnd P π hA (ev k) = (-lam k) • ev k) ∧
        (∀ k, (-(toCompletion ∘ₗ extendedHessianEnd hA)) (ev k) +
          (-(isJetBounded_gradientDerivEnd P π hA).extension) (b k) = lam k • b k) ∧
        (∀ φ ψ : PairFields e, ⟪(-(toCompletion ∘ₗ extendedHessianEnd hA)) φ, toCompletion ψ⟫ =
          ⟪toCompletion φ, (-(toCompletion ∘ₗ extendedHessianEnd hA)) ψ⟫) ∧
        (∀ x y : Completion (PairFields e),
          ⟪(-(isJetBounded_gradientDerivEnd P π hA).extension) x, y⟫ =
            ⟪x, (-(isJetBounded_gradientDerivEnd P π hA).extension) y⟫) ∧
        ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ :=
    exists_eigenBasis (solvableOperator_hessianEnd P π hA).toRegularOperator
  refine ⟨ι, b, ev, fun k => -lam k, hb, fun k => by simp [heig], fun k => ?_, fun φ ψ => ?_,
    fun x y => ?_, fun N => by simpa using hfin N⟩
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, neg_apply, ← hb,
      IsJetBounded.extension_coe]
    rw [← neg_add, ← Completion.coe_add, ← LinearMap.add_apply, neg_smul, ← Completion.coe_smul,
      ← heig]
    rfl
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hA φ ψ]
  · simp only [neg_apply, inner_neg_left, inner_neg_right,
      (isJetBounded_gradientDerivEnd P π hA).inner_extension
        (isSymmetric_gradientDerivEnd P π hA) x y]

/-- **Gaps beside zero.**  Every small `γ > 0` gives a gap `γ` around `γ` and one around `-γ`. -/
theorem exists_isEndGap_constant :
    ∃ γ₀ > 0, ∀ γ ∈ Ioc (0 : ℝ) γ₀,
      IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA))
          (-(isJetBounded_gradientDerivEnd P π hA).extension -
            γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ ∧
        IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA))
          (-(isJetBounded_gradientDerivEnd P π hA).extension +
            γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ := by
  obtain ⟨ι, b, ev, lam, hb, -, hAe, hsymm, hB, hfin⟩ := exists_endEigenBasis P π hA
  obtain ⟨γ₀, hγ₀, hgap⟩ := exists_gap_beside_zero hfin
  refine ⟨γ₀, hγ₀, fun γ hγ => ?_⟩
  have h : ∀ k, γ ≤ |lam k - γ| ∧ γ ≤ |lam k - -γ| := fun k => by
    obtain ⟨h1, h2⟩ := hgap k
    obtain ⟨hγ1, hγ2⟩ := hγ
    constructor <;> rw [le_abs] at h1 h2 ⊢ <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      first | (left; linarith) | (right; linarith)
  refine ⟨isEndGap_of_eigenbasis hb hAe hsymm hB hfin hγ.1 γ fun k => (h k).1, ?_⟩
  have h' := isEndGap_of_eigenbasis hb hAe hsymm hB hfin hγ.1 (-γ) fun k => (h k).2
  simpa only [neg_smul, sub_neg_eq_add] using h'

/-- **The gap around zero** where the perturbed Hessian is injective. -/
theorem exists_isEndGap_of_injective (hinj : Function.Injective (hessianEnd P π hA)) :
    ∃ μ > 0, IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA))
      (-(isJetBounded_gradientDerivEnd P π hA).extension) μ := by
  obtain ⟨ι, b, ev, lam, hb, heig, hAe, hsymm, hB, hfin⟩ := exists_endEigenBasis P π hA
  obtain ⟨μ, hμ, hgap⟩ := exists_gap (lam := lam) (fun k h0 => b.orthonormal.ne_zero k (by
    rw [← hb, show ev k = 0 from hinj (by rw [heig, h0, neg_zero, zero_smul, map_zero]), map_zero]))
    hfin
  refine ⟨μ, hμ, ?_⟩
  simpa using isEndGap_of_eigenbasis hb hAe hsymm hB hfin hμ 0 fun k => by simpa using hgap k

end FarTopology.InstantonClosed.Cylinder
