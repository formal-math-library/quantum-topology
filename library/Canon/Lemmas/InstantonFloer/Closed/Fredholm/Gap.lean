/-
An injective extended Hessian has no eigenvalue on the imaginary axis.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FlowLineRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GapFamily

/-!
# The gap of an injective Hessian

## Main result

* `FarTopology.InstantonClosed.Cylinder.exists_hasGap_hessian`: **the gap**, as it is asked at the
  ends of a cylinder.
-/

open Module UniformSpace InstantonFloer.Closed
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} [CompactSpace M] [T2Space M]
  {A₀ : Form M} (hA₀ : IsConnection A₀)

/-- An injective Hessian has no imaginary eigenvalue. -/
theorem exists_hasGap_hessian (P : PerturbationFamily e) (π : P.Element) {c : Form M}
    (hc : IsConnection c) (hinj : Function.Injective (hessianEnd P π hc)) :
    ∃ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hc u : PairFields e) :
        Completion (PairFields e))) ∧ HasGap (extendedHessianEnd hA₀) 0 Bc := by
  obtain ⟨Bc, hBc, -, ι, b, ev, lam, hb, hev, hne, -⟩ := exists_endBasis_hessian P π hA₀ hc hinj
  have hs : (extendedHessianEnd hA₀ - hessianEnd P π hc : End ℝ (PairFields e)).IsSymmetric :=
    (isSymmetric_extendedHessianEnd hA₀).sub
      ((isSymmetric_extendedHessianEnd hc).add (isSymmetric_gradientDerivEnd P π hc))
  refine ⟨Bc, hBc, hasGap_of_inner_eq hBc hs fun m τ x y hm h => ?_⟩
  obtain rfl : m = 0 := abs_nonpos_iff.1 hm
  have h1 (k : ι) : ⟪x, b k⟫ = 0 ∧ ⟪y, b k⟫ = 0 := by
    have h2 : (((-extendedHessianEnd hA₀ + (extendedHessianEnd hA₀ - hessianEnd P π hc) :
        End ℝ (PairFields e)) (ev k) : PairFields e) : Completion (PairFields e)) =
          lam k • b k := by
      rw [← hev k, ← hb k, toCompletion_apply, hBc, LinearMap.add_apply, Completion.coe_add]
      rw [LinearMap.neg_apply, LinearMap.neg_apply, Completion.coe_neg]
      rfl
    obtain ⟨h3, h4⟩ := h (ev k)
    rw [h2, inner_smul_right, ← toCompletion_apply, hb] at h3 h4
    have h5 : (lam k ^ 2 + τ ^ 2) * ⟪x, b k⟫ = 0 := by linear_combination lam k * h3 - τ * h4
    have h6 : (lam k ^ 2 + τ ^ 2) * ⟪y, b k⟫ = 0 := by linear_combination lam k * h4 + τ * h3
    have h7 : lam k ^ 2 + τ ^ 2 ≠ 0 := by
      have := hne k
      positivity
    exact ⟨(mul_eq_zero.1 h5).resolve_left h7, (mul_eq_zero.1 h6).resolve_left h7⟩
  have h2 (z : Completion (PairFields e)) (hz : ∀ k, ⟪z, b k⟫ = 0) : z = 0 :=
    (map_eq_zero_iff _ b.repr.injective).1 (lp.ext (funext fun k =>
      (b.repr_apply_apply z k).trans ((real_inner_comm _ _).trans (hz k))))
  exact ⟨h2 x fun k => (h1 k).1, h2 y fun k => (h1 k).2⟩

end FarTopology.InstantonClosed.Cylinder
