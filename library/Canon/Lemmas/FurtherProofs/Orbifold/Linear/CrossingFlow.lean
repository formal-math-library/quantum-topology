/-
The spectral flow across a degenerate operator over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.PerturbedFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CrossingFlow

/-!
# The flow across a degenerate operator

Let `D` be a symmetric operator on the smooth sections over a closed orbifold, and let `P` be a
bounded symmetric operator without negative values.  If the operators `D + c P` are onto for all
numbers `c` from `-1` to `1` but zero, then only the kernel of `D` passes zero on the way from
`D - P` to `D + P`: the spectral flow is the dimension of the kernel.

If an involution of the smooth sections exchanges two operators, then the spectral flow from one to
the other is zero.

## Main results

* `FurtherProofs.Orbifold.IsSliceFlow.eq_finrank_ker`: the flow across a degenerate operator.
* `FurtherProofs.Orbifold.IsSliceFlow.eq_zero_of_involutive`: the flow between two operators which
  an involution exchanges.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory Module
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V} {m : ℤ}

/-- **The flow across a degenerate operator** `D` is the dimension of its kernel. -/
theorem IsSliceFlow.eq_finrank_ker {D P : Module.End ℝ (SmoothSection F)}
    (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD : SpectralFlow.SolvableOperator D)
    (hDs : D.IsSymmetric) (hPs : P.IsSymmetric) {C : ℝ} (hC : ∀ u, ‖P u‖ ≤ C * ‖u‖)
    (hP : ∀ u, 0 ≤ ⟪P u, u⟫)
    (hs : ∀ c ∈ Icc (-1 : ℝ) 1, c ≠ 0 → Function.Surjective (D + c • P))
    (h : IsSliceFlow β (D - P) (D + P) m) : m = Module.finrank ℝ (LinearMap.ker D) := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  obtain ⟨L, hL⟩ := hK.exists_of_norm_sub_le hβ (D' := D) (C := C) fun v => by simpa using hC v
  have hF := hβ.compactResolvent_zero hβ' hβs
  have hLs := hL.mem_symmOps hF hDs
  let t := SmoothSection.toLp F
  have ht : DenseRange t := SmoothSection.denseRange_toLp
  have h1 (u) : (K' - L) (t u) = t (P u) := by
    have h2 := congrArg₂ (· - ·) (hK'.perturbed_jet u) (hL.perturbed_jet u)
    simpa [perturbed_apply, SmoothSection.jetValue_jet, t] using h2
  have h2 (u) : (L - K) (t u) = t (P u) := by
    have h2 := congrArg₂ (· - ·) (hL.perturbed_jet u) (hK.perturbed_jet u)
    simpa [perturbed_apply, SmoothSection.jetValue_jet, t] using h2
  have h3 : L - K = K' - L := DFunLike.coe_injective <| ht.equalizer (L - K).continuous
    (K' - L).continuous <| funext fun u => (h2 u).trans (h1 u).symm
  set Q := K' - L
  have hQ : Q ∈ symmOps _ := fun v w => by
    simp only [Q, _root_.sub_apply, inner_sub_left, inner_sub_right, hLs v w,
      hK'.mem_symmOps hF (hDs.add hPs) v w]
  have hA := compactResolvent_perturbed hF hLs
  rw [show K = L + -Q by rw [← h3]; abel, show K' = L + Q from (add_sub_cancel _ _).symm,
    ← PropertyP.boundedFlow_perturbed_eq, PropertyP.boundedFlow_neg_eq_finrank_ker hA hQ]
  · exact congrArg _ (PropertyP.finrank_ker_of_solvableOperator hA hD t ht
      SmoothSection.jetValue_jet hL.perturbed_jet)
  · intro v
    refine ht.induction_on (p := fun v => 0 ≤ ⟪Q v, v⟫) v (isClosed_le continuous_const
      (by fun_prop)) fun u => ?_
    rw [h1, t.inner_map_map]
    exact hP u
  · intro c hc hc0
    refine MonopoleKnot.injective_of_denseRange t ht (hs c hc hc0)
      (compactResolvent_perturbed hA (smul_mem_symmOps hQ c)) (J := fun u => u.jet) fun u => ?_
    rw [perturbed_apply, hL.perturbed_jet, SmoothSection.jetValue_jet, _root_.smul_apply]
    exact (congrArg (t (D u) + c • ·) (h1 u)).trans (by simp)

/-- **An involution which exchanges two operators**: the flow between them is zero. -/
theorem IsSliceFlow.eq_zero_of_involutive {D D' : Module.End ℝ (SmoothSection F)}
    (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (h : IsSliceFlow β D D' m) (U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F)
    (hUU : ∀ u, U (U u) = u) (hU : ∀ u, U (D u) = D' (U u)) : m = 0 := by
  obtain ⟨K, K', hK, hK', -⟩ := id h
  have h1 := h.map hβ hβ' hβs hD' hD' hD hK' hK U hU fun u => by
    rw [← hUU (D (U u)), hU, hUU]
  have h2 := (h.add hβ hβ' hβs hD hD' hD h1).unique (h.add hβ hβ' hβs hD hD' hD
    (h.symm hβ hβ' hβs hD hD'))
  linarith

end FurtherProofs.Orbifold
