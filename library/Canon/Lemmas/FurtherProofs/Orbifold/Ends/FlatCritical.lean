/-
Without a perturbation the critical connections over an orbifold of dimension three are flat.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum

/-!
# Critical connections without perturbation

The critical points of the Chern-Simons function on the connections over an orbifold of dimension
three are the flat connections.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsCritical.curvature_eq_zero`
-/

open scoped Manifold Quaternion

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **Critical connections** without a perturbation are flat. -/
theorem SliceTerm.IsCritical.curvature_eq_zero {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (0 : SliceTerm F).IsCritical a) (i j : Fin 3) (x : N) : F.curvature a i j x = 0 := by
  have h1 (i : Fin 3) : F.curvature a (i + 1) (i + 2) x = 0 := (add_zero _).symm.trans (ha.2 i x)
  have h2 : ∀ i j : Fin 3, i = j ∨ (∃ k, k + 1 = i ∧ k + 2 = j) ∨ ∃ k, k + 1 = j ∧ k + 2 = i := by
    decide
  obtain rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ := h2 i j
  · have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact self_eq_neg.1 (F.curvature_swap a i i x)
  · exact h1 k
  · rw [F.curvature_swap, h1, neg_zero]

end FurtherProofs.Orbifold
