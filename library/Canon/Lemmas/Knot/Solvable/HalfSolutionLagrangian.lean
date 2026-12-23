/-
Half-solutions are the bordisms of the source with a Lagrangian and duals.
-/
import Canon.Lemmas.Knot.Solvable.DualLagrangians
import Canon.Lemmas.Knot.Solvable.HalfSolutionLink

/-!
# Half-solutions contain a Lagrangian with duals

Cochran, Orr and Teichner call a closed 3-manifold `(0.5)`-solvable if it bounds an `H₁`-bordism
that contains a `(1)`-Lagrangian with `(0)`-duals.  For a connected 3-manifold with infinite cyclic
first homology, such as the zero surgery on a knot, these bordisms are the `(0.5)`-solutions.

## Main results

* `MixedLemmas.isHalfSolution_iff_exists_lagrangian`: the comparison.
-/

open AlgebraicTopology CategoryTheory TopManifold

namespace MixedLemmas

/-- **Half-solutions are those of the source.**  Let `M` be connected with `H₁(M; ℤ)` infinite
cyclic, as the zero surgery on a knot.  Then `i : M → W` is a `(0.5)`-solution exactly when `W` is
an `H₁`-bordism with boundary `M` that contains a `(1)`-Lagrangian with `(0)`-duals. -/
theorem isHalfSolution_iff_exists_lagrangian {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ConnectedSpace M] {i : C(M, W)}
    (hM : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) ≃+ ℤ)) :
    IsHalfSolution i ↔ ∃ h : IsH1Bordism i, HasLagrangianWithDuals 1 0 h := by
  rw [isHalfSolution_iff]
  constructor
  · rintro ⟨h, hL, -⟩
    exact ⟨h, (Supplements.hasLagrangianWithDuals_iff zero_le_one h).2 hL⟩
  · rintro ⟨h, hL⟩
    refine ⟨h, (Supplements.hasLagrangianWithDuals_iff zero_le_one h).1 hL, hM.map fun e => ?_⟩
    exact (AddEquiv.ofBijective _ h.2.2.2.2).symm.trans e

end MixedLemmas
