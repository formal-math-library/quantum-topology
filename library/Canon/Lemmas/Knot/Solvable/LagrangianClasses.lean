/-
The classes of a Lagrangian with duals.
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Lemmas.Knot.Solvable.DualClasses

/-!
# The classes of a Lagrangian with duals

A Lagrangian with duals consists of dual classes, and the second homology of a 4-manifold that has
dual classes has finite rank.

## Main results

* `Supplements.hasDualClasses_of_hasLagrangianWithDuals`: the dual classes.
* `Supplements.HasDualClasses.rank_lt_aleph0`: the finite rank.
-/

open AlgebraicTopology CategoryTheory TopManifold

namespace Supplements

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)} {a b : ℕ}

/-- A Lagrangian with duals consists of dual classes. -/
theorem hasDualClasses_of_hasLagrangianWithDuals {h : IsH1Bordism i}
    (hL : HasLagrangianWithDuals a b h) : HasDualClasses a b W := by
  obtain ⟨E', E, _, _, r, q, e, o', o, -, -, -, -, k, l, d, -, hll, -, -, -, -, -, hld, hk⟩ := hL
  exact ⟨E', E, _, _, r, q, e, o', o, k, l, d, hll, hld, hk⟩

/-- A 4-manifold that has dual classes has second homology of finite rank. -/
theorem HasDualClasses.rank_lt_aleph0 (h : HasDualClasses a b W) :
    Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) < Cardinal.aleph0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, k, -, -, -, -, h⟩ := h
  rw [h]
  exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2 * k)

end Supplements
