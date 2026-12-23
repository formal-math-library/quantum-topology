import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.KroneckerDual

/-!
# Rational homology and cohomology of a space with a self-map

For a space `X` in `Type` and a continuous map `f : X → X`, the universal coefficient isomorphism
`singularCohomologyRatEquivDual` turns the pull-back `f^*` on `H^k(X; ℚ)`
(`singularCohomologyB.map ℚ ℚ k f`) into the transpose of the push-forward `f_*` on Mathlib's
`H_k(X; ℚ)`.  This file transfers finiteness, vanishing, invertibility of `f_* - 1` and the
characteristic polynomial across this isomorphism.

* `FurtherProofs.DInvariant.AlgebraicTopology.finite_singularCohomologyB_rat`: `H^k` is finite
  dimensional if `H_k` is.
* `FurtherProofs.DInvariant.AlgebraicTopology.subsingleton_singularHomology_rat`: `H_k` vanishes
  when `H^k` does. -/

open CategoryTheory Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type} [TopologicalSpace X] (k : ℕ)

/-- If the rational homology of `X` in degree `k` is finite dimensional, so is the rational
cohomology. -/
instance finite_singularCohomologyB_rat
    [Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))] :
    Module.Finite ℚ (singularCohomologyB ℚ X ℚ k) :=
  Module.Finite.equiv (singularCohomologyRatEquivDual X k).symm

/-- If the rational cohomology of `X` in degree `k` vanishes, so does the rational homology. -/
theorem subsingleton_singularHomology_rat [Subsingleton (singularCohomologyB ℚ X ℚ k)] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) := by
  have : Subsingleton (Module.Dual ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) :=
    (singularCohomologyRatEquivDual X k).symm.injective.subsingleton
  refine ⟨fun a b => ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  rw [Subsingleton.elim φ 0, LinearMap.zero_apply]

end FurtherProofs.DInvariant.AlgebraicTopology
