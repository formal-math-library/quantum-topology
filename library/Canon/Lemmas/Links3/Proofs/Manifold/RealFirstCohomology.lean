/-
Pull-back on first real cohomology.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology

/-!
# First real cohomology and its pull-backs

The proofs on surfaces and 3-manifolds take the first real cohomology of a space to be the
homomorphisms from its first homology to `ℝ`, with pull-back by composition. Officially it is made
of singular cocycles modulo coboundaries. Evaluation of cocycles on cycles identifies the two, and
the pull-backs correspond.

## Main results

* `Published3.Links.exists_realFirstCohomology_equiv`: the identification and the pull-backs.
-/

open AlgebraicTopology

namespace Published3.Links

/-- **First real cohomology and its pull-backs.** For every space, evaluation of singular cocycles
on cycles is a linear isomorphism from the official first real cohomology to that of the proofs.
Under these isomorphisms the pull-back along a continuous map in the proofs is the official one. -/
theorem exists_realFirstCohomology_equiv :
    ∃ e : ∀ (X : Type) [TopologicalSpace X],
        singularCohomologyB ℝ X ℝ 1 ≃ₗ[ℝ] Canon.RealFirstCohomology X,
      (∀ (X : Type) [TopologicalSpace X] (φ : singularCocyclesB ℝ X ℝ 1)
        (z : Canon.singularCycles X 0), e X (Submodule.Quotient.mk φ) (Canon.cycleClass X 0 z) =
          Canon.evalChain (otherCochain φ.1) z.1) ∧
      ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
        (c : singularCohomologyB ℝ Y ℝ 1),
        Canon.RealFirstCohomology.map f (e Y c) = e X (singularCohomologyB.map ℝ ℝ 1 f c) :=
  ⟨fun X _ => otherRealCohomologyEquiv X, fun _ _ => cocycleHom_cycleClass, fun _ _ _ _ f c =>
    (otherRealCohomologyEquiv_map f c).symm⟩

end Published3.Links
