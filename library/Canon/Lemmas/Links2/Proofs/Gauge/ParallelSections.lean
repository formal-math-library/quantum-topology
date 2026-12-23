/-
Parallel sections of the adjoint bundle.
-/
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Published2.GaugeTheory.ZerothCohomology

/-!
# Parallel sections of the adjoint bundle

In the proofs the parallel sections for a connection are the values of the closed forms of degree
zero of the covariant derivative complex.  They are the official parallel sections, the smooth maps
`f` to the Lie algebra with `d_A f = 0`.  The isomorphisms with the cohomology of degree zero are
inverse to each other, and a gauge transformation acts on both by the same conjugation.

## Main results

* `Published2.Links.Gauge.parallelFunctions_eq`: the spaces of parallel sections.
* `Published2.Links.Gauge.twistedCohomologyZeroEquiv_eq`: the isomorphisms with the cohomology.
* `Published2.Links.Gauge.parallelFunctionsEquiv_eq`: the conjugation by a gauge transformation.
-/

open Gauge Published2.GaugeTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- **Parallel sections.** For every connection the space of parallel sections of the proofs is the
official one. -/
theorem parallelFunctions_eq (A : Connection I M G) : A.parallelFunctions = parallelSections A := by
  ext f
  rw [A.mem_parallelFunctions_iff]
  refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun x v => ?_⟩, fun h => ⟨h.1.1, h.1.2, fun x v => ?_⟩⟩
  · show NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) + _ = 0
    rw [h.2.2 x v]
    abel
  · exact (eq_neg_of_add_eq_zero_left (h.2 x v)).trans (neg_sub _ _)

/-- **Cohomology of degree zero.** The isomorphism of the proofs from the cohomology of degree zero
to the parallel sections is the inverse of the official isomorphism. -/
theorem twistedCohomologyZeroEquiv_eq (A : Connection I M G) :
    A.twistedCohomologyZeroEquiv.trans (.ofEq _ _ (parallelFunctions_eq A)) =
      (parallelSectionsEquivCohomology A).symm := by
  refine LinearEquiv.ext fun c => ?_
  obtain ⟨f, rfl⟩ := (parallelSectionsEquivCohomology A).surjective c
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- **Conjugation.** A gauge transformation `h` which carries `A` to `A'` acts on the parallel
sections in the proofs as it does officially, by `f ↦ h⁻¹ f h`. -/
theorem parallelFunctionsEquiv_eq [CompleteSpace 𝔸] (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G)
    (h : GaugeTransformation I M G) {A A' : Connection I M G} (hc : h.Carries A A') :
    (h.parallelFunctionsEquiv hG hc).trans (.ofEq _ _ (parallelFunctions_eq A')) =
      (LinearEquiv.ofEq _ _ (parallelFunctions_eq A)).trans (conjParallelSections h hc) :=
  rfl

end Published2.Links.Gauge

end
