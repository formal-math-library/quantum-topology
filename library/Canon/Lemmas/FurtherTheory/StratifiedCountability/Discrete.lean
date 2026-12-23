/-
Disks are second countable.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical
import Canon.Lemmas.FurtherTheory.ConicalFamilies.Generated

/-!
# Countability of disks

A finite disjoint union of basics is second countable, and no sequence of second countable open
subsets covers a space that is not.

## Main results

* `FurtherTheory.StratifiedCountability.secondCountableTopology_of_isDisk`
* `FurtherTheory.StratifiedCountability.iUnion_ne_univ`
-/

open Set Topology TopologicalSpace

noncomputable section

namespace FurtherTheory.StratifiedCountability

/-- A `B`-manifold that is a finite disjoint union of basics has a second countable topology;
nothing is assumed on the manifold. -/
theorem secondCountableTopology_of_isDisk {B : CategoryOfBasics} {M : BManifold B}
    (hM : M ∈ BManifold.IsDisk B) : SecondCountableTopology M.space.carrier := by
  obtain ⟨ι, hι, U, f, hU, -, hcov⟩ := hM
  have he : ∀ i, IsOpenEmbedding (f i).1 := fun i => ⟨(f i).2.1.2.1, (f i).2.2.isOpen_range⟩
  have : ∀ i, SecondCountableTopology (range (f i).1) := fun i => by
    have : SecondCountableTopology (U i).toSpace.carrier :=
      (hU i).secondCountableTopology
    exact (he i).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact @secondCountableTopology_of_countable_cover _ _ ι _ _ this
    (fun i => (he i).isOpen_range) hcov

/-- No sequence of second countable open subsets covers a space that is not second countable. -/
theorem iUnion_ne_univ {X : Type*} [TopologicalSpace X] (hX : ¬ SecondCountableTopology X)
    (U : ℕ → Set X) (ho : ∀ k, IsOpen (U k)) (h : ∀ k, SecondCountableTopology (U k)) :
    ⋃ k, U k ≠ univ :=
  fun hU => hX (secondCountableTopology_of_countable_cover ho hU)

end FurtherTheory.StratifiedCountability
