import Canon.Lemmas.Links2.LocalCoefficients.AcyclicSubspace
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GermLocal

/-!
# Acyclic pairs for a system of rank one

For a system of units on the singular edges of a space, the proofs call two subsets `V` and `S`
relatively acyclic when the twisted chains that lie in `V`, modulo those that lie in `S`, have no
homology. This says that the pair of the subspace `V` and its part in `S` is acyclic for the system
of local coefficients of rank one.

## Main results

* `Published2.Links.LocalCoefficients.isRelAcyclic_iff`: the two notions agree.
-/

open Canon

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- **Acyclic pairs.** For every system `θ` of units on the singular edges of a space and all
subsets `V` and `S`, the chains of `V` modulo those of `S` are acyclic, `EdgeTwist.IsRelAcyclic`,
exactly when the relative homology of the subspace `V` and its part in `S` vanishes, with
coefficients in the restriction to `V` of the system of rank one. -/
theorem isRelAcyclic_iff (θ : EdgeTwist X R) (V S : Set X) :
    θ.IsRelAcyclic V S ↔
      IsAcyclicPair (pullback (inclusion V) (ofUnits (edgeTwistEquiv θ))) ((↑) ⁻¹' S) := by
  have hmem (A : Set X) (n : ℕ) (c : TwistedChains X R n) : c ∈ twistedWithin R A n ↔
      chainEquiv θ n c ∈ chainsIn (ofUnits (edgeTwistEquiv θ)) A n := by
    rw [← chainsIn_comap_chainEquiv θ A n]
    rfl
  have h : θ.IsRelAcyclic V S ↔ (∀ c ∈ twistedWithin R V 0, ∃ w ∈ twistedWithin R V 1,
      c - θ.boundary 0 w ∈ twistedWithin R S 0) ∧
        ∀ k, ∀ c ∈ twistedWithin R V (k + 1), θ.boundary k c ∈ twistedWithin R S k →
          ∃ w ∈ twistedWithin R V (k + 2), c - θ.boundary (k + 1) w ∈ twistedWithin R S (k + 1) :=
    ⟨fun h => ⟨h.zero, h.succ⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h, isAcyclicPair_inclusion_iff]
  simp only [hmem, map_sub, chainEquiv_boundary, (chainEquiv θ _).surjective.forall,
    (chainEquiv θ _).surjective.exists]

end Published2.Links.LocalCoefficients
