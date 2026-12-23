/-
The extension of diffeomorphisms over the discs of a capping.
-/
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Lemmas.Links2.Proofs.QuantumRep.Capping

/-!
# Diffeomorphisms of a capped surface

The diffeomorphisms of a compact surface that preserve the orientation and fix the boundary extend
over the discs of a capping.  The proofs collect the extensions in a homomorphism of groups, the
restriction of the official extension by the identity to these diffeomorphisms.

## Main results

* `Published2.Links.QuantumRep.extendDiffeoHom_eq`: the two homomorphisms agree.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.QuantumRep

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X] {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The diffeomorphisms fixing the boundary fix the frontier. -/
theorem diffeoGroup_le_fixing (c : QuantumRep.Capping S X n) :
    Surface.diffeoGroup o (∅ : Set S) ≤ Homeomorph.fixing (c.map ⁻¹' frontier (range c.map)) := by
  rw [preimage_frontier]
  exact QuantumRep.Capping.diffeoGroup_le_fixing

/-- **The extension of diffeomorphisms** of the proofs is the official extension by the identity,
restricted to the diffeomorphisms that preserve the orientation and fix the boundary. -/
theorem extendDiffeoHom_eq (c : QuantumRep.Capping S X n) :
    c.extendDiffeoHom o = (Subsurface.extendHomeomorph c.isClosedEmbedding_map).comp
      (Subgroup.inclusion (diffeoGroup_le_fixing c)) :=
  rfl

end Published2.Links.QuantumRep
