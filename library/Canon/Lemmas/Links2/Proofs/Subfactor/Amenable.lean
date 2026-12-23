/-
Amenability of standard λ-lattices in the proofs and officially.
-/
import Canon.Bridge.Proofs.Subfactor.Graph
import Canon.Other.Proofs.Subfactor.LatticeInvariants
import Canon.Lemmas.Links2.Proofs.Subfactor.StandardLattice

/-!
# Amenable standard λ-lattices

A standard λ-lattice is amenable when the squared norm of its principal graph is the inverse of
`λ`.  The proofs have their own standard λ-lattices and principal graphs, and with them their own
amenability; it is the official one.

## Main statements

* `graphNorm_principalGraph_toOther`: the norms of the principal graphs agree.
* `isAmenable_iff`: amenability agrees.
-/

namespace Published2.Links.Subfactor

open StandardLattice (ofOther toOther_ofOther)

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The principal graph of a standard λ-lattice in the sense of the proofs has the norm of the
official principal graph. -/
theorem graphNorm_principalGraph_toOther (L : LambdaLattice 𝔄) (hL : L.IsStandard) :
    (L.toOther hL).principalGraph.graphNorm = L.principalGraph.graphNorm := by
  have h : ∀ k, L.alg 0 k = L.alg 0 (0 + k) := fun k => by rw [Nat.zero_add]
  refine L.graphNorm_principalPart_eq (A := (L.toOther hL).row 0) ((L.toOther hL).rowProj 0)
    (fun k => StarSubalgebra.inclusion (h k).le) ((L.toOther hL).rowIncl 0)
    ((L.toOther hL).isMinimalProjection_one 0) (fun k => ?_) (fun k x hx => rfl) fun k hk => ?_
  · refine ⟨StarSubalgebra.inclusion_injective _, fun x => ⟨⟨x.1, (h k).ge x.2⟩, rfl⟩⟩
  · exact Subtype.ext (congrArg (fun m => L.e (m + 1)) (Nat.zero_add k).symm)

/-- Amenability in the sense of the proofs is the official one, for every official standard
λ-lattice. -/
theorem isAmenable_toOther_iff (L : LambdaLattice 𝔄) (hL : L.IsStandard) :
    (L.toOther hL).IsAmenable ↔ L.IsAmenable := by
  rw [Canon.Subfactor.StandardLambdaLattice.IsAmenable, graphNorm_principalGraph_toOther,
    LambdaLattice.IsAmenable, show (L.toOther hL).lam = L.modulus⁻¹ ^ 2 from rfl, inv_pow, inv_inv]

/-- Amenability of a standard λ-lattice in the sense of the proofs,
`Canon.Subfactor.StandardLambdaLattice.IsAmenable`, is amenability `LambdaLattice.IsAmenable` of the
official standard λ-lattice that it is, for every standard λ-lattice. -/
theorem isAmenable_iff (L : Canon.Subfactor.StandardLambdaLattice) :
    L.IsAmenable ↔ (ofOther L).IsAmenable := by
  rw [← isAmenable_toOther_iff _ (ofOther L).isStandard, toOther_ofOther]

end Published2.Links.Subfactor
