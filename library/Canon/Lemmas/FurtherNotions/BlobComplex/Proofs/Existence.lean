/-
The chains on homeomorphisms act on the blob complexes.
-/
import Canon.BlobComplex.Action.Proofs
import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Canon.FurtherNotions.BlobComplex.HomeoActions

/-!
# Existence of the action of the chains on homeomorphisms

## Main results

* `FurtherNotions.BlobComplex.exists_homeoAction`: an action as in `FurtherNotions.BlobComplex.ActsThrough`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open ChainFactorization PLBlob StatementNotions.ChainPairing

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

/-- The chains on homeomorphisms **act** on the blob complexes, coherently associative, and a single
homeomorphism carries the diagrams along. -/
theorem exists_homeoAction {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : LocalRelations S K) (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)) :
    ∃ e : homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C,
      IsCoherentAction (A := .mk (homeoChains K X X 1)) e ∧
        ExtendsHomeoAction U e := by
  obtain ⟨e, h1, -, -, h4⟩ := exists_homeoChains_action_proved U
  exact ⟨e X C, h4 X C, extendsHomeoAction_iff.2 fun f =>
    (unit_left_iff _ _ _).2 fun {m} b => h1 X C f m b⟩

end FurtherNotions.BlobComplex

end
