import Canon.Lemmas.DouglasReutter.Moves.ThreeThree
import Canon.Lemmas.DouglasReutter.Pentagon.LongSideFactorisation
import Canon.Lemmas.Links2.Proofs.DouglasReutter.MoveIdentity
import Canon.Lemmas.Links2.Proofs.DouglasReutter.OneFiveIdentity

/-!
# The identities of the bistellar moves

The proof that the state sum of Douglas and Reutter is an invariant has an identity between 10j
symbols for each type of bistellar move, with arbitrary simple labels on the common boundary of the
two halves and arbitrary complete families of representatives inside.  Officially the identity of a
move is `Published2.DouglasReutter.IsMoveInvariant`: the two halves have the same state sum with
boundary.  Each identity of the proof implies the official one for the vertices at which the facets
are exchanged.  Conversely, the identities of the first two moves are theorems, and for the third
move, which needs a spherical structure, the official identity gives the one of the proof.

## Main results

* `Published2.Links.BistellarMove.identityThreeThree_iff`: the move of three 4-simplices for three.
* `Published2.Links.BistellarMove.identityTwoFour_iff`: the move of two 4-simplices for four.
* `Published2.Links.BistellarMove.identityOneFive_iff`: the move of one 4-simplex for five.
-/

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter DouglasReutter.Locality
open DouglasReutter.Moves (IdentityThreeThree IdentityTwoFour IdentityOneFive)
open Published2.DouglasReutter (IsMoveInvariant)

universe w' w v u

namespace Published2.Links.BistellarMove

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  [CharZero k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- **The (3,3) move**: the identity of the proof is the official one for the facets opposite to the
vertices `0`, `2` and `4`.  Both hold in every pivotal prefusion 2-category. -/
theorem identityThreeThree_iff : IdentityThreeThree h S ↔ IsMoveInvariant h S {0, 2, 4} :=
  ⟨fun H => (LocalStateSum.isLocalIdentity_compl_iff h S {0, 2, 4}).1
    (isLocalIdentity_of_identityThreeThree h S H), fun _ => Moves.identityThreeThree h S⟩

/-- **The (2,4) move**: the identity of the proof is the official one for the facets opposite to the
vertices `2` and `4`.  Both hold in every pivotal prefusion 2-category. -/
theorem identityTwoFour_iff : IdentityTwoFour h S ↔ IsMoveInvariant h S {2, 4} :=
  ⟨fun H => (LocalStateSum.isLocalIdentity_compl_iff h S {2, 4}).1
    (isLocalIdentity_of_identityTwoFour h S H),
    fun _ => Moves.identityTwoFour_of h S (Moves.identityThreeThree h S) (Moves.isCancelling h S)⟩

/-- **The (1,5) move**: in every pivotal prefusion 2-category the identity of the proof holds
exactly if the official one does for the facet opposite to the vertex `4`. -/
theorem identityOneFive_iff : IdentityOneFive h S ↔ IsMoveInvariant h S {4} :=
  ⟨fun H => (LocalStateSum.isLocalIdentity_compl_iff h S {4}).1
    (isLocalIdentity_of_identityOneFive h S H), fun H => identityOneFive_of_isLocalIdentity h S
      ((LocalStateSum.isLocalIdentity_compl_iff h S {4}).2 H)⟩

end Published2.Links.BistellarMove
