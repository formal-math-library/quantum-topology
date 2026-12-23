/-
The free pieces of the first part of a union have known stabilisers and finitely many orbits.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.TamePieces

/-!
# The free pieces of the first part of a union are tame

If a union has finitely many pieces, whose values generate their stabilisers, then the free pieces
of its first part have finitely many orbits under the fundamental group of this part, and their
values generate their stabilisers.

## Main results

* `UniversalPairing.UnionMarks.isTame_freePieces`
-/

open Function BordismB

namespace UniversalPairing.UnionMarks

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S} {C : Type}
  {M : ConnectedComponents S.carrier → Type} {J : Type} {s t : J → ConnectedComponents S.carrier}
  {V : GroupPoints C} {W : ∀ x, BasedMarks (A x) C M s t} {O Q : Type} {U : UnionMarks V W}
  {L : GroupPieces V O Q} {x y a b X i j}

/-- **The free pieces of the first part of a union are tame.** -/
theorem isTame_freePieces (hmark : ∀ {x X i} (hi : IsPart A x (X := X) i), Injective (U.mark hi))
    {h : (A x).IsUnionAlong (A y) a b X i j} (T : U.LiveTree h)
    (hinj : Injective (FundamentalGroup.map (unionLeft h) (W x).base))
    [Finite (L.SpacePiece X.carrier)] {K : Set Q} (hL : L.IsGenerated K) :
    (U.freePieces L h).IsTame K := by
  have key : U.IsPieceExchange L (isPart_left h) (isPart_left h) Eq :=
    { exists_partner := fun _ => ⟨_, rfl⟩
      eq := fun h h' => h.symm.trans h'
      op_eq := fun h o w hw => h ▸ hw
      val_eq := fun h q v hv => h ▸ hv
      map_conj := fun h g => h ▸ rfl
      exists_conj := fun h h' g hg => ⟨g, h ▸ h' ▸ hg⟩ }
  have key' : U.IsPieceExchange L (isPart_left h) (isPart_left h) (flip Eq) := by
    rwa [show flip (Eq (α := L.Pt _)) = Eq from funext₂ fun _ _ => propext eq_comm]
  refine (isInclusion hmark T hinj key key').isTame (fun p r e => ?_) hinj hL
  have e' : p.1.1 = r.1.1 := (inclusion_rel key' p).symm.trans (e.trans (inclusion_rel key' r))
  refine Subtype.ext (Prod.ext e' (Prod.ext (funext fun o => hmark (isPart_left h) ?_)
    (funext fun q => hinj ?_)))
  · rw [← p.2.1, ← r.2.1, e']
  · rw [← p.2.2.1, ← r.2.2.1, e']

end UniversalPairing.UnionMarks
