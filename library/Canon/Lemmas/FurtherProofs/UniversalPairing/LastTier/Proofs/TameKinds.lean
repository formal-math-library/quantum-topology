/-
The free pieces of all kinds have known stabilisers and finitely many orbits.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.KindPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SolidExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.TameFreePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.TamePieces

/-!
# The free pieces of all kinds are tame

The exceptional fibres inside a part are exceptional fibres of every union.  So they have finitely
many orbits under the fundamental group of the part, and each of them generates its stabiliser.  The
same holds for the free pieces of the other kinds, also with types.

## Main results

* `UniversalPairing.isTame_innerFibres`: the exceptional fibres inside a part.
* `UniversalPairing.UnionMarks.isTame_typedPieces`: the free pieces of all kinds.
-/

open BordismB Function MulAction FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {J : Type} {s t : J → ConnectedComponents S.carrier}
  {outer : ∀ x, J → FundamentalGroup (A x).carrier (a x)}
  {U : UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer)}

/-- **The exceptional fibres inside a part are tame**, if they are pieces of a union with finitely
many exceptional fibres. -/
theorem isTame_innerFibres {x : Bool} {X : ClosedOrientedManifold 3}
    {i : C((A x).carrier, X.carrier)}
    {hi : IsPart A x i} {inc}
    (h : U.IsInclusion exceptionalFibres (innerFibres g hA hinj hfin s t outer x) hi inc)
    (hi' : Injective (FundamentalGroup.map i (a x)))
    [Finite (exceptionalFibres.SpacePiece X.carrier)] :
    (innerFibres g hA hinj hfin s t outer x).IsTame PieceKind.fibre.generators := by
  refine h.isTame (fun p q e => ?_) hi' PieceKind.fibre.isGenerated
  have h1 : p.1.1 = q.1.1 := MonoidHom.ext fun k => hi' ((h.val_eq k p).symm.trans
    ((congrArg (exceptionalFibres.val k) e).trans (h.val_eq k q)))
  refine Subtype.ext (Prod.ext h1 (funext fun o => ?_))
  cases o
  exacts [hA.eq_of_isFibre p.2.2.1 (h1 ▸ q.2.2.1), hA.eq_of_isFibre p.2.2.2 (h1 ▸ q.2.2.2)]

variable {X₀ : Bool → ClosedOrientedManifold 3}
  {a₀ b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {i₀ j₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  {h₀ : ∀ x, (A x).IsUnionAlong (A x) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)}

/-- **The free pieces of all kinds are tame**, if the unions have finitely many pieces. -/
theorem UnionMarks.isTame_typedPieces (hU : U.HasCommonParts) {x : Bool} {inc}
    (h : U.IsInclusion exceptionalFibres (innerFibres g hA hinj hfin s t outer x)
      (isPart_left (h₀ x)) inc)
    (hX : ∀ k : TypedKind, Finite (k.pieces.SpacePiece (X₀ x).carrier)) (k : TypedKind) :
    (U.typedPieces h₀ k x).IsTame k.generators := by
  have key {Q : Type} {L : GroupPieces marks Bool Q} {T : Set Q} (hL : L.IsGenerated T)
      (hf : Finite (L.SpacePiece (X₀ x).carrier)) : (U.freePieces L (h₀ x)).IsTame T :=
    isTame_freePieces hU.injective_mark (hU.nonempty_liveTree (h₀ x)).some
      (hU.injective_map (h₀ x)) hL
  rcases k with k | ⟨k, hk, T⟩
  · cases k with
    | rigid Q hQ => exact key (PieceKind.rigid Q hQ).isGenerated (hX (.all (.rigid Q hQ)))
    | dart Q hQ T₀ hT₀ =>
      exact key (PieceKind.dart Q hQ T₀ hT₀).isGenerated (hX (.all (.dart Q hQ T₀ hT₀)))
    | fibre =>
      have : Finite (exceptionalFibres.SpacePiece (X₀ x).carrier) := hX (.all .fibre)
      exact isTame_innerFibres h (hU.injective_map (h₀ x))
    | torus m n => exact key (PieceKind.torus m n).isGenerated (hX (.all (.torus m n)))
  · exact key (TypedKind.ofType k hk T).isGenerated (hX (.ofType k hk T))

end UniversalPairing
