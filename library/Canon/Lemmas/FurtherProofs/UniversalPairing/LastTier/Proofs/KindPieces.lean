/-
The free pieces of all kinds of a part of the unions of two manifolds.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.FibreMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.RigidPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.MarkedSides

/-!
# The free pieces of all kinds

The free pieces of a part are the exceptional fibres inside it, and the pieces of the other kinds in
one of its unions that see more than the marks of one component of the boundary.  They know the
groups of the hyperbolic pieces and the exceptional fibres of the Seifert pieces of the part.

## Main definitions

* `UniversalPairing.UnionMarks.kindPieces`: the free pieces of each kind.
* `UniversalPairing.UnionMarks.typedPieces`: those with a given type, too.

## Main results

* `UniversalPairing.IsTorusSide.isMarked_kindPieces`: what the free pieces know of the part.
* `UniversalPairing.IsTorusSide.isMarked_typedPieces`: the same with types.
-/

open BordismB Function MulAction FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {J : Type} {s t : J → ConnectedComponents S.carrier}
  {outer : ∀ x, J → FundamentalGroup (A x).carrier (a x)}
  (U : UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer))
  {X₀ : Bool → ClosedOrientedManifold 3}
  {a₀ b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {i₀ j₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  (h₀ : ∀ x, (A x).IsUnionAlong (A x) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x))

/-- **The free pieces of each kind** of a part: the exceptional fibres inside the part, and for the
other kinds the free pieces of one union. -/
def UnionMarks.kindPieces : ∀ (k : PieceKind) (x : Bool),
    FreePieces (basedMarks g hA hinj hfin (s := s) (t := t) outer x) Bool k.Index
  | @PieceKind.rigid Q _ _, x => U.freePieces (markedRigidPieces Q) (h₀ x)
  | @PieceKind.dart _ _ _ T₀ _, x => U.freePieces (framedDarts T₀) (h₀ x)
  | .fibre, x => innerFibres g hA hinj hfin s t outer x
  | .torus m n, x => U.freePieces (framedTori m n) (h₀ x)

/-- **The free pieces of each kind, also with a type.** -/
def UnionMarks.typedPieces : ∀ (k : TypedKind) (x : Bool),
    FreePieces (basedMarks g hA hinj hfin (s := s) (t := t) outer x) Bool k.Index
  | .all k, x => U.kindPieces h₀ k x
  | .ofType k _ T, x => U.freePieces (k.pieces.ofType T) (h₀ x)

/-- All kinds but the exceptional fibres are those of one union. -/
theorem UnionMarks.typedPieces_eq {k : TypedKind} (hk : k ≠ .all .fibre) (x : Bool) :
    U.typedPieces h₀ k x = U.freePieces k.pieces (h₀ x) := by
  rcases k with (⟨Q, hQ⟩ | ⟨Q, hQ, T₀, hT₀⟩ | _ | _) | _
  exacts [rfl, rfl, (hk rfl).elim, rfl, rfl]

/-- There may be other kinds of pieces. -/
theorem IsTorusSide.IsMarked.of_comp [Nonempty S.carrier] {A : SigmaManifold S}
    [ConnectedSpace A.carrier] {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*}
    {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))} {h : IsTorusSide C g}
    {Λ Λ' : Type*} {Q P : Λ → Type} {W : Type} [MulAction (FundamentalGroup A.carrier a) W]
    [∀ l, MulAction (FundamentalGroup A.carrier a) (P l)]
    {p : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup A.carrier a) W P}
    {k : Λ' → Λ} {K R : Set Λ'} {κ : Λ'} {r : Q (k κ)}
    {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
    {near torus : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
      (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W}
    (hp : h.IsMarked (p.comp k) K R r ν near torus) :
    h.IsMarked p (k '' K) (k '' R) (κ := k κ) r ν near torus where
  isEdgeMarking := hp.isEdgeMarking.of_comp
  isGroupMarking := hp.isGroupMarking.of_comp
  isSeifertMarking :=
    have h := hp.isSeifertMarking
    ⟨h.isVertexMark, h.col_eq_iff, h.smul_eq, h.exists_piece, h.mk_val, h.injective⟩

variable [Nonempty S.carrier] {x : Bool} [ConnectedSpace (A x).carrier]
  {C : TwoSidedCut (A x).carrier}
  (h : IsTorusSide C (basedMarks g hA hinj hfin (s := s) (t := t) outer x).arc) (w : sideMarks a x)
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}

/-- **The free pieces of a part** know the groups of its hyperbolic pieces and the exceptional
fibres of its Seifert pieces. -/
theorem IsTorusSide.isMarked_kindPieces
    (hU : ∀ v : sideMarks a x, (U.mark (isPart_left (h₀ x)) v).footprint
      (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = v.1) {K : Set PieceKind}
    (hK : IsEdgeMarking (FreePieces.marking fun k => U.kindPieces h₀ k x) K
      (h.edgeMarks (h.innerMark (a := a) w) near torus)) :
    h.IsMarked (FreePieces.marking fun k => U.kindPieces h₀ k x) K
      {k | ∃ Q g hQ, k = @PieceKind.rigid Q g hQ} (κ := .fibre)
        (.ofAdd (1 : ℤ) : PieceKind.fibre.Index) (h.innerMark (a := a) w) near torus where
  isEdgeMarking := hK
  isGroupMarking := h.isGroupMarking hA (U := U) (h₀ := h₀ x) (fun _ _ _ => rfl)
    (fun _ hv => (hU _).trans (h.coe_innerMark w hv))
    fun _ hv hl => h.isFree hv hl (O := Bool) (o := false) (w := w) rfl
  isSeifertMarking := h.isSeifertMarking w rfl

/-- **The free pieces with types** know as much. -/
theorem IsTorusSide.isMarked_typedPieces
    (hU : ∀ v : sideMarks a x, (U.mark (isPart_left (h₀ x)) v).footprint
      (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = v.1) {K : Set PieceKind}
    (hK : IsEdgeMarking (FreePieces.marking fun k => U.kindPieces h₀ k x) K
      (h.edgeMarks (h.innerMark (a := a) w) near torus)) :
    h.IsMarked (FreePieces.marking fun k => U.typedPieces h₀ k x) (.all '' K)
      (.all '' {k | ∃ Q g hQ, k = @PieceKind.rigid Q g hQ}) (κ := .all .fibre)
        (.ofAdd (1 : ℤ) : PieceKind.fibre.Index) (h.innerMark (a := a) w) near torus :=
  .of_comp (p := FreePieces.marking fun k => U.typedPieces h₀ k x) (k := TypedKind.all)
    (κ := .fibre) (h.isMarked_kindPieces U h₀ w hU hK)

end UniversalPairing
