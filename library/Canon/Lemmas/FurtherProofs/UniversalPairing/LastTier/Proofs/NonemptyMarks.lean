/-
A manifold over a surface that is cut along tori has marks.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeFields
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.SideMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.MarkedSides

/-!
# Marks of a manifold with tori

Next to each torus of a manifold over a surface there is a mark of a union that is visible in the
manifold.  So a manifold that is cut along tori has marks.

## Main results

* `UniversalPairing.IsTorusSide.nonempty_sideMarks`
-/

open BordismB Function FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {x : Bool} [ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier}
  {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path (a x) (boundaryInclusion (A x) (s k))}
  {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}

/-- **A manifold that is cut along tori has marks.** -/
theorem IsTorusSide.nonempty_sideMarks (h : IsTorusSide C g) (hi : IsPart A x i) {W U Q : Type}
    [MulAction (FundamentalGroup X.carrier (i (a x))) U]
    [MulAction (FundamentalGroup X.carrier (i (a x))) Q]
    {ν : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → W}
    {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
      (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → W} {L} {R u}
    {r : _ → Q} {κ : U → Q}
    (hT : IsSideTree (FundamentalGroup.map i (a x)) (h.edgeMarks ν near torus) L R u r κ)
    {v w : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
    (hvw : h.tree.Adj v w) : Nonempty (sideMarks a x) := by
  have key {v w : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
      (hvw : h.tree.Adj v w)
      (hv : v ∈ h.inner ∪ boundaryVertices (FundamentalGroup (A x).carrier (a x)) h.vertex) :
      Nonempty (sideMarks a x) := by
    obtain ⟨m, hm, -⟩ := hT.exists_footprint_eq (d := (v, w)) hvw hv
    exact ⟨⟨_, hm, X, i, hi, m, rfl⟩⟩
  exact (h.mem_or_mem hvw).elim (key hvw) (key hvw.symm)

end UniversalPairing
