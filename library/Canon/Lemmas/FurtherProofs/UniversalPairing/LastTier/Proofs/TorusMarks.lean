/-
The marks next to the tori of a part of its double, and the pieces at these tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NonemptyMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.RealSideTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SeenMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SeesSeam

/-!
# The marks next to the tori of a part

A manifold over a surface is cut along tori, and it is a part of its double.  Next to each torus
there are the marks of the pieces of the double on its two sides.  The free pieces of the part at
the tori see these marks, and the marks next to the tori at the boundary are seen in the boundary.

## Main results

* `UniversalPairing.IsTorusSide.exists_isEdgeMarking`: the marks next to the tori.
-/

open BordismB Function MulAction Set FieldTheoryResults.UniversalPairing
open Canon (TwoSidedCut)

noncomputable section

namespace UniversalPairing

/-- The pieces at tori are no exceptional fibres. -/
theorem ne_fibre_of_mem_edgeKinds {k : PieceKind} (hk : k ∈ edgeKinds) : k ≠ .fibre := by
  obtain ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ := hk <;> nofun

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {J : Type} {s t : J → ConnectedComponents S.carrier}
  {outer : ∀ x, J → FundamentalGroup (A x).carrier (a x)}
  {U : UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer)}
  {X₀ : Bool → ClosedOrientedManifold 3}
  {a₀ b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {i₀ j₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  {h₀ : ∀ x, (A x).IsUnionAlong (A x) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)} {x : Bool}
  [∀ x, ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier}

/-- **The marks next to the tori of a part** and the free pieces at these tori. -/
theorem IsTorusSide.exists_isEdgeMarking
    (h : IsTorusSide C (basedMarks g hA hinj hfin (s := s) (t := t) outer x).arc)
    (hadj : ∃ v w, h.tree.Adj v w)
    (hind : ∀ x s, ¬ (FundamentalGroup.map (boundaryInclusion (A x)) s).range.FiniteIndex)
    (hX : IsToral (X₀ x))
    (hT : IsSurfaceTree (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x)))
      (seamGraph (range (unionLeft (h₀ x))) (range (unionRight (h₀ x))) (unionLeft (h₀ x) (a x))))
    (hU : ∀ v : sideMarks a x, (U.mark (isPart_left (h₀ x)) v).footprint
      (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = v.1) :
    ∃ (w : sideMarks a x) (near torus : _ → sideMarks a x),
      IsEdgeMarking (FreePieces.marking fun k => U.kindPieces h₀ k x) edgeKinds
        (h.edgeMarks (h.innerMark (a := a) w) near torus) ∧
      IsTorusSide.SeesSeam (g := g) h hA hinj (isPart_left (h₀ x)) near := by
  obtain ⟨v, v', hadj⟩ := hadj
  replace h : IsTorusSide C (g x) := h
  obtain ⟨V, Q, _, _, R, u, r, κ, τ, hτ, hS, hs⟩ := h.exists_isSideTree (h₀ x) hinj hind
    h.exists_not_commute hX hT
  have : ConnectedSpace (X₀ x).carrier := connectedSpace_union ⟨_, _, _, _, h₀ x⟩
  obtain ⟨w⟩ := h.nonempty_sideMarks (isPart_left (h₀ x))
    (hs (fun _ => ()) (fun _ => ()) fun _ => ()) hadj
  let near := fun d => nearMark (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) R u d w
  let torus := fun d => torusMark (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) R u d w
  have hs' := hs (h.innerMark w) near torus
  let _ (k : PieceKind) : MulAction (FundamentalGroup (A x).carrier (a x))
    (U.kindPieces h₀ k x).Pt := (U.kindPieces h₀ k x).action
  refine ⟨w, near, torus, h.isEdgeMarking hA (h₀ x) hs' (fun _ => rfl) (fun _ => rfl)
    (p := FreePieces.marking fun k => U.kindPieces h₀ k x) (fun _ => rfl)
    (fun hde h1 => h.exists_dart hs' (fun _ => rfl) hde hX hU hS hτ (fun _ => rfl) h1)
    (fun {d e} hde h1 h2 hne => ?_)
    (hs'.exists_edge hX hU (fun _ => rfl) fun _ => rfl), ?_⟩
  · obtain ⟨l, hl, p, hp, h3⟩ := h.exists_torus hs' (fun _ => rfl) hde hX hU hS hτ h1 h2 hne
    exact ⟨l, hl, p, hp, .inl h3⟩
  · refine h.seesSeam (h₀ x) hs' (fun _ => rfl) (h.exists_nearMark_eq hA hinj hs' hS hτ w)
      fun {k v z} hv hb => ?_
    have h1 := h.nearMark_eq_of_isBeside hA hinj hs' hS hτ w (c := 1) z (d := (h.vertex k, v))
      (one_smul _ _) hv (isPart_left (h₀ x)) (by rwa [one_smul])
    rwa [one_smul] at h1

end UniversalPairing
