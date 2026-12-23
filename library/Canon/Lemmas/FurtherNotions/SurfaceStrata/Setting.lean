/-
Surfaces made of discs and annuli, and the lists that present them.
-/
import Canon.ChainFactorization.SurfaceCells
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.ArcLabels
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.PieceMap

/-!
# Lists of discs and annuli as cell complexes of surfaces

A point of Costello's space `G(α, β)` is a surface with nodes made of discs and annuli.  Each
annulus is cut from the marked point of its closed boundary to the other side.  The special points,
the boundary circles, the cuts and the components then form a complex with marked and oriented
cells, and two surfaces lie in the same stratum of `G(α, β)` if their complexes are isomorphic.

A list of discs, annuli, nodes and marked boundaries presents a surface if its items are the cells
of this complex: the word of a disc or an annulus lists the special points on a boundary circle.

## Main definitions

* `FurtherNotions.SurfaceStrata.cut`: the cut of an annulus.
* `FurtherNotions.SurfaceStrata.SameStratum`: surfaces with isomorphic complexes.
* `FurtherNotions.SurfaceStrata.Reading`, `FurtherNotions.SurfaceStrata.Presents`: the lists that present a
  surface.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L}

/-- The closed ring `1 ≤ |z| ≤ 2`.  Its interior is the annulus of modulus `1`. -/
def ring : Set ℂ := norm ⁻¹' Icc 1 2

section Strata

variable (S T : BorderedNodalSurface α β)

/-- The special points of a surface: the marked points of the open boundaries and the two branches
of each node. -/
abbrev Special : Type := Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin S.nodes × Bool

/-- The boundary circle of a special point and its place there. -/
abbrev place : Special S → Fin S.holes × Circle :=
  BorderedNodalSurface.specialPoints S.openIn S.openOut S.node

/-- The coordinate of the annulus at the closed boundary `c`: the isomorphism with the ring that
takes `1` to the marked point. -/
def IsCoordinate (c : Fin β.numClosed) (Φ : ℂ → S.carrier) : Prop :=
  (∃ Ψ, PieceMap True ring (piece S.coords (S.closedOut c)) Φ Ψ) ∧
    Φ 1 = S.coords.boundaryParam (S.closedOut c) (S.closedMark c)

/-- The cut of the annulus at the closed boundary `c`, which begins at the marked point. -/
def cut (c : Fin β.numClosed) : Set S.carrier :=
  {x | ∃ Φ, IsCoordinate S c Φ ∧ ∃ t ∈ Icc (1 : ℝ) 2, Φ t = x}

/-- Two surfaces lie in the same stratum: a homeomorphism that keeps the orientation carries the
special points, the labels of the free boundaries, the marked points of the closed boundaries and
the cuts of the first surface to those of the second.  An exceptional annulus counts as one point of
the moduli space, so its orientation does not matter. -/
def SameStratum : Prop :=
  ∃ (Φ : S.carrier → T.carrier) (Ψ : T.carrier → S.carrier) (σ : Fin S.holes ≃ Fin T.holes)
    (ψ : Fin S.holes → Circle ≃ₜ Circle) (τ : Fin S.nodes ≃ Fin T.nodes),
    let f : Fin S.holes × Circle → Fin T.holes × Circle := fun p => (σ p.1, ψ p.1 p.2)
    PieceMap False S.coords.surface T.coords.surface Φ Ψ ∧
    (∀ i, ¬ S.IsExceptionalAnnulus i → IsIncreasing (ψ i)) ∧
    (∀ i ζ, Φ (S.coords.boundaryParam i ζ) = T.coords.boundaryParam (σ i) (ψ i ζ)) ∧
    (∀ k, T.node (τ k) = (f (S.node k).1, f (S.node k).2) ∨
      T.node (τ k) = (f (S.node k).2, f (S.node k).1)) ∧
    (∀ c, T.closedOut c = σ (S.closedOut c) ∧
      T.closedMark c = ψ (S.closedOut c) (S.closedMark c) ∧ Φ '' cut S c = cut T c) ∧
    (∀ o, T.openIn o = f (S.openIn o)) ∧ (∀ o, T.openOut o = f (S.openOut o)) ∧
    ∀ p, p.1 ∉ range S.closedOut → p ∉ range (place S) → T.label (f p) = S.label p

end Strata

section Lists

variable (S : BorderedNodalSurface α β)

/-- The list `w` consists of the special points on the circle of hole `i`, in the positive direction
from the point `ζ`. -/
def IsRim (i : Fin S.holes) (ζ : Circle) (w : List (Special S)) : Prop :=
  w.Pairwise (fun s t => Circle.angleDiff ζ (place S s).2 < Circle.angleDiff ζ (place S t).2) ∧
    ∀ s, s ∈ w ↔ (place S s).1 = i

/-- The component of the closed boundary `c` is an annulus with the other hole `i`, and its cut ends
at the point `ζ` of that hole. -/
def IsCutEnd (c : Fin β.numClosed) (i : Fin S.holes) (ζ : Circle) : Prop :=
  (∀ j, S.coords.point j ∈ connectedComponent (S.coords.point i) ↔ j = i ∨ j = S.closedOut c) ∧
    i ≠ S.closedOut c ∧ ∃ Φ, IsCoordinate S c Φ ∧ Φ 2 = S.coords.boundaryParam i ζ

/-- An edge that joins the slots `a` and `b`. -/
def Joins (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))
    (a b : ℕ) : Prop :=
  x = .edge a b ∨ x = .edge b a

variable (slot : Special S → ℕ) (brane : Fin S.holes → Circle → L)

/-- The letter of a special point in the word of a disc or an annulus: its slot with the brane that
follows it. -/
def letter (s : Special S) : ℕ × Option L := (slot s, some (brane (place S s).1 (place S s).2))

/-- The items of the component of hole `i`.  A cut that ends on a free boundary is listed with an
edge to a disc with one slot, and an exceptional annulus is listed as a disc whose two slots an edge
joins. -/
inductive Describes : Fin S.holes → CellList α β → Prop
  | freeDisc {i} (h : BoundsDisc S.coords i) (hw : IsRim S i 1 []) :
      Describes i [.freeDisc (brane i 1)]
  | disc {i ζ s w} (h : BoundsDisc S.coords i) (hw : IsRim S i ζ (s :: w)) :
      Describes i [.disc ((s :: w).map (letter S slot brane))]
  | annulus {c i ζ s w} (h : IsCutEnd S c i ζ) (hw : IsRim S i ζ (s :: w))
      (hs : (place S s).2 = ζ) :
      Describes i [.annulus c ((s :: w).map (letter S slot brane))]
  | freeAnnulus {c i ζ w a b x} (h : IsCutEnd S c i ζ) (hw : IsRim S i ζ w)
      (hζ : (i, ζ) ∉ range (place S)) (hx : Joins x a b) :
      Describes i [.annulus c ((a, some (brane i ζ)) :: w.map (letter S slot brane)), x,
        .disc [(b, some (brane i ζ))]]
  | exceptional {i j a b x} (h : S.IsExceptionalAnnulus i) (hij : j ≠ i)
      (hj : S.coords.point j ∈ connectedComponent (S.coords.point i)) (hx : Joins x a b) :
      Describes i [.disc [(a, some (brane i 1)), (b, some (brane j 1))], x]

/-- The list `l` is read off the surface `S`: its items are those of the components, one hole of
each being chosen, the nodes and the marked open boundaries. -/
structure Reading (l : CellList α β) where
  /-- The numbers of the special points. -/
  slot : Special S → ℕ
  /-- The brane that follows a point of a free boundary. -/
  brane : Fin S.holes → Circle → L
  /-- One hole of each component. -/
  hole : Finset (Fin S.holes)
  /-- The items of the component of a hole. -/
  items : Fin S.holes → CellList α β
  /-- The items of the nodes. -/
  edge : Fin S.nodes → CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen)
  nodup : l.slots.Nodup
  after : ∀ i ∉ range S.closedOut, ∀ ζ, After (fun η => S.label (i, η)) ζ (brane i ζ)
  existsUnique_hole : ∀ x, ∃! i, i ∈ hole ∧ S.coords.point i ∈ connectedComponent x
  describes : ∀ i ∈ hole, Describes S slot brane i (items i)
  joins : ∀ k, Joins (edge k) (slot (.inr (.inr (k, true)))) (slot (.inr (.inr (k, false))))
  eq_sum : (l : Multiset _) = ∑ i ∈ hole, (items i : Multiset _) + ∑ k, {edge k} +
    ∑ o, {.openIn o (slot (.inl o))} + ∑ o, {.openOut o (slot (.inr (.inl o)))}

/-- The list `l` presents the surface `S`. -/
def Presents (l : CellList α β) : Prop := Nonempty (Reading S l)

end Lists

/-- The relation between lists that present the same cell: a change of its orientation. -/
def IsReorientation (l l' : {l : CellList α β // l.IsSurface}) : Prop :=
  ∃ c : ℤ, CellRelation 0 l.1 c l'.1

end FurtherNotions.SurfaceStrata
