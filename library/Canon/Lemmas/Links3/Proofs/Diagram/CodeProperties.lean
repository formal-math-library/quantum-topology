import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Diagram.KnotDiagram
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Diagram.CodeCounts

/-!
# Knot diagrams, connected, positive and reduced diagrams, and faces

A code `Canon.UnorientedDiagram` may describe a virtual link diagram.  The planar ones among them
are the official codes `Diagram.PD`, and for them the two versions of these properties agree.  The
faces of any code, planar or not, are the boundary circles of the official ribbon graph that it
describes.

## Main results

* `Published3.Links.CodeProperties.isPositiveDiagram_iff`, `isReduced_iff`, `isKnotDiagram_iff`,
  `isConnected_iff`: the properties of a planar code.
* `Published3.Links.CodeProperties.numFaces_eq_numBoundary`: the faces of any code.
* `Published3.Links.CodeProperties.isPlanar_iff_exists`: the planar codes are the official ones.
-/

open Diagram

namespace Published3.Links.CodeProperties

/-- **Positive diagrams agree.** -/
theorem isPositiveDiagram_iff (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    D.IsPositiveDiagram ↔
      (PD.ofUnoriented D.toUnorientedDiagram h).IsPositive (PD.ofLinkOrientation D h) :=
  forall_congr' fun c => (PD.sign_ofLinkOrientation_eq_one_iff D h c).symm

/-- **Reduced diagrams agree.** -/
theorem isReduced_iff (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    D.IsReduced ↔ (PD.ofUnoriented D h).IsReduced :=
  forall_congr' fun c => not_congr (CodeCounts.isNugatory_iff D h c)

/-- **Connected diagrams agree.** -/
theorem isConnected_iff (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    D.IsConnected ↔ (PD.ofUnoriented D h).IsConnected := by
  have hp : D.numPieces = (PD.ofUnoriented D h).numPieces + (PD.ofUnoriented D h).loops :=
    congrArg (· + D.numFreeCircles)
      (D.numClassesUnder_turn_eq_pieceCount.trans (PD.ofUnoriented D h).pieceCount_edge)
  have h0 := (PD.ofUnoriented D h).numPieces_eq_zero_iff
  have h1 := (PD.ofUnoriented D h).connected_fromRel_adj_iff
  rw [Canon.UnorientedDiagram.IsConnected, hp]
  constructor
  · intro h2
    rcases Nat.eq_zero_or_pos (PD.ofUnoriented D h).numPieces with h3 | h3
    · exact Or.inl ⟨h0.1 h3, by omega⟩
    · exact Or.inr ⟨by omega, h1.2 (by omega)⟩
  · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
    · rw [h0.2 h2, h3]
    · rw [h1.1 h3, h2]

/-- A planar code has as many components as the official code read from it. -/
theorem numComponents_eq (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    D.numComponents = (PD.ofUnoriented D h).numComponentsB := by
  obtain ⟨e, -, -⟩ := existsUnique_component_equiv_ofUnoriented D h
  rw [← PD.card_component, Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_coe]
  rfl

/-- **Knot diagrams agree.** -/
theorem isKnotDiagram_iff (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    D.IsKnotDiagram ↔ (PD.ofUnoriented D h).IsKnotDiagram := by
  rw [Canon.UnorientedDiagram.IsKnotDiagram, PD.IsKnotDiagram, numComponents_eq D h]
  exact (and_iff_right (PD.ofUnoriented D h).planar.out).symm

/-- Turning `k` times round a crossing. -/
theorem quarterTurn_pow_apply (n k : ℕ) (d : Fin n × ZMod 4) :
    (quarterTurn n ^ k) d = (d.1, d.2 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    exact Prod.ext rfl (by push_cast; exact add_assoc _ _ _)

/-- The ribbon graph of a code: its vertices are the crossings, the half-edges at a crossing are its
slots in their cyclic order, and its edges are those of the code. -/
def ribbonGraph (D : Canon.UnorientedDiagram) :
    Combinatorics.RibbonGraph (Fin D.numCrossings) (Fin D.numCrossings × ZMod 4) where
  vert := Prod.fst
  flip := D.dartEdge
  flip_flip := D.dartEdge_dartEdge
  flip_ne := D.edge_ne
  next := quarterTurn D.numCrossings
  vert_next _ := rfl
  exists_pow_next_eq d d' h := ⟨(d'.2 - d.2).val, by
    rw [quarterTurn_pow_apply, ZMod.natCast_zmod_val, add_sub_cancel]
    exact Prod.ext h rfl⟩

/-- **The faces of a code are the boundary circles of its ribbon graph**, for all codes of virtual
link diagrams. -/
theorem numFaces_eq_numBoundary (D : Canon.UnorientedDiagram) :
    D.numFaces = (ribbonGraph D).numBoundary Set.univ := by
  have hflip : (ribbonGraph D).flipOn Set.univ =
      Function.Involutive.toPerm D.dartEdge D.dartEdge_dartEdge :=
    Equiv.ext fun _ => if_pos (Set.mem_univ _)
  have hvert : Set.range (ribbonGraph D).vert = Set.univ :=
    Set.range_eq_univ.2 fun c => ⟨(c, 0), rfl⟩
  rw [D.numFaces_eq_faceCount, Combinatorics.RibbonGraph.numBoundary, hvert, Set.compl_univ,
    Set.ncard_empty, add_zero, hflip]
  exact numCycles_eq_natCard_sameCycle _

/-- **The planar codes are the official ones**, read with the over strands on the odd slots. -/
theorem isPlanar_iff_exists (D : Canon.UnorientedDiagram) :
    D.IsPlanar ↔ ∃ P : PD, P.toUnoriented = D := by
  refine ⟨fun h => ⟨PD.ofUnoriented D h, ?_⟩, ?_⟩
  · have hs : ∀ x, (PD.ofUnoriented D h).slotMap x = x := fun x => Prod.ext rfl (add_zero x.2)
    have he : (PD.ofUnoriented D h).toUnoriented.edge = D.edge := Equiv.ext fun x =>
      (hs _).symm.trans (((PD.ofUnoriented D h).slotMap_edge_toUnoriented x).trans
        (congrArg (PD.ofUnoriented D h).edge (hs x)))
    obtain ⟨n, k, e, h1, h2⟩ := D
    have key : ∀ (e' : Equiv.Perm (Fin n × Fin 4)) (h1' : ∀ x, e' (e' x) = x)
        (h2' : ∀ x, e' x ≠ x), e' = e →
          (⟨n, k, e', h1', h2'⟩ : Canon.UnorientedDiagram) = ⟨n, k, e, h1, h2⟩ := by
      rintro _ _ _ rfl
      rfl
    exact key _ _ _ he
  · rintro ⟨P, rfl⟩
    exact P.isPlanar_toUnoriented

end Published3.Links.CodeProperties
