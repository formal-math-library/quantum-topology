import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.KinkedCode
import Canon.Published3.Diagram.AddCurl

/-!
# Curls added to planar codes

A kink put on an edge of a planar code is the official positive curl on this arc, with its loop on
the left of the strand followed from the slot that names the edge.  The oriented code with a kink on
an outgoing edge is the official oriented diagram with this curl; the slots of the new crossing are
turned by two places.

## Main results

* `Published3.Links.AddedCurl.insertKink_eq`: the unoriented diagrams.
* `Published3.Links.AddedCurl.isIsoVia_kinked`, `Published3.Links.AddedCurl.out_kinked`,
  `Published3.Links.AddedCurl.loopDir_kinked`: the oriented diagrams.
-/

namespace Published3.Links.AddedCurl

open Diagram Diagram.PD Published2.CurlMove

/-- Official diagrams with the same arcs and over strands are equal. -/
theorem pd_eq {n l : ℕ} {e e' : Fin n × ZMod 4 → Fin n × ZMod 4} {v v' : Fin n × ZMod 4 → Bool}
    {h₁ h₂ h₃ h₁' h₂' h₃'} {p : Fact (IsPlanarPairing e)} {p' : Fact (IsPlanarPairing e')}
    (he : e = e') (hv : v = v') :
    @PD.mk n e h₁ h₂ v h₃ l p = @PD.mk n e' h₁' h₂' v' h₃' l p' := by
  subst he hv
  rfl

/-- In the diagram with the curl the strands through the odd slots pass over. -/
theorem isOver_add {D : Canon.UnorientedDiagram} (h : D.IsPlanar)
    (place : (ofUnoriented D h).Dart ⊕ Fin (ofUnoriented D h).loops)
    (x : Fin (D.numCrossings + 1) × ZMod 4) :
    (add (ofUnoriented D h) place true).isOver x = overOfOdd (fun _ => true) x := by
  obtain ⟨c, i⟩ := x
  induction c using Fin.lastCases with
  | last =>
    have key : ∀ i : ZMod 4, ((i == 1 || i == 3) == true) = (decide (i = 1 ∨ i = 3) == true) := by
      decide
    exact (Fin.lastCases_last (motive := fun _ => Bool)).trans (key i)
  | cast c => exact Fin.lastCases_castSucc (motive := fun _ => Bool) c

/-- **Kinks.**  The code with a kink on the edge at a slot is the official diagram with a positive
curl on this arc. -/
theorem insertKink_eq {D : Canon.UnorientedDiagram} (h : D.IsPlanar)
    (x₀ : Fin D.numCrossings × Fin 4) :
    ofUnoriented (D.insertKink x₀) (h.insertKink x₀) = add (ofUnoriented D h) (.inl x₀) true := by
  refine pd_eq (n := D.numCrossings + 1) (l := D.numFreeCircles) (funext fun x => ?_)
    (funext fun x => (isOver_add h (.inl x₀) x).symm)
  rcases exists_liftDart_or_last x with ⟨y, rfl⟩ | ⟨i, rfl⟩
  · exact (D.kinkEdge_old x₀ y).trans (arcs_liftDart _ x₀ y).symm
  · exact (D.kinkEdge_last x₀ i).trans (arcs_last _ x₀ i).symm

section Oriented

variable {E : Canon.LinkDiagram} {x₀ : Fin E.numCrossings × Fin 4}

/-- The code with a kink on an outgoing edge is planar. -/
theorem isPlanar_kinked (hE : E.IsPlanar) (hx : E.isOutgoing x₀ = true) :
    (Canon.LinkDiagram.kinked hx).IsPlanar :=
  (Canon.UnorientedDiagram.IsPlanar.insertKink hE x₀).rotate _

/-- The number of places by which the crossings of the code with a kink are turned. -/
def places (n : ℕ) (c : Fin (n + 1)) : ZMod 4 := if c = Fin.last n then 2 else 0

/-- The slots of the code with a kink, turned. -/
def turned (n : ℕ) (x : Fin (n + 1) × ZMod 4) : Fin (n + 1) × ZMod 4 := (x.1, x.2 + places n x.1)

/-- The slots of the old crossings are not turned. -/
theorem turned_liftDart {n : ℕ} (x : Fin n × ZMod 4) : turned n (liftDart x) = liftDart x :=
  Prod.ext rfl ((congrArg (x.2 + ·) (if_neg (Fin.castSucc_ne_last x.1))).trans (add_zero x.2))

/-- The slots of the new crossing are turned by two places. -/
theorem turned_last (n : ℕ) (i : ZMod 4) : turned n (Fin.last n, i) = (Fin.last n, i + 2) :=
  Prod.ext rfl (congrArg (i + ·) (if_pos rfl))

/-- Turned slots lie on the same strand. -/
theorem overOfOdd_turned {n : ℕ} (x : Fin (n + 1) × ZMod 4) :
    overOfOdd (fun _ => true) (turned n x) = overOfOdd (fun _ => true) x := by
  have key : ∀ i : ZMod 4, (decide (i + 2 = 1 ∨ i + 2 = 3) == true) =
      (decide (i = 1 ∨ i = 3) == true) := by decide
  rcases exists_liftDart_or_last x with ⟨y, rfl⟩ | ⟨i, rfl⟩
  · exact congrArg _ (turned_liftDart y)
  · exact (congrArg _ (turned_last n i)).trans (key i)

/-- The official oriented diagram with a positive curl, passed counterclockwise, on the arc that
leaves a crossing at the slot `x₀`. -/
abbrev curled (hE : E.IsPlanar) (x₀ : Fin E.numCrossings × Fin 4) : Σ P : PD, P.Orientation :=
  addOrientedCurl ⟨ofUnoriented E.toUnorientedDiagram hE, ofLinkOrientation E hE⟩ (.inl x₀) true
    true

/-- The arcs of the official diagram with the curl. -/
theorem edge_curled (hE : E.IsPlanar) (hx : E.isOutgoing x₀ = true)
    (x : Fin (E.numCrossings + 1) × ZMod 4) :
    (curled hE x₀).1.edge x = arcs E.dartEdge x₀ x :=
  congrArg (arcs E.dartEdge · x) (if_pos hx)

/-- The arcs of the two diagrams, the new crossing being turned. -/
theorem arcs_turned (x₀ : Fin E.numCrossings × Fin 4) (x : Fin (E.numCrossings + 1) × ZMod 4) :
    arcs E.dartEdge x₀ (turned _ x) = turned _ (E.kinkedEdge x₀ x) := by
  rcases exists_liftDart_or_last x with ⟨y, rfl⟩ | ⟨i, rfl⟩
  · refine (congrArg _ (turned_liftDart y)).trans ((arcs_liftDart _ x₀ y).trans
      (Eq.trans ?_ (congrArg (turned _) (E.kinkedEdge_old x₀ y)).symm))
    by_cases h1 : y = x₀
    · exact (if_pos h1).trans ((turned_last _ 0).symm.trans (congrArg (turned _) (if_pos h1)).symm)
    by_cases h2 : y = E.edge x₀
    · exact ((if_neg h1).trans (if_pos h2)).trans ((turned_last _ 1).symm.trans
        (congrArg (turned _) ((if_neg h1).trans (if_pos h2))).symm)
    · exact ((if_neg h1).trans (if_neg h2)).trans ((turned_liftDart _).symm.trans
        (congrArg (turned _) ((if_neg h1).trans (if_neg h2))).symm)
  · refine (congrArg _ (turned_last _ i)).trans ((arcs_last _ x₀ (i + 2)).trans
      (Eq.trans ?_ (congrArg (turned _) (E.kinkedEdge_last x₀ i)).symm))
    fin_cases i
    · exact (turned_liftDart _).symm
    · exact (turned_liftDart _).symm
    · exact (turned_last _ 3).symm
    · exact (turned_last _ 2).symm

/-- **Oriented kinks.**  The oriented code with a kink on the edge that leaves a crossing at `x₀` is
the official diagram with a positive counterclockwise curl on this arc; the new crossing is turned
by two places. -/
theorem isIsoVia_kinked (hE : E.IsPlanar) (hx : E.isOutgoing x₀ = true) :
    (ofUnoriented (Canon.LinkDiagram.kinked hx).toUnorientedDiagram
      (isPlanar_kinked hE hx)).IsIsoVia
      (curled hE x₀).1 (Equiv.refl (Fin (E.numCrossings + 1))) (places E.numCrossings) :=
  ⟨rfl, fun c i => (edge_curled hE hx (turned _ (c, i))).trans (arcs_turned x₀ (c, i)),
    fun c i => (isOver_add hE _ (turned _ (c, i))).trans (overOfOdd_turned (c, i))⟩

/-- The directions agree. -/
theorem out_kinked (hE : E.IsPlanar) (hx : E.isOutgoing x₀ = true)
    (x : Fin (E.numCrossings + 1) × ZMod 4) :
    (curled hE x₀).2.out (turned _ x) =
      (ofLinkOrientation (Canon.LinkDiagram.kinked hx) (isPlanar_kinked hE hx)).out x := by
  rcases exists_liftDart_or_last x with ⟨y, rfl⟩ | ⟨i, rfl⟩
  · refine (congrArg _ (turned_liftDart y)).trans ((directions_liftDart y).trans ?_)
    have hs : E.kinkedSign y.1.castSucc = E.isPositive y.1 := Fin.lastCases_castSucc y.1
    exact (congrArg (fun p : Bool => (![false, p, true, !p] : Fin 4 → Bool) y.2) hs).symm
  · refine (congrArg _ (turned_last _ i)).trans ((directions_last (i + 2)).trans ?_)
    have hs : E.kinkedSign (Fin.last _) = true := Fin.lastCases_last
    refine Eq.trans ?_ (congrArg (fun p : Bool => (![false, p, true, !p] : Fin 4 → Bool) i) hs).symm
    fin_cases i <;> rfl

/-- The directions of the circles agree. -/
theorem loopDir_kinked (hE : E.IsPlanar) (hx : E.isOutgoing x₀ = true) :
    (curled hE x₀).2.loopDir =
      (ofLinkOrientation (Canon.LinkDiagram.kinked hx) (isPlanar_kinked hE hx)).loopDir :=
  rfl

end Oriented

end Published3.Links.AddedCurl
