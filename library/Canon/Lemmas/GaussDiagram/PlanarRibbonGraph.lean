/-
The ribbon graph of a Gauss diagram of a plane diagram has genus zero.
-/
import Canon.GaussDiagram.RibbonGraph
import Canon.Lemmas.GaussDiagram.RawCode
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.RibbonGraph.ConnectedGenus

/-!
# The ribbon graph of a planar Gauss diagram

The half-edges of the ribbon graph of a Gauss diagram are the darts of its raw code.  This
identification carries the quarter turn and the arcs of the code to the cyclic orders and the
edges of the graph, so Euler's formula for the code says that the graph has genus zero.

## Main results

* `GaussDiagramB.genus_ribbonGraph_of_hasGaussDiagram`: the genus is zero for the Gauss diagrams
  of plane diagrams.
-/

open Diagram

noncomputable section

namespace GaussDiagramB

variable {n : ℕ}

/-- The dart of the raw code as a side of an arrow end: the end is the passage through the dart,
the side is after it exactly when the curve leaves along the dart. -/
def rawDartSide (G : GaussDiagramB n) : G.rawCode.Dart ≃ (Fin G.arrows × Bool) × Bool where
  toFun d := (G.positiveSwap (d.1, RawPD.dartStrand d.2), RawPD.dartLeaves d.2)
  invFun x := RawPD.passageDart (G.positiveSwap.symm x.1) x.2
  left_inv d := by
    show RawPD.passageDart (G.positiveSwap.symm (G.positiveSwap (d.1, RawPD.dartStrand d.2)))
      (RawPD.dartLeaves d.2) = d
    rw [Equiv.symm_apply_apply]
    exact RawPD.passageDart_passage d
  right_inv x :=
    Prod.ext
      ((congrArg G.positiveSwap (RawPD.passage_passageDart _ _)).trans
        (G.positiveSwap.apply_symm_apply x.1))
      (RawPD.dartLeaves_passageDart _ _)

/-- The identification carries the quarter turn to the cyclic orders of the ribbon graph. -/
theorem rawDartSide_rot (G : GaussDiagramB n) (d : G.rawCode.Dart) :
    G.rawDartSide (G.rawCode.rotPerm d) = G.sideTurn (G.rawDartSide d) := by
  obtain ⟨(c : Fin G.arrows), i⟩ := d
  show ((c, if G.sign c = 1 then RawPD.dartStrand (i + 1) else !RawPD.dartStrand (i + 1)),
      RawPD.dartLeaves (i + 1)) =
    G.sideTurn ((c, if G.sign c = 1 then RawPD.dartStrand i else !RawPD.dartStrand i),
      RawPD.dartLeaves i)
  rw [G.sideTurn_apply c (_, _)]
  rcases Int.units_eq_one_or (G.sign c) with h | h <;> rw [h]
  · have key : ∀ a : ZMod 4,
        crossingTurn 1 (RawPD.dartStrand a, RawPD.dartLeaves a) =
          (RawPD.dartStrand (a + 1), RawPD.dartLeaves (a + 1)) := by decide
    simp [key i]
  · have key : ∀ a : ZMod 4,
        crossingTurn (-1) (!RawPD.dartStrand a, RawPD.dartLeaves a) =
          (!RawPD.dartStrand (a + 1), RawPD.dartLeaves (a + 1)) := by decide
    have hne : ((-1 : ℤˣ) = 1) ↔ False := iff_false_intro (by decide)
    simp [hne, key i]

/-- The identification carries the arcs to the edges of the ribbon graph. -/
theorem rawDartSide_edge (G : GaussDiagramB n) (d : G.rawCode.Dart) :
    G.rawDartSide (G.rawCode.edgePerm d) = G.arcPerm (G.rawDartSide d) := by
  have hEE : ∀ q, G.positiveSwap (G.positiveSwap q) = q := fun q =>
    Equiv.symm_apply_apply G.positiveSwap q
  by_cases h : RawPD.dartLeaves d.2 = true
  · have e : G.rawCode.edgePerm d = RawPD.passageDart
        ((G.positiveSwap.trans (G.next.trans G.positiveSwap)) (d.1, RawPD.dartStrand d.2))
          false := if_pos h
    rw [e]
    show (G.positiveSwap ((RawPD.passageDart _ false).1,
      RawPD.dartStrand (RawPD.passageDart _ false).2),
        RawPD.dartLeaves (RawPD.passageDart _ false).2) =
      if RawPD.dartLeaves d.2 then (G.next (G.positiveSwap (d.1, RawPD.dartStrand d.2)), false)
      else (G.next.symm (G.positiveSwap (d.1, RawPD.dartStrand d.2)), true)
    rw [RawPD.passage_passageDart, RawPD.dartLeaves_passageDart, if_pos h]
    exact Prod.ext (hEE _) rfl
  · have e : G.rawCode.edgePerm d = RawPD.passageDart
        ((G.positiveSwap.trans (G.next.trans G.positiveSwap)).symm
          (d.1, RawPD.dartStrand d.2)) true := if_neg h
    rw [e]
    show (G.positiveSwap ((RawPD.passageDart _ true).1,
      RawPD.dartStrand (RawPD.passageDart _ true).2),
        RawPD.dartLeaves (RawPD.passageDart _ true).2) =
      if RawPD.dartLeaves d.2 then (G.next (G.positiveSwap (d.1, RawPD.dartStrand d.2)), false)
      else (G.next.symm (G.positiveSwap (d.1, RawPD.dartStrand d.2)), true)
    rw [RawPD.passage_passageDart, RawPD.dartLeaves_passageDart, if_neg h]
    exact Prod.ext (hEE _) rfl

/-- The ribbon graph of a Gauss diagram of a plane diagram has genus zero. -/
theorem genus_ribbonGraph_of_hasGaussDiagram {D : PlaneDiagram n} {G : GaussDiagramB n}
    (hG : D.HasGaussDiagram G) : G.ribbonGraph.genus = 0 := by
  classical
  have hP := isPlanar_rawCode hG
  set R := G.rawCode with hR
  let P := R.toPD hP
  have hEuler : R.numFaces = G.arrows + 2 * R.numPieces := hP
  have hpieces : R.numPieces = Nat.card (Quotient P.pieceSetoid) := by
    rw [← P.numPieces_eq_card, ← P.numPieces_toRaw]
    rfl
  have hle : R.numPieces ≤ G.arrows :=
    (Finset.card_image_le).trans (Finset.card_fin G.arrows).le
  -- the boundary circles are the faces of the code
  have hsurj : Function.Surjective G.ribbonGraph.vert := fun a => ⟨((a, false), false), rfl⟩
  have hb : G.ribbonGraph.numBoundary Set.univ = R.numFaces := by
    have hr : (Set.range G.ribbonGraph.vert)ᶜ = (∅ : Set (Fin G.arrows)) :=
      Set.compl_empty_iff.2 (Set.range_eq_univ.2 hsurj)
    have hf : G.ribbonGraph.flipOn Set.univ = G.arcPerm := Equiv.ext fun x =>
      if_pos (Set.mem_univ _)
    rw [Combinatorics.RibbonGraph.numBoundary, hr, Set.ncard_empty, Nat.add_zero, hf]
    have hconj : G.rawDartSide.permCongr (R.rotPerm * R.edgePerm) =
        G.ribbonGraph.next * G.arcPerm := Equiv.ext fun x => by
      rw [Equiv.permCongr_apply, Equiv.Perm.mul_apply, rawDartSide_rot, rawDartSide_edge,
        Equiv.apply_symm_apply]
      rfl
    have hpow : ∀ (z : ℤ) (x : R.Dart), ((G.ribbonGraph.next * G.arcPerm) ^ z) (G.rawDartSide x) =
        G.rawDartSide (((R.rotPerm * R.edgePerm) ^ z) x) := fun z x => by
      rw [← hconj, ← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe,
        Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hq : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (R.rotPerm * R.edgePerm))) =
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (G.ribbonGraph.next * G.arcPerm))) := by
      refine Nat.card_congr (Quotient.congr G.rawDartSide fun x y => ?_)
      refine exists_congr fun z => ?_
      rw [hpow]
      exact G.rawDartSide.injective.eq_iff.symm
    rw [← hq, RawPD.numFaces]
    unfold Diagram.numCycles
    convert Nat.card_eq_fintype_card
  -- the components are the pieces
  have hk : G.ribbonGraph.numComponentsOn Set.univ = R.numPieces := by
    have hn : G.ribbonGraph.underlyingGraph.vertexSet.ncard = Nat.card (Fin G.arrows) :=
      Set.ncard_univ _
    have hcard : Nat.card (Quotient (Relation.EqvGen.setoid
        fun u v : G.ribbonGraph.underlyingGraph.vertexSet =>
          ∃ e ∈ (Set.univ : Set G.ribbonGraph.Edge), G.ribbonGraph.underlyingGraph.IsLink e u v))
        = R.numPieces := by
      rw [hpieces]
      refine Nat.card_congr (Quotient.congr (Equiv.Set.univ (Fin G.arrows)) fun u v => ?_)
      constructor
      · intro h
        induction h with
        | rel u v h =>
          obtain ⟨-, -, x, -, hu, hv⟩ := h
          refine Relation.ReflTransGen.single ⟨(G.rawDartSide.symm x).2, ?_⟩
          obtain ⟨d, rfl⟩ := G.rawDartSide.surjective x
          rw [Equiv.symm_apply_apply]
          have hu' : d.1 = (u : Fin G.arrows) := hu
          have hv' : (G.arcPerm (G.rawDartSide d)).1.1 = (v : Fin G.arrows) := hv
          rw [← rawDartSide_edge] at hv'
          show (R.edgePerm ((u : Fin G.arrows), d.2)).1 = (v : Fin G.arrows)
          rw [← hv', ← hu']
          rfl
        | refl u => exact Relation.ReflTransGen.refl
        | symm u v _ ih => exact P.reflTransGen_adj_symm ih
        | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      · have key : ∀ a b : Fin G.arrows, Relation.ReflTransGen P.Adj a b →
            Relation.EqvGen (fun u v : G.ribbonGraph.underlyingGraph.vertexSet =>
              ∃ e ∈ (Set.univ : Set G.ribbonGraph.Edge),
                G.ribbonGraph.underlyingGraph.IsLink e u v)
              ⟨a, Set.mem_univ _⟩ ⟨b, Set.mem_univ _⟩ := by
          intro a b h
          induction h with
          | refl => exact Relation.EqvGen.refl _
          | tail _ hbc ih =>
            refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
            obtain ⟨i, hi⟩ := hbc
            refine ⟨G.ribbonGraph.edgeOf (G.rawDartSide (_, i)), Set.mem_univ _,
              G.rawDartSide (_, i), rfl, rfl, ?_⟩
            show (G.arcPerm (G.rawDartSide _)).1.1 = _
            rw [← rawDartSide_edge]
            exact hi
        exact key _ _
    rw [Combinatorics.RibbonGraph.numComponentsOn, Graph.rank, hcard, hn, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  have hE : 2 * Nat.card G.ribbonGraph.Edge = G.arrows * 2 * 2 := by
    rw [Combinatorics.RibbonGraph.two_mul_natCard_edge, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
  rw [Combinatorics.RibbonGraph.genus, hk, hb, hEuler, Nat.card_eq_fintype_card (α := Fin G.arrows),
    Fintype.card_fin]
  omega

end GaussDiagramB

end
