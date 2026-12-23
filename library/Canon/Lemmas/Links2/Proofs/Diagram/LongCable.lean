/-
Cables of knot diagrams that are cut open.
-/
import Canon.Lemmas.Diagram.CutCable
import Canon.Published2.LongCable

/-!
# Cables of long knots

The proofs cut the `k`-cable of an oriented link diagram open across the copies of an arc and so get
the code `Diagram.PD.cableCutOpen` of a tangle.  At an arc whose strand leaves the crossing this is
the official `k`-cable of the long knot, up to the names of the crossings.

## Main results

* `Published2.Links.LongCable.isCutOpen_iff`: link diagrams cut open.
* `Published2.Links.LongCable.isCutOpen_cable_iff`: cables cut open, for both directions of the
  strand at the cut.
* `Published2.Links.LongCable.isLongCable_iff`: cables of long knots.
-/

open Diagram Published2.LongCable

namespace Published2.Links.LongCable

variable {k : ℕ}

/-- **Link diagrams cut open.**  The official tangle diagrams that arise when a link diagram is cut
open across given arcs are those whose code is that of the proofs, with the crossings renamed by
some bijection `e`. -/
theorem isCutOpen_iff {P : PD} {x : Fin k → P.Dart} (hx : Function.Injective x)
    (hxe : ∀ i j, P.edge (x i) ≠ x j) {T : TangleB.PD k k} :
    IsCutOpen P x T ↔ ∃ e : (P.cutOpen hx hxe).Crossing ≃ T.Crossing,
      (∀ z, T.edge (Sum.map (Prod.map e id) id z) =
        Sum.map (Prod.map e id) id ((P.cutOpen hx hxe).edge z)) ∧
      (∀ c, T.oddOver (e c) = (P.cutOpen hx hxe).oddOver c) ∧
      T.loops = (P.cutOpen hx hxe).loops := by
  constructor
  · rintro ⟨e, hb, ht, he, ho, hl⟩
    refine ⟨e, ?_, ho, hl⟩
    rintro (y | p | p)
    · change T.edge (.inl (e y.1, y.2)) = Sum.map (Prod.map e id) id (P.cutEdge x (.inl y))
      by_cases h1 : ∃ p, x p = y
      · obtain ⟨p, rfl⟩ := h1
        rw [P.cutEdge_x hx, ← hb p, T.edge_edge]
        rfl
      · by_cases h2 : ∃ p, P.edge (x p) = y
        · obtain ⟨p, rfl⟩ := h2
          rw [P.cutEdge_edge_x hx hxe, ← ht p, T.edge_edge]
          rfl
        · rw [P.cutEdge_of_ne (fun p h => h1 ⟨p, h⟩) fun p h => h2 ⟨p, h⟩]
          exact he y fun p => ⟨fun h => h1 ⟨p, h.symm⟩, fun h => h2 ⟨p, h.symm⟩⟩
    · exact hb p
    · exact ht p
  · rintro ⟨e, he, ho, hl⟩
    refine ⟨e, fun p => he (.inr (.inl p)), fun p => he (.inr (.inr p)), fun y hy => ?_, ho, hl⟩
    refine (he (.inl y)).trans ?_
    change Sum.map (Prod.map e id) id (P.cutEdge x (.inl y)) = _
    rw [P.cutEdge_of_ne (fun p => (hy p).1.symm) fun p => (hy p).2.symm]
    rfl

/-- The copies of an arc are counted from the left of the strand that leaves the crossing: the end
of the copy `p` at the crossing is the end with the number `p` on its side of the grid, or with the
opposite number if the strand arrives. -/
theorem modelCutDart_eq (D : PD) (o : D.Orientation) (d : D.Dart) (p : Fin k) :
    (D.cable fun _ => k).modelCutDart (D.cableEquiv k) (fun y => !D.isOver y) o.out d p =
      D.cableDart (fun _ => k) (D.cableEntry _ d (if o.out d then p else p.rev : Fin k))
        (D.cableEntry_valid _ d _ ⟨p.pos, p.pos⟩ (Fin.isLt _)) := by
  set q : Fin k := if o.out d then p else p.rev with hq
  have h : D.cableCoord (fun _ => k) (D.cableDart (fun _ => k) (D.cableEntry _ d q)
      (D.cableEntry_valid _ d q ⟨p.pos, p.pos⟩ q.2)) =
      (d, if D.isOver d then (q : ℕ) else k - 1 - q, 0) := by
    rw [PD.cableCoord, PD.cableTriple_cableDart]
    exact D.cableCoordRaw_cableEntry _ d q ⟨p.pos, p.pos⟩ q.2
  refine (Equiv.symm_apply_eq _).2 (Prod.ext (congrArg Prod.fst h).symm (Prod.ext (Fin.ext ?_)
    (Fin.ext (congrArg (fun z => z.2.2) h).symm)))
  refine Eq.trans ?_ (congrArg (fun z => z.2.1) h).symm
  simp only [StateCircles.Cable.strandDart, StateCircles.Cable.strandIdx, hq]
  cases o.out d <;> cases D.isOver d <;> simp [Fin.val_rev] <;> omega

/-- **Cables cut open.**  The official tangle diagrams that arise when the `k`-cable of the oriented
diagram `D` is cut open across the copies of the arc at the dart `d`, numbered from the left of the
strand of `d`, are those whose code is that of the proofs, with the crossings renamed by some
bijection `e`. -/
theorem isCutOpen_cable_iff {D : PD} {o : D.Orientation} {d : D.Dart} {T : TangleB.PD k k} :
    IsCutOpen (D.cable fun _ => k) (fun p : Fin k => D.cableDart (fun _ => k)
        (D.cableEntry _ d (if o.out d then p else p.rev : Fin k))
          (D.cableEntry_valid _ d _ ⟨p.pos, p.pos⟩ (Fin.isLt _))) T ↔
      ∃ e : (D.cableCutOpen o d k).Crossing ≃ T.Crossing,
        (∀ z, T.edge (Sum.map (Prod.map e id) id z) =
          Sum.map (Prod.map e id) id ((D.cableCutOpen o d k).edge z)) ∧
        (∀ c, T.oddOver (e c) = (D.cableCutOpen o d k).oddOver c) ∧
        T.loops = (D.cableCutOpen o d k).loops := by
  rw [← funext (modelCutDart_eq (k := k) D o d)]
  exact isCutOpen_iff _ _

/-- **Cables of long knots.**  If the strand of the oriented diagram `D` leaves its crossing at the
end `d` of an arc, these are the official `k`-cables of the long knot that `D` becomes when this arc
is cut. -/
theorem isLongCable_iff {D : PD} {o : D.Orientation} {d : D.Dart} (ho : o.out d = true)
    {T : TangleB.PD k k} :
    IsLongCable D d T ↔ ∃ e : (D.cableCutOpen o d k).Crossing ≃ T.Crossing,
      (∀ z, T.edge (Sum.map (Prod.map e id) id z) =
        Sum.map (Prod.map e id) id ((D.cableCutOpen o d k).edge z)) ∧
      (∀ c, T.oddOver (e c) = (D.cableCutOpen o d k).oddOver c) ∧
      T.loops = (D.cableCutOpen o d k).loops := by
  rw [← isCutOpen_cable_iff]
  simp only [ho, if_true]
  rfl

end Published2.Links.LongCable
