import Canon.Diagram.TaitNumber
import Canon.Lemmas.Diagram.MarkedBridge
import Canon.Lemmas.Diagram.PresentsSelfWrithe
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.VisitOrder

/-!
# The self-writhe of a drawn component is a Tait number

`Canon.LinkDiagram.PathDrawing.selfWrithe` adds up the signs of the crossings of a component with
itself, for an oriented code drawn by polygons. The official notion is the Tait number of a curve on
a surface, `Diagram.MarkedDiagram.tait`; for one curve it is `Diagram.MarkedDiagram.taitNumber`.

## Main results

* `Published2.Links.Diagram.exists_selfWrithe_eq_tait`: the polygons of a drawing correspond to the
  curves with crossings of every plane diagram with the same code, and the self-writhe of a polygon
  is the Tait number of its curve.
* `Published2.Links.Diagram.selfWrithe_eq_taitNumber`: the case of a knot diagram.
-/

open _root_.Diagram PD

namespace Published2.Links.Diagram

variable {k : ℕ} {E : PlaneDiagram k}

/-- The Tait number of a component of a plane diagram is the signed number of its crossings with
itself. -/
theorem tait_ofPlane (a : Fin k) :
    (MarkedDiagram.ofPlane E).tait a = ∑ᶠ p ∈ E.overCrossings a a, E.localWrithe p := by
  classical
  refine finsum_congr fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  · obtain ⟨s, t, rfl, ht, ho, hu⟩ := hx
    exact MarkedDiagram.selfSign_ofPlane ht.symm fun h => hu ((E.over_iff_of_sameParam h).1 ho)
  · have h : ¬∃ s t, E a s = x ∧ E a t = x ∧ ¬ SameParam a a s t := by
      rintro ⟨s, t, hs, ht, hne⟩
      have h := E.isOver_xor (hs.trans ht.symm) hne
      by_cases ho : E.IsOver a s
      · exact hx ⟨s, t, hs, ht, ho, h.1 ho⟩
      · exact hx ⟨t, s, ht, hs, not_not.1 fun hu => ho (h.2 hu), ho⟩
    exact (if_neg fun ⟨s, t, hs, ht, hne, _⟩ => h ⟨s, t, hs, ht, hne⟩).trans (if_neg h)

variable {D : Canon.LinkDiagram} (Q : D.PathDrawing)

/-- The component of a drawing through a place is the component through the visit before it. -/
theorem mk_atVisit (x : Q.Place) : (Quotient.mk _ (Q.atVisit x.1) : Q.Cycle) = Quotient.mk _ x := by
  obtain ⟨i, l, -, hl⟩ := Q.exists_place (Q.atVisit x.1)
  rw [← hl, Q.mk_place, ← Q.mk_place i (l + x.2), Q.place_visit_add hl x.2.2]

/-- The component of a drawing through a visit is the component through the next visit. -/
theorem mk_atVisit_visitPerm (w : Fin D.numCrossings × Bool) :
    (Quotient.mk _ (Q.atVisit (D.visitPerm w)) : Q.Cycle) = Quotient.mk _ (Q.atVisit w) := by
  obtain ⟨i, l, -, hl⟩ := Q.exists_place (Q.atVisit w)
  rw [← Q.place_visit_length hl, Q.mk_place, ← hl, Q.mk_place]

section

variable {hD : D.IsPlanar} {comp : Fin D.numCrossings × Fin 4 → Fin k}
  {par : Fin D.numCrossings × Fin 4 → ℝ}
  (hm : (ofUnoriented D.toUnorientedDiagram hD).IsMarking (ofLinkOrientation D hD) E comp par)
include hm

/-- The curve at a slot is the curve at the slot by which its visit enters. -/
theorem comp_visitIn (x : Fin D.numCrossings × Fin 4) :
    comp (D.visitIn (D.slotVisit x)) = comp x := by
  cases hx : D.isOutgoing x
  · rw [D.visitIn_slotVisit hx]
  · conv_rhs => rw [← D.visitOut_slotVisit hx, D.visitOut_eq_opposite]
    exact (hm.1 _).1.symm

/-- The curve of the plane diagram at a visit is the curve at the next visit. -/
theorem comp_visitPerm (w : Fin D.numCrossings × Bool) :
    comp (D.visitIn (D.visitPerm w)) = comp (D.visitIn w) := by
  rw [D.visitIn_visitPerm, D.visitOut_eq_opposite]
  exact (hm.comp_edge _).trans (hm.1 _).1

/-- Two slots lie on one polygon of a drawing exactly when they lie on one curve of the plane
diagram. -/
theorem mk_atVisit_eq_iff (x y : Fin D.numCrossings × Fin 4) :
    (Quotient.mk _ (Q.atVisit (D.slotVisit x)) : Q.Cycle) =
      Quotient.mk _ (Q.atVisit (D.slotVisit y)) ↔ comp x = comp y := by
  constructor
  · intro h
    have hnext : ∀ p : Q.Place, comp (D.visitIn (Q.next p).1) = comp (D.visitIn p.1) := fun p => by
      show comp (D.visitIn (Q.nextFun p).1) = _
      rw [Canon.LinkDiagram.PathDrawing.nextFun]
      split_ifs
      · rfl
      · exact comp_visitPerm hm p.1
    have key : ∀ (n : ℕ) (p : Q.Place), comp (D.visitIn ((Q.next ^ n) p).1) =
        comp (D.visitIn p.1) := fun n p => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hnext, ih]
    obtain ⟨n, hn⟩ := (Quotient.exact h : Q.next.SameCycle _ _).exists_nat_pow_eq
    have h := key n (Q.atVisit (D.slotVisit x))
    rw [hn] at h
    exact (comp_visitIn hm x).symm.trans (h.symm.trans (comp_visitIn hm y))
  · intro h
    let F : Fin D.numCrossings × Fin 4 → Q.Cycle := fun x =>
      Quotient.mk _ (Q.atVisit (D.slotVisit x))
    have hout : ∀ x, D.isOutgoing x = true → F (D.edge x) = F x := fun x hx =>
      (congrArg (fun w => (Quotient.mk _ (Q.atVisit w) : Q.Cycle))
        (D.visitPerm_slotVisit hx).symm).trans (mk_atVisit_visitPerm Q _)
    have hedge : ∀ x, F x = F (D.edge x) := fun x => by
      cases hx : D.isOutgoing x
      · have h := hout (D.edge x) (by rw [D.isOutgoing_edge, hx]; rfl)
        rwa [D.edge_edge] at h
      · exact (hout x hx).symm
    have hopp : ∀ x, F x = F (D.opposite x) := fun x => by simp only [F, D.slotVisit_opposite]
    have hle : StateCircles.circleSetoid (ofUnoriented D.toUnorientedDiagram hD).edge
        (ofUnoriented D.toUnorientedDiagram hD).opp ≤ Setoid.ker F :=
      StateCircles.circleSetoid_le hedge hopp
    exact hle (hm.rel_of_comp_eq h)

end

/-- **The self-writhe of a drawn component is a Tait number.** If a code drawn by polygons is the
code of the plane diagram `E`, then the polygons correspond to the curves of `E` that have
crossings, and the self-writhe of a polygon is the Tait number of the corresponding curve. -/
theorem exists_selfWrithe_eq_tait (h : IsCodeOf D E) :
    ∃ f : Fin Q.numPolygons ≃ {a : Fin k // ∃ t, E a t ∈ E.crossings},
      ∀ i, Q.selfWrithe i = (MarkedDiagram.ofPlane E).tait (f i) := by
  classical
  obtain ⟨hD, comp, par, hm⟩ := h
  let slot : Fin Q.numPolygons → Fin D.numCrossings × Fin 4 := fun i =>
    D.visitIn (Q.cycle i).out.1
  have hslot : ∀ x i, (Quotient.mk _ (Q.atVisit (D.slotVisit x)) : Q.Cycle) = Q.cycle i ↔
      comp x = comp (slot i) := fun x i => by
    rw [← mk_atVisit_eq_iff Q hm, D.slotVisit_visitIn, mk_atVisit, Quotient.out_eq]
  refine ⟨Equiv.ofBijective (fun i => ⟨comp (slot i), par (slot i), hm.mem_crossings _⟩)
    ⟨fun i j hij => ?_, ?_⟩, fun i => ?_⟩
  · have h := (hslot (slot i) i).2 rfl
    exact Q.cycle.injective (h.symm.trans ((hslot (slot i) j).2 (congrArg Subtype.val hij)))
  · rintro ⟨a, t, ht⟩
    obtain ⟨d, rfl⟩ := hm.exists_comp_eq ht
    obtain ⟨i, hi⟩ := Q.cycle.surjective (Quotient.mk _ (Q.atVisit (D.slotVisit d)))
    exact ⟨i, Subtype.ext ((hslot d i).1 hi.symm).symm⟩
  · refine Eq.trans ?_ ((hm.sum_sign_self (comp (slot i))).trans (tait_ofPlane _).symm)
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_filter _ _).symm
    rw [sign_ofLinkOrientation]
    refine if_congr ?_ rfl rfl
    have h0 := hslot (c, 0) i
    have h1 := hslot (c, 1) i
    rw [show D.slotVisit (c, 0) = (c, D.isPositive c) from Prod.ext rfl (Bool.false_xor _)] at h0
    rw [show D.slotVisit (c, 1) = (c, !D.isPositive c) from Prod.ext rfl (Bool.true_xor _)] at h1
    refine Iff.trans ?_ (and_congr h0 h1)
    cases D.isPositive c
    · exact and_comm
    · exact Iff.rfl

/-- **The self-writhe of a knot diagram drawn by polygons is its Tait number.** -/
theorem selfWrithe_eq_taitNumber {E : PlaneDiagram 1} (h : IsCodeOf D E) (i : Fin Q.numPolygons) :
    Q.selfWrithe i = (MarkedDiagram.ofPlane E).taitNumber := by
  obtain ⟨f, hf⟩ := exists_selfWrithe_eq_tait Q h
  rw [hf, Subsingleton.elim (f i : Fin 1) 0]
  rfl

end Published2.Links.Diagram
