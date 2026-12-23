import Canon.Lemmas.Links3.Proofs.Diagram.Drawings
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Transport

/-!
# Codes of links with marked crossings

A marked code belongs to a link when it is a code of the link in which every crossing carries the
mark of its lower branch.  The placement of the branches is an official marking of the code on the
plane diagram of the link, from which the marks can be read.

## Main results

* `Published3.Links.MarkedProjection.isProjectionOf_iff`: marked codes of a link.
* `Published3.Links.MarkedProjection.exists_isProjectionOf_iff`: the codes without their marks.
-/

open scoped Manifold
open Real Diagram
open Canon (MarkedCode)

namespace Published3.Links.MarkedProjection

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {κ : Type*}

/-- A list of the crossings in which the code follows the order of the parameters places the strands
of the code on the link, up to whole turns. -/
theorem exists_visits {E : Canon.LinkDiagram} {M : Canon.Link} (hE : E.IsProjectionOf M)
    {v : Fin E.numCrossings × Bool → Fin M.numComponents × ℝ} (hlist : M.IsCrossingList v)
    (hv : E.FollowsOrder v)
    (hfree : E.numFreeCircles = Nat.card {i : Fin M.numComponents // ∀ x, (v x).1 ≠ i})
    (hsign : ∀ c, (E.isPositive c = true ↔ 0 < Canon.Link.planeCross
      (deriv (M.shadow (v (c, true)).1) (v (c, true)).2)
      (deriv (M.shadow (v (c, false)).1) (v (c, false)).2))) :
    ∃ V : E.Visits M, ∀ x, Canon.SameParam (v x) (V.strand x) := by
  obtain ⟨V⟩ := hE.nonempty_drawing
  obtain ⟨e, he, -, hs, hsame⟩ := Canon.LinkDiagram.exists_equiv_of_visits hv hlist hfree hsign
    V.isCrossingList
  have hpos : ∀ c, E.isPositive (e c) = E.isPositive c := fun c =>
    Bool.eq_iff_iff.2 ((V.positive (e c)).trans (hs c).symm)
  have hV : E.FollowsOrder V.strand := Canon.LinkDiagram.IsProjectionVia.followsOrder
    ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩
  have hedge := (Canon.LinkDiagram.edge_of_keepsOrder he hV hpos
    ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩ rfl).2
  exact ⟨(V.pullback ⟨e, Equiv.refl _, hpos, hedge⟩).toVisits, hsame⟩

/-- **Marked codes of a link.**  Let `D` be the plane diagram of a link.  A code with marked
crossings belongs to the link, run with period one, exactly when the code is read off `D` by an
official marking such that every crossing has the mark of its lower branch. -/
theorem isProjectionOf_iff (hD : D.IsProjectionOf L) (m : P.Crossing → κ) {μ : Fin n × ℝ → κ}
    (hμ : ∀ p q, Canon.SameParam p q → μ p = μ q) :
    (⟨P.toLinkDiagram o, m⟩ : MarkedCode κ).IsProjectionOf L.toPeriodOne μ ↔
      ∃ comp par, P.IsMarking o D comp par ∧
        ∀ d, P.isOver d = false → m d.1 = μ (comp d, par d / (2 * π)) := by
  constructor
  · rintro ⟨hE, v, hlist, hv, hfree, hsign, hm⟩
    obtain ⟨V, hV⟩ := exists_visits hE hlist hv hfree hsign
    refine ⟨_, _, isMarking_strand hD V, fun d hd => (hm d.1).trans (hμ _ _ ?_)⟩
    rw [hd, mul_div_cancel_left₀ _ (by positivity)]
    exact hV (d.1, false)
  · rintro ⟨comp, par, hmark, hm⟩
    obtain ⟨-, V, hV⟩ := (isMarking_iff_exists_visits hD).1 hmark
    have h : (P.toLinkDiagram o).IsProjectionVia L.toPeriodOne V.strand :=
      ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩
    refine ⟨V.isProjectionOf, V.strand, h.isCrossingList V.generic, h.followsOrder, V.free,
      V.positive, fun c => ?_⟩
    have hd : P.isOver (P.slotDart o (c, 0)) = false := P.isOver_slotDart o (c, 0)
    have hVd := hV (P.slotDart o (c, 0))
    rw [hd] at hVd
    exact (hm _ hd).trans (hμ _ _ (Canon.SameParam.symm
      ((congrArg (Canon.SameParam · _) hVd).mpr (L.toPeriodOne.sameParam_fract' (_, _)))))

/-- A code can be marked so that it belongs to the link exactly when it is the official code of the
plane diagram of the link. -/
theorem exists_isProjectionOf_iff (hD : D.IsProjectionOf L) {μ : Fin n × ℝ → κ}
    (hμ : ∀ p q, Canon.SameParam p q → μ p = μ q) :
    (∃ m, (⟨P.toLinkDiagram o, m⟩ : MarkedCode κ).IsProjectionOf L.toPeriodOne μ) ↔
      P.Presents o D := by
  refine ⟨fun ⟨m, h⟩ => ?_, fun ⟨comp, par, h⟩ => ?_⟩
  · obtain ⟨comp, par, h, -⟩ := (isProjectionOf_iff hD m hμ).1 h
    exact ⟨comp, par, h⟩
  · let m : P.Dart → κ := fun d => μ (comp d, par d / (2 * π))
    refine ⟨fun c => m (P.slotDart o (c, 0)), (isProjectionOf_iff hD _ hμ).2
      ⟨comp, par, h, fun d hd => ?_⟩⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := (P.slotDart o).surjective d
    have hm : m (P.slotDart o (c, 2)) = m (P.slotDart o (c, 0)) := by
      have e : P.slotDart o (c, 2) = P.opp (P.slotDart o (c, 0)) :=
        Prod.ext rfl (congrArg (fun i : ZMod 4 => i + 2) (add_zero (P.underInPos o c))).symm
      simp only [m, e, h.1]
    rw [P.isOver_slotDart] at hd
    fin_cases s
    · rfl
    · simp at hd
    · exact hm.symm
    · simp at hd

end Published3.Links.MarkedProjection
