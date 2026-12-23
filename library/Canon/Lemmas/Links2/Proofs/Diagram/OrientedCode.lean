import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Oriented codes of link diagrams

A code `Canon.LinkDiagram` has the lower strand of every crossing on the slots `0` and `2`, running
into the slot `0`, and a sign at every crossing. Officially an oriented link diagram is a code
`Diagram.PD` with an orientation, read off a plane diagram `Diagram.PlaneDiagram`. Planar codes of
the first kind and oriented codes of the second kind are the same, and so are the links that they
draw, the signs of their crossings, their writhes and their reversals.

## Main definitions and results

* `isIso_toLinkDiagram_iff`, `isIso_iff_isoCarrying`: the relabellings of the codes correspond.
* `IsCodeOf`: a code is the code of a plane diagram. Every planar code is that of a plane diagram
  (`exists_planeDiagram`), and a plane diagram has exactly one code up to renumbering
  (`exists_isCodeOf`, `IsCodeOf.isIso_iff`).
* `isProjectionOf_iff`: a code is the projection of a link exactly when it is the code of the plane
  diagram that is the projection of the link.
* `localWrithe_eq_sign`, `IsCodeOf.writhe_eq`: the sign of a crossing is the local writhe of the
  plane diagram there, and the writhes agree.
* `isCodeOf_reverse_iff`: the reversed code is the code of the reversed plane diagram.
-/

open scoped Manifold

namespace Published2.Links.Diagram

open _root_.Diagram PD Real
open Published3.Links (toLinkDiagram_ofUnoriented)

variable {D D' : Canon.LinkDiagram} {n : ℕ}

/-! ### The codes -/

/-- Oriented codes with the same crossings, free circles, edges and signs are equal. -/
private theorem eq_of_heq (hn : D.numCrossings = D'.numCrossings)
    (hk : D.numFreeCircles = D'.numFreeCircles) (he : HEq D.edge D'.edge)
    (hp : HEq D.isPositive D'.isPositive) : D = D' := by
  obtain ⟨⟨n, k, e, _, _⟩, p, _⟩ := D
  obtain ⟨⟨n', k', e', _, _⟩, p', _⟩ := D'
  simp only at hn hk he hp
  subst hn hk
  obtain rfl := _root_.eq_of_heq he
  obtain rfl := _root_.eq_of_heq hp
  rfl

/-- Oriented labelled codes are relabellings of each other, directions respected, exactly when the
codes with fixed slots read from them are isomorphic. -/
theorem isIso_toLinkDiagram_iff {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} :
    (P.toLinkDiagram o).IsIso (P'.toLinkDiagram o') ↔ IsoCarrying P P' o.out o'.out := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e, r, hv, ho⟩ := exists_isIsoVia_of_isIso_toLinkDiagram h
    exact ⟨hv.1, e, r, hv.2.1, hv.2.2, fun c i => ho (c, i)⟩
  · obtain ⟨hl, e, r, he, hov, hdir⟩ := h
    exact IsIsoVia.isIso_toLinkDiagram (e := e) (r := r) ⟨hl, he, hov⟩ fun d => hdir d.1 d.2

/-- Planar oriented codes are isomorphic exactly when the labelled codes read from them are
relabellings of each other that respect the directions. -/
theorem isIso_iff_isoCarrying (h : D.IsPlanar) (h' : D'.IsPlanar) :
    D.IsIso D' ↔ IsoCarrying (ofUnoriented D.toUnorientedDiagram h)
      (ofUnoriented D'.toUnorientedDiagram h') (ofLinkOrientation D h).out
      (ofLinkOrientation D' h').out := by
  rw [← isIso_toLinkDiagram_iff, toLinkDiagram_ofUnoriented, toLinkDiagram_ofUnoriented]

/-! ### Signs, writhe and reversal -/

variable (P : PD) (o : P.Orientation)

/-- The sign of a crossing of the code read from an oriented labelled code is the local writhe of
the crossing there. -/
theorem sign_toLinkDiagram (c : P.Crossing) : (P.toLinkDiagram o).sign c = P.sign o c := rfl

/-- Reversing every component of an oriented labelled code reverses the code read from it. -/
theorem reverse_toLinkDiagram {o' : P.Orientation} (ho : ∀ d, o'.out d = !o.out d) :
    P.toLinkDiagram o' = (P.toLinkDiagram o).reverse := by
  have hs : ∀ x : Fin P.numCrossings × Fin 4,
      P.slotDart o' x = P.slotDart o (x.1, x.2 + 2) := by
    rintro ⟨c, s⟩
    refine Prod.ext rfl ?_
    have key : ∀ (b a₀ a₁ : Bool) (t : Fin 4),
        (bif b then (bif !a₀ then (2 : ZMod 4) else 0) else (bif !a₁ then 3 else 1)) +
          (ZMod.finEquiv 4) t =
        (bif b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) +
          (ZMod.finEquiv 4) (t + 2) := by decide
    show (bif P.oddOver c then (bif o'.out (c, 0) then (2 : ZMod 4) else 0) else
      (bif o'.out (c, 1) then 3 else 1)) + (ZMod.finEquiv 4) s = _
    rw [ho, ho]
    exact key _ _ _ s
  refine eq_of_heq rfl rfl (heq_of_eq (Equiv.ext fun x => ?_)) (heq_of_eq (funext fun c => ?_))
  · apply (P.slotDart o').injective
    have h2 : ∀ y : Fin P.numCrossings × Fin 4, P.slotDart o' (y.1, y.2 - 2) = P.slotDart o y :=
      fun y => (hs _).trans (congrArg (fun i => P.slotDart o (y.1, i)) (sub_add_cancel y.2 2))
    exact (P.slotDart_toLinkDiagram_edge o' x).trans ((congrArg P.edge (hs x)).trans
      ((P.slotDart_toLinkDiagram_edge o _).symm.trans (h2 _).symm))
  · show ((o'.out (c, 0) == o'.out (c, 1)) != P.oddOver c) =
      ((o.out (c, 0) == o.out (c, 1)) != P.oddOver c)
    rw [ho, ho]
    cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl

/-! ### Plane diagrams and projections -/

variable {P o} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E E' : PlaneDiagram n}

/-- A link has at most one vertical projection. -/
theorem eq_of_isProjectionOf (h : E.IsProjectionOf L) (h' : E'.IsProjectionOf L) : E = E' := by
  have he : ∀ i t, E i t = E' i t := fun i t => (h.1 i t).trans (h'.1 i t).symm
  refine PlaneDiagram.ext he fun i t => ⟨fun ho => ?_, fun ho => ?_⟩
  · obtain ⟨j, u, hu, hne⟩ := E.isOver_crossing ho
    exact (h'.2 i j t u (by rwa [← he, ← he]) hne).2 ((h.2 i j t u hu hne).1 ho)
  · obtain ⟨j, u, hu, hne⟩ := E'.isOver_crossing ho
    exact (h.2 i j t u (by rwa [he, he]) hne).2 ((h'.2 i j t u hu hne).1 ho)

/-- The oriented code `D` is the code of the plane diagram `E`: it is planar and, as a labelled code
with directions, it is read off `E` in the sense of `Diagram.PD.Presents`. -/
def IsCodeOf (D : Canon.LinkDiagram) (E : PlaneDiagram n) : Prop :=
  ∃ h : D.IsPlanar, (ofUnoriented D.toUnorientedDiagram h).Presents (ofLinkOrientation D h) E

/-- **Projections agree.** An oriented code is the vertical projection of a link exactly when it is
the code of the plane diagram that is the vertical projection of the link. -/
theorem isProjectionOf_toPeriodOne_iff :
    D.IsProjectionOf L.toPeriodOne ↔ ∃ E : PlaneDiagram n, E.IsProjectionOf L ∧ IsCodeOf D E := by
  refine ⟨fun h => ?_, fun ⟨E, hE, h, h'⟩ => ?_⟩
  · have h' := h
    rw [← toLinkDiagram_ofUnoriented D h.isPlanar, isProjectionOf_toLinkDiagram_iff] at h'
    obtain ⟨E, hE, hP⟩ := h'
    exact ⟨E, hE, h.isPlanar, hP⟩
  · rw [← toLinkDiagram_ofUnoriented D h, isProjectionOf_toLinkDiagram_iff]
    exact ⟨E, hE, h'⟩

/-- The same for every link `M` of period one, the plane diagram being that of `M` run through with
period `2π`. -/
theorem isProjectionOf_iff {M : Canon.Link} : D.IsProjectionOf M ↔
    ∃ E : PlaneDiagram M.numComponents,
      E.IsProjectionOf (Knot.Link.ofPeriodOne M (Equiv.refl _)) ∧ IsCodeOf D E := by
  rw [← isProjectionOf_toPeriodOne_iff, Knot.Link.toPeriodOne_ofPeriodOne]

/-- The codes of a plane diagram are the codes that are projections of a link above it. -/
theorem isCodeOf_iff (hE : E.IsProjectionOf L) :
    IsCodeOf D E ↔ D.IsProjectionOf L.toPeriodOne := by
  rw [isProjectionOf_toPeriodOne_iff]
  exact ⟨fun h => ⟨E, hE, h⟩, fun ⟨E', hE', h⟩ => eq_of_isProjectionOf hE' hE ▸ h⟩

/-- The code read from an oriented labelled code is the code of a plane diagram exactly when the
labelled code is. -/
theorem isCodeOf_toLinkDiagram_iff : IsCodeOf (P.toLinkDiagram o) E ↔ P.Presents o E := by
  obtain ⟨L, hL⟩ := E.exists_isProjectionOf
  rw [isCodeOf_iff hL, isProjectionOf_toLinkDiagram_iff]
  exact ⟨fun ⟨E', hE', h⟩ => eq_of_isProjectionOf hE' hL ▸ h, fun h => ⟨E, hL, h⟩⟩

/-- Every plane diagram has a code. -/
theorem exists_isCodeOf (E : PlaneDiagram n) : ∃ D, IsCodeOf D E := by
  obtain ⟨P, o, h⟩ := exists_presents E
  exact ⟨_, isCodeOf_toLinkDiagram_iff.2 h⟩

/-- Every planar code is the code of a plane diagram. -/
theorem exists_planeDiagram (h : D.IsPlanar) : ∃ (n : ℕ) (E : PlaneDiagram n), IsCodeOf D E := by
  obtain ⟨n, -, E, hE, -⟩ := exists_isDiagramOf _ (ofLinkOrientation D h)
  exact ⟨n, E, h, hE⟩

/-- The codes of a plane diagram are isomorphic, and every code isomorphic to one of them is one. -/
theorem IsCodeOf.isIso_iff (h : IsCodeOf D E) : D.IsIso D' ↔ IsCodeOf D' E := by
  obtain ⟨L, hL⟩ := E.exists_isProjectionOf
  rw [isCodeOf_iff hL] at h ⊢
  exact ⟨h.of_isIso, h.isIso⟩

/-- **Writhes agree**: the writhe of the code of a plane diagram is the writhe of the diagram. -/
theorem IsCodeOf.writhe_eq (h : IsCodeOf D E) : D.writhe = E.writhe := by
  obtain ⟨h, hE⟩ := h
  rw [← hE.writhe_eq, ← writhe_toLinkDiagram, toLinkDiagram_ofUnoriented]

/-- Reversing an oriented code twice gives the code itself. -/
theorem reverse_reverse (D : Canon.LinkDiagram) : D.reverse.reverse = D := by
  have h : ∀ s : Fin 4, s + 2 + 2 = s ∧ s - 2 - 2 = s := by decide
  refine eq_of_heq rfl rfl (heq_of_eq (Equiv.ext fun x => ?_)) HEq.rfl
  show ((D.edge (x.1, x.2 + 2 + 2)).1, (D.edge (x.1, x.2 + 2 + 2)).2 - 2 - 2) = D.edge x
  rw [(h x.2).1, (h _).2]
  rfl

/-- **Reversals agree**: the reversed code is the code of the reversed plane diagram. -/
theorem isCodeOf_reverse_iff : IsCodeOf D.reverse E.reverse ↔ IsCodeOf D E := by
  have key : ∀ {D : Canon.LinkDiagram} {E : PlaneDiagram n}, IsCodeOf D E →
      IsCodeOf D.reverse E.reverse := by
    rintro D E ⟨h, hE⟩
    obtain ⟨o', ho'⟩ := (ofLinkOrientation D h).exists_reverse
    have h' := isCodeOf_toLinkDiagram_iff.2 (hE.reverse ho')
    rwa [reverse_toLinkDiagram _ _ ho', toLinkDiagram_ofUnoriented] at h'
  exact ⟨fun h => by simpa only [reverse_reverse, PlaneDiagram.reverse_reverse] using key h, key⟩

/-- **Local writhes agree.** Let the code `D` be placed by `strand` on a link whose vertical
projection is the plane diagram `E`. The sign of a crossing of `D` is the local writhe of `E` at the
point of the plane where the two strands of the crossing pass. -/
theorem localWrithe_eq_sign (hE : E.IsProjectionOf L)
    {strand : Fin D.numCrossings × Bool → Fin n × ℝ} (hD : D.IsProjectionVia L.toPeriodOne strand)
    (x : Fin D.numCrossings × Bool) :
    E.localWrithe (E (strand x).1 (2 * π * (strand x).2)) = D.sign x.1 := by
  obtain ⟨c, b⟩ := x
  obtain ⟨hs, hz, hp⟩ := hD.2.2.1 c
  have hmem : ∀ b, (strand (c, b)).2 ∈ Set.Ico (0 : ℝ) 1 := fun b =>
    ((hD.2.1 (strand (c, b))).1 ⟨(c, b), rfl⟩).1
  have he : E (strand (c, true)).1 (2 * π * (strand (c, true)).2) =
      E (strand (c, false)).1 (2 * π * (strand (c, false)).2) := (shadow_eq_shadow_iff hE).1 hs
  have hne : ¬ SameParam (strand (c, true)).1 (strand (c, false)).1
      (2 * π * (strand (c, true)).2) (2 * π * (strand (c, false)).2) := fun h =>
    Bool.noConfusion (congrArg Prod.snd
      (hD.1 (eq_of_sameParam_two_pi_mul (hmem true) (hmem false) h)))
  have hb : E (strand (c, b)).1 (2 * π * (strand (c, b)).2) =
      E (strand (c, true)).1 (2 * π * (strand (c, true)).2) := by
    cases b
    · exact he.symm
    · rfl
  have hpos : D.isPositive c = true ↔
      0 < planeDet (deriv (E (strand (c, true)).1) (2 * π * (strand (c, true)).2))
        (deriv (E (strand (c, false)).1) (2 * π * (strand (c, false)).2)) := by
    rw [hp, planeCross_deriv_shadow hE]
    exact mul_pos_iff_of_pos_left (by positivity)
  rw [hb, E.localWrithe_of_over he hne ((hE.2 _ _ _ _ he hne).2 hz), Canon.LinkDiagram.sign]
  exact if_congr hpos.symm rfl rfl

end Published2.Links.Diagram
