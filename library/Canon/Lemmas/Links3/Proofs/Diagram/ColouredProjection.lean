import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Links3.Proofs.Diagram.ComponentColouring
import Canon.Lemmas.Links3.Proofs.Diagram.MarkedProjection
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ColouredProjection
import Canon.Published3.Diagram.ColouredDiagram

/-!
# Coloured codes of coloured links

A code with coloured edges and free circles is a coloured projection of a link of period one when
it is a code of the link and every edge and every free circle has the colour of its component.  Then
it is planar, and the official code read from it, with these colours on its components, is a diagram
of the official coloured link.  Every link of period one is `L.toPeriodOne` for an official link
`L`, by `Knot.Link.toPeriodOne_ofPeriodOne`.

## Main results

* `Published3.Links.ColouredProjection.isColouredDiagramOf_iff`: a planar coloured code is a
  coloured projection of a link isotopic to a given one exactly when the official coloured code is a
  diagram of the given coloured link.
-/

open scoped Manifold
open Real Diagram Diagram.PD

namespace Published3.Links.ColouredProjection

/-- Two finite families with the same values, counted with multiplicity, differ by a bijection of
their indices. -/
theorem exists_equiv_of_map_eq {α β κ : Type*} [Fintype α] [Fintype β] {f : α → κ} {g : β → κ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    simpa [Fintype.card_subtype, Finset.card_def, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun a =>
    Equiv.ofFiberEquiv_map _ a⟩

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {κ : Type}

/-- A slot of a translated code is on the upper strand when its dart is. -/
theorem isUpper_eq (x : Fin P.numCrossings × Fin 4) :
    Canon.LinkDiagram.isUpper (D := P.toLinkDiagram o) x = P.isOver (P.slotDart o x) := by
  rw [isOver_slotDart]
  obtain ⟨c, s⟩ := x
  fin_cases s <;> rfl

/-- A coloured code is a coloured projection of a link with the plane diagram `D` exactly when the
code is read off `D` with the colours of the components of the link. -/
theorem isColouredProjection_iff (hD : D.IsProjectionOf L) [C : (P.toLinkDiagram o).Colouring κ]
    {χ : P.Component → κ} (hχ : ∀ x, C.colour x = χ (P.componentOf (P.slotDart o x)))
    (hχ' : ∀ k, C.circleColour k = χ (P.loopComponent k)) (f : Fin n → κ) :
    (P.toLinkDiagram o).IsColouredProjection L.toPeriodOne f ↔
      ∃ comp par, ∃ e : P.Component ≃ Fin n, P.IsMarking o D comp par ∧
        (∀ d, e (P.componentOf d) = comp d) ∧ ∀ a, χ a = f (e a) := by
  constructor
  · rintro ⟨hE, v, hlist, hv, hsign, hcol, hcirc⟩
    let W : Finset (Fin n) := Canon.Link.unvisited v
    have hW : ∀ i : Fin n, i ∈ W ↔ ∀ x, ((v x).1 : Fin n) ≠ i := fun i => Canon.Link.mem_unvisited
    have hcirc' : (Finset.univ : Finset (Fin P.loops)).val.map (fun k => χ (P.loopComponent k)) =
        W.val.map f := Eq.trans (congrArg (Finset.univ.val.map ·) (funext hχ').symm) hcirc
    have hfree : (P.toLinkDiagram o).numFreeCircles =
        Nat.card {i : Fin L.toPeriodOne.numComponents // ∀ x, (v x).1 ≠ i} := by
      refine Eq.trans ?_ (Canon.Link.card_unvisited v)
      have h : P.loops = W.card := by
        rw [← Finset.card_val, ← Multiset.card_map f, ← hcirc', Multiset.card_map, Finset.card_val,
          Finset.card_fin]
      exact h
    obtain ⟨V, hV⟩ := MarkedProjection.exists_visits hE hlist hv hfree hsign
    have hm := isMarking_strand hD V
    have hun : ∀ i : Fin n, i ∈ W ↔ ∀ t, D i t ∉ D.crossings := fun i => by
      rw [← forall_strand_ne_iff hD V i, hW]
      refine forall_congr' fun x => not_congr ?_
      rw [(hV x).1]
    obtain ⟨g, hg⟩ : ∃ g : Fin P.loops ≃ {i : Fin n // i ∈ W},
        ∀ k, f (g k) = χ (P.loopComponent k) := by
      refine exists_equiv_of_map_eq (g := fun i : {i : Fin n // i ∈ W} => f i) (hcirc'.trans ?_)
      exact (Multiset.attach_map_val' W.val f).symm
    obtain ⟨e, he, he'⟩ := IsMarking.exists_componentEquiv_of_loops hm
      (g.trans (Equiv.subtypeEquivRight hun))
    refine ⟨_, _, e, hm, he, ?_⟩
    rintro (q | k)
    · induction q using Quotient.inductionOn with | _ d => ?_
      obtain ⟨x, rfl⟩ := (P.slotDart o).surjective d
      exact (hχ x).symm.trans ((hcol x).trans (congrArg f ((hV _).1.trans
        ((congrArg (fun b => (V.strand (x.1, b)).1) (isUpper_eq x)).trans
          (he (P.slotDart o x)).symm))))
    · exact (hg k).symm.trans (congrArg f (he' k).symm)
  · rintro ⟨comp, par, e, hm, he, hf⟩
    obtain ⟨-, V, hV⟩ := (isMarking_iff_exists_visits hD).1 hm
    have h : (P.toLinkDiagram o).IsProjectionVia L.toPeriodOne V.strand :=
      ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩
    refine ⟨V.isProjectionOf, V.strand, h.isCrossingList V.generic, h.followsOrder, V.positive,
      fun x => ?_, ?_⟩
    · exact (hχ x).trans ((hf _).trans (congrArg f ((he _).trans
        ((congrArg Prod.fst (hV (P.slotDart o x))).symm.trans
          (congrArg (fun b => (V.strand (x.1, b)).1) (isUpper_eq x).symm)))))
    · let j : Fin P.loops ↪ Fin n := ⟨fun k => e (P.loopComponent k), fun k k' h =>
        Sum.inr_injective (e.injective h)⟩
      let W : Finset (Fin n) := Canon.Link.unvisited V.strand
      have hW : Finset.univ.map j = W := by
        ext i
        obtain ⟨a, rfl⟩ := e.surjective i
        have hi : e a ∈ W ↔ ∀ x, ((V.strand x).1 : Fin n) ≠ e a := Canon.Link.mem_unvisited
        rw [hi, Finset.mem_map]
        constructor
        · rintro ⟨k, -, hk⟩ ⟨c, b⟩ hx
          let d : P.Dart := P.slotDart o (c, if b then 1 else 0)
          have hb : P.isOver d = b := by
            rw [isOver_slotDart]
            cases b <;> rfl
          have hd : e (P.componentOf d) = e (P.loopComponent k) :=
            (he d).trans ((congrArg Prod.fst (hV d)).symm.trans
              ((congrArg (fun b' => (V.strand (c, b')).1) hb).trans (hx.trans hk.symm)))
          exact Sum.inl_ne_inr (e.injective hd)
        · intro h
          rcases a with q | k
          · induction q using Quotient.inductionOn with | _ d => ?_
            exact absurd ((congrArg Prod.fst (hV d)).trans (he d).symm) (h _)
          · exact ⟨k, Finset.mem_univ _, rfl⟩
      have : (Finset.univ : Finset (Fin P.loops)).val.map C.circleColour = W.val.map f := by
        rw [← hW, Finset.map_val, Multiset.map_map]
        exact congrArg (Finset.univ.val.map ·) (funext fun k => (hχ' k).trans (hf _))
      exact this

/-- A code with the colours of the components of an official code is a coloured projection of a link
isotopic to `L` exactly when the official code is a coloured diagram of `L`. -/
theorem isColouredDiagramOf_iff_of_eq {D : Canon.LinkDiagram} (e : P.toLinkDiagram o = D)
    [C : D.Colouring κ] {χ : P.Component → κ}
    (hχ : ∀ (h : (Fin P.numCrossings × Fin 4) = (Fin D.numCrossings × Fin 4)) x,
      C.colour (cast h x) = χ (P.componentOf (P.slotDart o x)))
    (hχ' : ∀ (h : Fin P.loops = Fin D.numFreeCircles) k,
      C.circleColour (cast h k) = χ (P.loopComponent k)) (f : Fin n → κ) :
    IsColouredDiagramOf P o χ ⟨L, f⟩ ↔
      ∃ L', L.IsotopicB L' ∧ D.IsColouredProjection L'.toPeriodOne f := by
  subst e
  constructor
  · rintro ⟨D, comp, par, e, ⟨L', hL, hD⟩, hm, he, hf⟩
    exact ⟨L', hL, (isColouredProjection_iff hD (hχ rfl) (hχ' rfl) f).2
      ⟨comp, par, e, hm, he, hf⟩⟩
  · rintro ⟨L', hL, h⟩
    obtain ⟨D, hD, -⟩ := isProjectionOf_toLinkDiagram_iff.1 h.1
    obtain ⟨comp, par, e, hm, he, hf⟩ := (isColouredProjection_iff hD (hχ rfl) (hχ' rfl) f).1 h
    exact ⟨D, comp, par, e, ⟨L', hL, hD⟩, hm, he, hf⟩

/-- The code of a coloured projection is planar. -/
theorem isPlanar {D : Canon.LinkDiagram} [D.Colouring κ] {M : Canon.Link}
    {f : Fin M.numComponents → κ} (h : D.IsColouredProjection M f) : D.IsPlanar :=
  h.1.isPlanar

/-- **Coloured codes of coloured links.**  Let `D` be a planar code with coloured edges and free
circles.  The official diagram read from it, with the same colours on its components, is a diagram
of a coloured link exactly when `D` is a coloured projection of an isotopic link, run with period
one, with the same colours. -/
theorem isColouredDiagramOf_iff (D : Canon.LinkDiagram) (h : D.IsPlanar) [C : D.Colouring κ]
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (f : Fin n → κ) :
    IsColouredDiagramOf (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h)
        (ComponentColouring.colouringEquiv D h κ C) ⟨L, f⟩ ↔
      ∃ L', L.IsotopicB L' ∧ D.IsColouredProjection L'.toPeriodOne f := by
  refine isColouredDiagramOf_iff_of_eq (toLinkDiagram_ofUnoriented D h) (fun _ x => ?_)
    (fun _ k => rfl) f
  have hx : (ofUnoriented D.toUnorientedDiagram h).slotDart (ofLinkOrientation D h) x = x :=
    Prod.ext rfl (zero_add ((ZMod.finEquiv 4) x.2))
  rw [hx]
  rfl

end Published3.Links.ColouredProjection
