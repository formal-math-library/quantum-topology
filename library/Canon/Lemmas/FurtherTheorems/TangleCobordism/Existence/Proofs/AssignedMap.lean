import Canon.Bridge.Proofs.KhovanovRozansky.SaddleClass
import Canon.Bridge.Proofs.KhovanovRozansky.ShownSteps

/-!
# A step has an assigned map on every matching that it makes

An isotopy of the plane, a birth, a death or a saddle of link diagrams that is realised by a
cobordism has an assigned map on every matching made by it.  For a saddle the two arcs inside must
exchange their ends, which a matching made by the step alone does not tell.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isLocallyAssignedMap_of_underlies`: given a dressed step.
* `FurtherTheorems.TangleCobordism.isDressedClass_of_isRealizedBy`: a cobordism gives a dressed step.
* `FurtherTheorems.TangleCobordism.exists_isLocallyAssignedMap_of_isMadeBy`: given a cobordism.
-/

noncomputable section

open Canon.Bridge.KhovanovRozansky
open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {s : Knot.MovieStep X Y}
  {L : DiscMatching X Y}

/-- Matched factors of which one is an arc are arcs with matched ends. -/
theorem exists_arc_of_mem_positions (hL : L.IsMadeBy s) {r : L.marking.Position}
    {r' : L.marking'.Position} (h : r' ∈ L.positions r)
    (ha : (∃ j, r = .inr (.inl j)) ∨ ∃ j', r' = .inr (.inl j')) :
    ∃ j j', r = .inr (.inl j) ∧ r' = .inr (.inl j') ∧
      (L.marking'.linkArcs.get j').1 ∈ L.marks (L.marking.linkArcs.get j).1 ∧
      (L.marking'.linkArcs.get j').2 ∈ L.marks (L.marking.linkArcs.get j).2 := by
  obtain ⟨hk, he, -⟩ := hL.2.2.1 _ _ h
  rcases r with c | j | q <;> rcases r' with c' | j' | q' <;> first | cases hk | skip
  · simp at ha
  · simp only [LinkMarking.ends, List.forall₂_cons] at he
    exact ⟨j, j', rfl, rfl, he.1, he.2.1⟩
  · simp at ha

/-- Arcs that start at matched marks and end at marks that are not matched lie inside. -/
theorem positions_eq_none_of_exchange (hL : L.IsMadeBy s) {x y v : L.marking.MarkVar}
    {x' v' : L.marking'.MarkVar} (hx : x' ∈ L.marks x) (hv : v' ∈ L.marks v) (hne : y ≠ v)
    {j : Fin L.marking.linkArcs.length} {j' : Fin L.marking'.linkArcs.length}
    (e : L.marking.linkArcs.get j = (x, y)) (e' : L.marking'.linkArcs.get j' = (x', v')) :
    L.positions (.inr (.inl j)) = none ∧ L.positions.symm (.inr (.inl j')) = none := by
  constructor <;> refine Option.eq_none_iff_forall_not_mem.2 fun r h => ?_
  · obtain ⟨_, k, ⟨⟩, rfl, h₁, h₂⟩ := exists_arc_of_mem_positions hL h (.inl ⟨j, rfl⟩)
    rw [e] at h₁ h₂
    obtain rfl : k = j' := L.marking'.source_injective
      ((Option.mem_unique h₁ hx).trans (congrArg Prod.fst e').symm)
    rw [e'] at h₂
    exact hne (L.marks.inj h₂ hv)
  · obtain ⟨k, _, rfl, ⟨⟩, h₁, h₂⟩ := exists_arc_of_mem_positions hL (L.positions.mem_iff_mem.1 h)
      (.inr ⟨j', rfl⟩)
    rw [e'] at h₁ h₂
    obtain rfl : k = j := L.marking.source_injective
      ((L.marks.inj h₁ hx).trans (congrArg Prod.fst e).symm)
    rw [e] at h₂
    exact hne (L.marks.inj h₂ hv)

/-- A step without a Reidemeister move that underlies a dressed step has an assigned map on every
matching made by it. -/
theorem exists_isLocallyAssignedMap_of_underlies (hn : 0 < n)
    {μ : Canon.LinkHomology.DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
    (hμ : μ.Underlies s) (hk : s.kind ≠ .reidemeister) (hL : L.IsMadeBy s)
    (hx : s.kind = .saddle → ∃ (x : Fin 4 → L.marking.MarkVar) (x' : Fin 4 → L.marking'.MarkVar),
      (∀ i, x' i ∈ L.marks (x i)) ∧
      (x 3, x 0) ∈ L.marking.linkArcs ∧ (x 1, x 2) ∈ L.marking.linkArcs ∧
      (x' 1, x' 0) ∈ L.marking'.linkArcs ∧ (x' 3, x' 2) ∈ L.marking'.linkArcs ∧
      x 3 ≠ x 1 ∧ x 0 ≠ x 2) :
    ∃ g, L.IsLocallyAssignedMap n s.kind g := by
  obtain ⟨m, m', σ, τ, α, h₁, h₂, h₃, h₄, h₅, rfl⟩ := exists_eq_discMatching L hL.1 hL.2.1
    fun r r' h => ⟨(hL.2.2.1 r r' h).1, (hL.2.2.1 r r' h).2.1⟩
  have hL₁ := isMadeBy_dress_inverse (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅)
    hμ hk hL
  refine exists_isLocallyAssignedMap_of_isMadeBy_dress_inverse hn μ hμ.1 hL hL₁ fun h => ?_
  obtain ⟨x, x', hxx, e₁, e₂, e₁', e₂', hne, hne'⟩ := hx h
  obtain ⟨j₁, e₁⟩ := List.get_of_mem e₁
  obtain ⟨j₂, e₂⟩ := List.get_of_mem e₂
  obtain ⟨j₁', e₁'⟩ := List.get_of_mem e₁'
  obtain ⟨j₂', e₂'⟩ := List.get_of_mem e₂'
  obtain ⟨hj₁, hj₂'⟩ := positions_eq_none_of_exchange hL (hxx 3) (hxx 2) hne' e₁ e₂'
  obtain ⟨hj₂, hj₁'⟩ := positions_eq_none_of_exchange hL (hxx 1) (hxx 0) hne'.symm e₂ e₁'
  have hj : j₁ ≠ j₂ := fun h => hne (congrArg Prod.fst (e₁.symm.trans (h ▸ e₂)))
  replace h := hμ.1.trans h
  obtain ⟨S, T, pre, step, post⟩ := μ
  cases step with
  | saddle D b =>
    exact hasExchangedArcs_dress hL₁.1.2.2.1 hj hj₁ hj₂ hj₁' hj₂' hxx e₁ e₂ e₁' e₂'
  | _ => exact nomatch h

/-- The class of a cobordism that realises an isotopy of the plane, a birth, a death or a saddle is
that of a dressed step that underlies it. -/
theorem isDressedClass_of_isRealizedBy (hn : 0 < n) {F : Knot.Frame X} {G : Knot.Frame Y}
    {E : Knot.LinkCobordism F.link G.link} (hE : s.IsRealizedBy F G E)
    (hk : s.kind ≠ .reidemeister) : IsDressedClass s (frameClass hn F G E) := by
  unfold Knot.MovieStep.IsRealizedBy at hE
  cases h : s.kind <;> rw [h] at hE
  · exact hE.isDressedClass hn h
  · exact absurd h hk
  · exact hE.isDressedClass hn h
  · exact hE.isDressedClass hn h
  · exact isDressedClass_frameClass_of_isSaddleStep hn h hE

/-- An isotopy of the plane, a birth, a death or a saddle that a cobordism realises has an assigned
map on every matching made by it. -/
theorem exists_isLocallyAssignedMap_of_isMadeBy (hn : 0 < n) {F : Knot.Frame X} {G : Knot.Frame Y}
    {E : Knot.LinkCobordism F.link G.link} (hE : s.IsRealizedBy F G E)
    (hk : s.kind ≠ .reidemeister) (hL : L.IsMadeBy s)
    (hx : s.kind = .saddle → ∃ (x : Fin 4 → L.marking.MarkVar) (x' : Fin 4 → L.marking'.MarkVar),
      (∀ i, x' i ∈ L.marks (x i)) ∧
      (x 3, x 0) ∈ L.marking.linkArcs ∧ (x 1, x 2) ∈ L.marking.linkArcs ∧
      (x' 1, x' 0) ∈ L.marking'.linkArcs ∧ (x' 3, x' 2) ∈ L.marking'.linkArcs ∧
      x 3 ≠ x 1 ∧ x 0 ≠ x 2) :
    ∃ g, L.IsLocallyAssignedMap n s.kind g :=
  have ⟨_, hμ, _⟩ := isDressedClass_of_isRealizedBy hn hE hk
  exists_isLocallyAssignedMap_of_underlies hn hμ hk hL hx

end FurtherTheorems.TangleCobordism

end
