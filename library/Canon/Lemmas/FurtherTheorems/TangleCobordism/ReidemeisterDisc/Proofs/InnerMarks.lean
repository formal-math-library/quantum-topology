/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingTranslate
import Canon.Bridge.Proofs.Knot.Movie.StrandPoints
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Inside

/-!
# Marks inside a disc read in a drawing

A mark of a frame that is alone on its way from one crossing to the next lies, in a drawing of a
relabelled diagram on the link of the frame, alone on an edge.  If the way lies over a region, so
does the edge.

## Main results

* `FurtherTheorems.TangleCobordism.exists_edgeInside_of_marks_eq_none`,
  `FurtherTheorems.TangleCobordism.exists_edgeInside_of_marks_symm_eq_none`.
-/

noncomputable section

open Set Diagram
open Canon (LinkDiagram)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching LinkMarking markAt relabelMark)
open Canon.Bridge.KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {D D' : LinkDiagram}
  {W : Set (ℝ × ℝ)}

/-- If the strand of a frame along a dart lies over a region, so does the edge at its slot in a
matched drawing. -/
theorem edgeInside_of_strand {ρ : (X.1.toLinkDiagram X.2).Relabelling D}
    {V : D.Drawing F.link.toPeriodOne} (hρ : F.toDrawing.IsMatched V ρ.crossing ρ.circle)
    {y : Fin X.1.numCrossings × Fin 4}
    (hs : ∀ z ∈ F.strand (X.1.slotDart X.2 y), coordPairL z ∈ W) :
    V.EdgeInside (ρ.crossing y.1, y.2) W := by
  intro p hp
  have ho : ∀ b, D.outSlot (ρ.crossing y.1) b = (X.1.toLinkDiagram X.2).outSlot y.1 b := fun b =>
    congrArg (fun s => if b = true then if s = true then 1 else 3 else 2) (ρ.isPositive_eq y.1)
  have hs' : ∀ b, V.strand (ρ.crossing y.1, b) = F.toDrawing.strand (y.1, b) := fun b => hρ.1 y.1 b
  have hp' : F.toDrawing.LiesOn (.inl y) p := by
    simpa only [LinkDiagram.Drawing.LiesOn, ho, hs'] using hp
  obtain ⟨z, hz, e⟩ := F.exists_mem_strand_of_liesOn hp'
  exact e ▸ hs z hz

variable {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {B : Set (EuclideanSpace ℝ (Fin 2))}

/-- A mark that is alone on the way between two crossings over a region is alone on an edge over it
in a matched drawing. -/
theorem IsAloneOver.exists_edgeInside {u : (toLinkMarking X.2 m).InternalMark}
    (h : IsAloneOver F m B (internalMarkEquiv X.2 m u)) (hB : ∀ z ∈ B, coordPairL z ∈ W)
    {ρ : (X.1.toLinkDiagram X.2).Relabelling D} {V : D.Drawing F.link.toPeriodOne}
    (hρ : F.toDrawing.IsMatched V ρ.crossing ρ.circle) :
    (∃ x, relabelMark ρ (LinkMarking.toMark (toLinkMarking X.2 m) u) = markAt D x ∧
      V.crossingPoint x.1 ∈ W ∧ V.EdgeInside x (closure W)) ∧
      ∀ v, LinkMarking.toMark (toLinkMarking X.2 m) v =
        LinkMarking.toMark (toLinkMarking X.2 m) u → v = u := by
  obtain ⟨d, hd, hdB, hs, h1⟩ := h
  rw [markLocation_internalMarkEquiv] at hd
  refine ⟨?_, fun v hv => (internalMarkEquiv X.2 m).injective (h1 _ ?_)⟩
  · rcases hu : LinkMarking.toMark (toLinkMarking X.2 m) u with y | f
    · rw [hu] at hd
      obtain rfl : X.1.slotDart X.2 y.1 = d := Sum.inl.inj hd
      refine ⟨(ρ.crossing y.1.1, y.1.2), (markAt_relabel ρ y (Or.inl rfl)).symm, ?_,
        fun p hp => subset_closure (edgeInside_of_strand hρ (fun z hz => hB z (hs hz)) p hp)⟩
      have h2 : V.crossingPoint (ρ.crossing y.1.1) = F.toDrawing.crossingPoint y.1.1 :=
        congrArg (fun p : Fin F.link.toPeriodOne.numComponents × ℝ =>
          F.link.toPeriodOne.shadow p.1 p.2) (hρ.1 y.1.1 true)
      have h3 := (congrArg F.toDrawing.crossingPoint (X.1.slotDart_fst X.2 y.1)).symm.trans
        (F.crossingPoint_toDrawing (X.1.slotDart X.2 y.1))
      exact (h2.trans h3) ▸ hB _ hdB
    · rw [hu] at hd
      cases hd
  · rw [markLocation_internalMarkEquiv, hv, hd]

variable {pre : (X.1.toLinkDiagram X.2).Relabelling D}
  {post : D'.Relabelling (Y.1.toLinkDiagram Y.2)} {V : D.Drawing F.link.toPeriodOne}
  {V' : D'.Drawing G.link.toPeriodOne}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅}

/-- If the marks of the first frame that are not matched are alone over a region, they lie alone on
edges over the region when the matching is seen through relabellings. -/
theorem exists_edgeInside_of_marks_eq_none
    (hpre : F.toDrawing.IsMatched V pre.crossing pre.circle) (hB : ∀ z ∈ B, coordPairL z ∈ W)
    (h : ∀ w, markMatching m m' τ w = none → IsAloneOver F m B w) :
    let L := DiagramMatching.dress pre.inverse post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    ∀ u, L.marks u = none → (∃ x, L.marking.toMark u = markAt D x ∧ V.crossingPoint x.1 ∈ W ∧
      V.EdgeInside x (closure W)) ∧ ∀ v, L.marking.toMark v = L.marking.toMark u → v = u := by
  let L₁ : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  intro L u hu
  obtain ⟨u, rfl⟩ := (DiagramMatching.preRelabelling pre.inverse L₁).mark.surjective u
  have hu' : L₁.marks u = none := (DiagramMatching.dress_marks_eq_none _ _ L₁ u).1 hu
  have h1 := (h (internalMarkEquiv X.2 m u) (markMatching_eq_none.2 (by
    rwa [Equiv.symm_apply_apply]))).exists_edgeInside hB hpre
  have h2 : ∀ v, L.marking.toMark ((DiagramMatching.preRelabelling pre.inverse L₁).mark v) =
      relabelMark pre (LinkMarking.toMark (toLinkMarking X.2 m) v) := fun v =>
    (DiagramMatching.toMark_preRelabelling _ _ L₁ v).trans (relabelMark_inverse_inverse pre _)
  refine ⟨h2 u ▸ h1.1, fun v hv => ?_⟩
  obtain ⟨v, rfl⟩ := (DiagramMatching.preRelabelling pre.inverse L₁).mark.surjective v
  rw [h2, h2] at hv
  exact congrArg _ (h1.2 v ((relabelMark pre).injective hv))

/-- Drawings matched by a relabelling are matched by its inverse. -/
theorem isMatched_inverse {E : LinkDiagram} {L : Canon.Link} {ρ : D.Relabelling E}
    {V : D.Drawing L} {W : E.Drawing L} (h : V.IsMatched W ρ.crossing ρ.circle) :
    W.IsMatched V ρ.inverse.crossing ρ.inverse.circle :=
  ⟨fun c b => (h.1 (ρ.crossing.symm c) b).symm.trans
      (congrArg (fun c => W.strand (c, b)) (ρ.crossing.apply_symm_apply c)),
    fun k => (h.2 (ρ.circle.symm k)).symm.trans
      (congrArg (fun k => (W.freeCircle k).1) (ρ.circle.apply_symm_apply k))⟩

/-- If the marks of the second frame that are not matched are alone over a region, they lie alone on
edges over the region when the matching is seen through relabellings. -/
theorem exists_edgeInside_of_marks_symm_eq_none
    (hpost : V'.IsMatched G.toDrawing post.crossing post.circle)
    (hB : ∀ z ∈ B, coordPairL z ∈ W)
    (h : ∀ w, (markMatching m m' τ).symm w = none → IsAloneOver G m' B w) :
    let L := DiagramMatching.dress pre.inverse post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    ∀ u, L.marks.symm u = none → (∃ x, L.marking'.toMark u = markAt D' x ∧
      V'.crossingPoint x.1 ∈ W ∧ V'.EdgeInside x (closure W)) ∧
        ∀ v, L.marking'.toMark v = L.marking'.toMark u → v = u := by
  let L₁ : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  intro L u hu
  obtain ⟨u, rfl⟩ := (DiagramMatching.postRelabelling post.inverse L₁).mark.surjective u
  have hu' : τ.symm u = none := (DiagramMatching.dress_marks_symm_eq_none _ _ L₁ u).1 hu
  have h1 := (h (internalMarkEquiv Y.2 m' u) (by
    rw [symm_markMatching]
    exact markMatching_eq_none.2 (by rwa [Equiv.symm_apply_apply]))).exists_edgeInside hB
    (isMatched_inverse hpost)
  have h2 : ∀ v, L.marking'.toMark ((DiagramMatching.postRelabelling post.inverse L₁).mark v) =
      relabelMark post.inverse (LinkMarking.toMark (toLinkMarking Y.2 m') v) := fun v =>
    DiagramMatching.toMark_postRelabelling _ _ L₁ v
  refine ⟨h2 u ▸ h1.1, fun v hv => ?_⟩
  obtain ⟨v, rfl⟩ := (DiagramMatching.postRelabelling post.inverse L₁).mark.surjective v
  rw [h2, h2] at hv
  exact congrArg _ (h1.2 v ((relabelMark post.inverse).injective hv))

end FurtherTheorems.TangleCobordism

end
