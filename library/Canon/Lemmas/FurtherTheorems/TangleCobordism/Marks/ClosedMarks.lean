/-
The marks of a frame of a movie of tangles on its closed frame.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Box
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Carrier
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Close
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Plane

/-!
# The marks of a closed frame

A frame `G` of a movie of tangles is closed by the mirror image of a frame `F` with the same end
points.  The marks of the two frames are marks on the closed frame.

## Main definitions

* `FurtherTheorems.TangleCobordism.closedFrame`: the closed frame.
* `FurtherTheorems.TangleCobordism.IsClosedMarks`: the marks of the two frames on a link frame.
* `FurtherTheorems.TangleCobordism.exists_isClosedMarks`: the marks of the closed frame.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

open TangleB (proj familyDomain toDiagramSpace planeEquiv)

variable {k l a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {T : TangleB k l}

/-- The points of an arc in the open box come before its end. -/
theorem HasRays.lt_one_of_mem_openBox (h : HasRays T) {i : Fin k} {s : ℝ}
    (hs : T.arc i s ∈ TangleB.openBox T.width T.height) : s < 1 := by
  by_contra h1
  have h2 := h.stop i (s - 1) (by linarith)
  rw [add_sub_cancel] at h2
  obtain ⟨-, -, -, -, h3, h4⟩ := hs
  rw [h2] at h3 h4
  rcases rayPoint_height T.height_pos (height_arc_one T i) (s - 1) with h5 | h5 <;>
    rw [h5] at h3 h4 <;> linarith

/-- A marked diagram placed on a tangle is placed on curves of which the components of the tangle
are parts, and its marks are marks there. -/
theorem exists_placement {D : MarkedCode ε} {place : D.Mark → ℝ × ℝ × ℝ} (h : IsPlaced T D place) :
    ∃ (comp : D.code.Dart → Fin k ⊕ Fin l) (par : D.code.Dart → ℝ)
      (loop : Fin D.code.loops ≃ {j : Fin l // ∀ s, proj (T.circle j s) ∉ T.crossings})
      (hM : D.code.IsMarking D.orientation T comp par),
      (∀ q, place (D.marking.boundaryMark _ q) = T.curve (comp (.inr q)) (par (.inr q))) ∧
      ∀ {Q : Type} [AddAction ℝ Q] (C : TangleCoordinates k l Q), ∃ p,
        (C.placement hM loop).HasMarksAt D.marking p ∧
          ∀ y, ∃ x, ∃ s ∈ familyDomain x, T.curve x s = place y ∧ C.pt x s = p y := by
  obtain ⟨h1, -, -, comp, par, loop, hM, h2, h3, h4⟩ := h
  refine ⟨comp, par, loop, hM, h2, fun C => C.exists_hasMarksAt hM loop h2 (fun e => ?_) h4⟩
  obtain ⟨θ, hθ, h5⟩ := h3 e
  refine ⟨θ, hθ, fun r => ⟨(h5 r).1, fun i hi => ?_, (h5 r).2.1, (h5 r).2.2.2⟩⟩
  have h6 := (h5 r).2.2.1
  rw [hi] at h6
  exact (hasRays h1).lt_one_of_mem_openBox h6

variable {F G : Frame ε} {u v : Fin G.numArcs ≃ Fin F.numArcs}

/-- The frame `G` of a movie, closed by the mirror image of the frame `F`. -/
noncomputable abbrev closedFrame (he : EndsAgree F.tangle G.tangle u v) :=
  closeFrame (hasRays F.isPlaced.1) (hasRays G.isPlaced.1) he F.isPlaced.2.1 G.isPlaced.2.1

/-- The place of a mark of the frame `F` on its mirror image outside the box; the end points are
those of the box. -/
noncomputable def mirrorPlace (F : Frame ε) : F.diagram.Mark → ℝ × ℝ × ℝ
  | .inl q => F.place (.inl q)
  | .inr z => outerSpace F.tangle.height (F.place (.inr z))

/-- The link frame `K` shows the frame `G`, closed by the mirror image of the frame `F`.  Its marks
`M` are those of the two frames, at their places, and every component without crossings has a
mark. -/
structure IsClosedMarks {X : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {ι : Type*}
    [Finite ι] (M : PlacedMarks (framePlacement K) ι)
    (c : ClosureDatum F.diagram G.diagram M.linkMarking) : Prop where
  carrier_eq : K.link.carrier = toDiagramSpace '' (G.tangle.carrier ∪ exterior F.tangle)
  loopMarks_pos : ∀ j, 0 < M.linkMarking.loopMarks j
  link_mark₀ : ∀ z i θ, M.mark (M.linkIndex (c.mark₀ z)) = circlePoint i θ →
    K.link i θ = toDiagramSpace (mirrorPlace F z)
  link_mark₁ : ∀ y i θ, M.mark (M.linkIndex (c.mark₁ y)) = circlePoint i θ →
    K.link i θ = toDiagramSpace (G.place y)

/-- The marks of two frames are marks on the closed frame. -/
theorem exists_isClosedMarks (he : EndsAgree F.tangle G.tangle u v) :
    ∃ (M : PlacedMarks (framePlacement (closedFrame he)) (G.diagram.Mark ⊕ InnerMark F.diagram))
      (c : ClosureDatum F.diagram G.diagram M.linkMarking), IsClosedMarks M c := by
  obtain ⟨comp₀, par₀, loop₀, hm₀, hb₀, h₀⟩ := exists_placement F.isPlaced
  obtain ⟨comp, par, loop, hm, hb, h⟩ := exists_placement G.isPlaced
  obtain ⟨C, h1, h2⟩ := exists_cutFrame (hasRays F.isPlaced.1) (hasRays G.isPlaced.1) he
    F.isPlaced.2.1 G.isPlaced.2.1 hm₀ hm loop₀ loop
  obtain ⟨p₀, h3, h4⟩ := h₀ (outerCoordinates u v G.numCircles F.numCircles)
  obtain ⟨p, h5, h6⟩ := h (innerCoordinates u v G.numCircles F.numCircles)
  rw [← h1] at h3
  rw [← h2] at h5
  refine ⟨C.marks h3 h5, (C.closureDarts h3 h5 F.isPlaced.2.2.1 G.isPlaced.2.2.1).datum,
    carrier_closeLink (hasRays F.isPlaced.1) (hasRays G.isPlaced.1) he,
    (C.closureDarts h3 h5 F.isPlaced.2.2.1 G.isPlaced.2.2.1).marked, ?_, ?_⟩
  · intro z i θ hi
    replace hi := hi.symm.trans (C.mark_linkIndex_mark₀ h3 h5 z)
    rcases z with q | z
    · have h7 : C.inner.dart (.inr q) =
          innerPoint F.numCircles u v (comp (.inr q)) (par (.inr q)) := by rw [h2]; rfl
      have h8 := (closeLink_innerPoint (hasRays F.isPlaced.1) (hasRays G.isPlaced.1) he
        F.isPlaced.2.1 G.isPlaced.2.1 (TangleCoordinates.par_mem hm _) (hi.trans h7)).1
      refine h8.trans (congrArg _ ?_)
      show _ = F.place (F.diagram.marking.boundaryMark _ q)
      rw [hb₀]
      obtain ⟨j, ⟨-, e1, e2, -, e3, e4⟩ | ⟨-, e1, e2, -, e3, e4⟩⟩ := he.exists_end hm₀ hm q <;>
        rw [e1, e2, e3, e4]
      · exact he.start j
      · exact he.stop j
    · obtain ⟨x, s, hs, h7, h8⟩ := h4 (.inr z)
      rw [mirrorPlace, ← h7]
      exact (closeLink_outerPoint (hasRays F.isPlaced.1) (hasRays G.isPlaced.1) he F.isPlaced.2.1
        G.isPlaced.2.1 hs (hi.trans h8.symm)).1
  · intro y i θ hi
    obtain ⟨x, s, hs, h7, h8⟩ := h6 y
    rw [← h7]
    exact (closeLink_innerPoint (hasRays F.isPlaced.1) (hasRays G.isPlaced.1) he F.isPlaced.2.1
      G.isPlaced.2.1 hs (hi.symm.trans ((C.mark_linkIndex_mark₁ h3 h5 y).trans h8.symm))).1

end FurtherTheorems.TangleCobordism
