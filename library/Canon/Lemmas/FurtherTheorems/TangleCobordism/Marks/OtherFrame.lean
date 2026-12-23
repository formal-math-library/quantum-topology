/-
The marks of a frame on the closed frame of another one with the same curves.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.ClosedMarks
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.SameCurves

/-!
# The marks of a frame on another frame

If the tangles of two frames have the same curves, the marks of the first frame are also marks on
the closed frame of the second one.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isClosedMarks_of_isTangle`.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε}
  {u v : Fin H.numArcs ≃ Fin F.numArcs}

/-- The marks of a frame are marks on the closed frame of another frame with the same curves. -/
theorem exists_isClosedMarks_of_isTangle (he : EndsAgree F.tangle H.tangle u v)
    (h : H.IsTangle G.tangle) (hw : H.tangle.width = G.tangle.width)
    (hh : H.tangle.height = G.tangle.height) :
    ∃ (M : PlacedMarks (framePlacement (closedFrame he)) (G.diagram.Mark ⊕ InnerMark F.diagram))
      (c : ClosureDatum F.diagram G.diagram M.linkMarking), IsClosedMarks M c := by
  have h' : G.IsTangle H.tangle := h.imp' Equiv.symm fun e he i => by
    rw [he, Equiv.apply_symm_apply]
  obtain ⟨M, c, hc⟩ := exists_isClosedMarks (G := onTangle G H.tangle ⟨h', hw, hh⟩) he
  exact ⟨M, c, carrier_eq_of_isTangle h ▸ hc.carrier_eq, hc.loopMarks_pos, hc.link_mark₀,
    hc.link_mark₁⟩

end FurtherTheorems.TangleCobordism
