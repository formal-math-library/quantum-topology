import Canon.Lemmas.Links3.Proofs.Diagram.Flypes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.ExchangeFlype

/-!
# The flyped frame

In the proof of the flyping theorem a diagram is read from a surface that is cut along arcs into
polygons.  When turning over some of the polygons exchanges one half-twisted arc for another one,
`Canon.Flyping.Ribbon.IsExchange.flypedFrame` gives the code of the new diagram over the crossings
of the old one.  This code is obtained from the old one by an official flype.
-/

open Diagram.PD Published3.Links.UnorientedDiagram

namespace Published3.Links.FlypedFrame

open Canon.Flyping Canon.Flyping.Ribbon

variable {A : Type} [Finite A] {R : Canon.Flyping.Ribbon A} {g : A × Bool → Bool} {a a' : A}
  (h : R.IsExchange g a a') [Fintype (Mem R.twist)] [Fintype (Mem (R.switch g h.isSide).twist)]

include h in
/-- **The flyped frame.**  For a connected reduced planar diagram, the code of the flyped frame is
the code of the diagram after the exchange, up to a relabelling, and it is obtained from the old one
by an official flype. -/
theorem isFlype_flypedFrame (hp : R.frame.code.IsPlanar) (hc : R.frame.code.IsConnected)
    (hr : R.frame.code.IsReduced) :
    ∃ (hp₁ : (R.switch g h.isSide).frame.code.IsPlanar) (hp₂ : h.flypedFrame.code.IsPlanar),
      (ofUnoriented _ hp₁).Iso (ofUnoriented _ hp₂) ∧
        (ofUnoriented _ hp).IsFlype (ofUnoriented _ hp₂) := by
  have hf := h.isFlype hp hr
  have hp₂ : h.flypedFrame.code.IsPlanar := hf.isPlanar.2
  have hp₁ := h.isIso_code_flyped.isPlanar_iff.2 hp₂
  exact ⟨hp₁, hp₂, h.isIso_code_flyped.iso_ofUnoriented hp₁ hp₂,
    isFlype_ofUnoriented hc hr hp hp₂ hf⟩

end Published3.Links.FlypedFrame
