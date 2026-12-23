/-
A slide of dotted circles is a handle slide of the framed link.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.KirbyMove.BandSlide

/-!
# A dotted slide is a handle slide

## Main results

* `HandleCalculus.isHandleSlideAt_of_isDottedSlideAt`
-/

namespace HandleCalculus

/-- **A slide of dotted circles is a handle slide.** -/
theorem isHandleSlideAt_of_isDottedSlideAt {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : D'.dotted = e '' D.dotted) (h : D.IsDottedSlideAt D' e i j) :
    Kirby.IsHandleSlideAt e i j D.link D'.link := by
  obtain ⟨hij, hi, hj, hkeep, T, b, Δ, hlk, -, hbk, htube, -, -, hsum⟩ := h
  exact isHandleSlideAt_of_isBandSum hd hij hi hj hkeep T b hlk hbk htube hsum

end HandleCalculus
