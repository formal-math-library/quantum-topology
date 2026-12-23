/-
The pictures of the smoothings of a crossing: the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Skein.Marked.SmoothingCorners
import Canon.Published2.KauffmanBracket.Smoothing

/-!
# The pictures of the two smoothings

The proofs about marked surfaces draw the two smoothings of the standard crossing as two subsets of
the space, which are the official standard pictures of the smoothings.

## Main statements

* `Published2.Links.KauffmanBracket.smoothingPicture_eq_smoothingModel`
-/

namespace Published2.Links.KauffmanBracket

/-- **The pictures of the smoothings of a crossing in the proofs are the official ones**, for both
smoothings. -/
theorem smoothingPicture_eq_smoothingModel :
    Skein.MarkedBridge.smoothingPicture = Published2.KauffmanBracket.smoothingModel :=
  rfl

end Published2.Links.KauffmanBracket
