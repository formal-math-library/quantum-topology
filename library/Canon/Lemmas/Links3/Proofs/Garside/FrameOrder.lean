import Canon.Lemmas.GarsideBaxter.Retraction.Words
import Canon.Published3.Garside.LengthOrder

/-!
# The order and the additive lists of a frame

The length of a frame of an interval is a length in the sense of `Published3.PrefixLE`, and the
order and the additive lists of the frame are those of this length.
-/

namespace Published3.Links.FrameOrder

open GarsideBaxter.Retraction

variable {W : Type*} [Group W] (F : Frame W)

/-- The order of a frame is the prefix order of its length. -/
theorem le_iff_prefixLE (x y : W) : F.Le x y ↔ PrefixLE F.len x y := Iff.rfl

/-- The exact lists of a frame are the lists on which its length is additive. -/
theorem exact_iff_isLengthAdditive (l : List W) : F.Exact l ↔ IsLengthAdditive F.len l := Iff.rfl

end Published3.Links.FrameOrder
