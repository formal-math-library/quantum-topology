import Canon.Lemmas.Links2.Proofs.MarkedSurface.MulticurveLink
import Canon.Other.Proofs.Lemmas.Skein.MarkedBar
import Canon.Published2.MarkedSurface.MirrorLink

/-!
# The mirror image of a link in a marked surface

The proofs describe a link in a marked surface by curves with heights, and
`Canon.MarkedSurface.Link.reverse` changes the sign of all heights. On the official links, which
record the order of the strands, this is the official mirror image
`Published2.MarkedSurface.mirrorLink`.

## Main statements

* `Published2.Links.MarkedSurface.toMulticurveLink_reverse`
-/

open scoped Manifold

namespace Published2.Links.MarkedSurface

/-- **Mirror images of links.** For every link `L` in a marked surface, the official link of the
link with the opposite heights is the official mirror image of the official link of `L`. -/
theorem toMulticurveLink_reverse {S : Canon.MarkedSurface}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] (L : Canon.MarkedSurface.Link S) :
    toMulticurveLink L.reverse = Published2.MarkedSurface.mirrorLink (toMulticurveLink L) :=
  multicurveLink_ext rfl fun _ _ => exists_congr fun _ =>
    ⟨fun ⟨ha, hb, h⟩ => ⟨hb, ha, neg_le_neg_iff.1 h⟩,
      fun ⟨hb, ha, h⟩ => ⟨ha, hb, neg_le_neg_iff.2 h⟩⟩

end Published2.Links.MarkedSurface
