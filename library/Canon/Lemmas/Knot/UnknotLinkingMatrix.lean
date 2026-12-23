import Canon.Lemmas.Knot.UnknotFraming
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

/-!
# The linking matrix of the flat unknot

## Main results

* `FramedUnlink.isLinkingMatrix_unknot`: the flat round unknot has linking matrix `0`.
-/

namespace FramedUnlink

/-- The flat round unknot has linking matrix `0`: its framing is that of the plane. -/
theorem isLinkingMatrix_unknot : FramedLink.unknot.IsLinkingMatrix 0 :=
  ⟨UnknotFramingModel.isFramingNumber_unknot,
    fun j k hjk => (hjk (Subsingleton.elim (α := Unit) j k)).elim⟩

end FramedUnlink
