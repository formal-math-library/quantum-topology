/-
The first Reidemeister move from the round circle to the diagram of the unknot with one positive
crossing, with directions.
-/
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.Diagram.Reidemeister

/-!
# The curl of the diagram of the unknot with one positive crossing

The diagram `LinkPoly.KauffmanWitness.kink` with its orientation `kinkOrientation` is the round
circle, directed either way, with a positive curl added by a first Reidemeister move.
-/

namespace LinkPoly

namespace KauffmanWitness

open Diagram

/-- The orientation of the crossingless diagram of `k` circles in which the circles are directed
as `dir` says. -/
def unlinkOrientation (k : ℕ) (dir : Fin k → Bool) : (unlink k).Orientation :=
  ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, dir⟩

/-- Erasing the crossing of the diagram of the unknot with one positive crossing leaves the round
circle. -/
theorem erasesVia_kink :
    kink.ErasesVia [(0 : Fin 1)] (unlink 1) (fun x => x.elim0) (fun x => x.elim0) :=
  ⟨by decide, fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-- The diagram of the unknot with one positive crossing is the round circle with a curl added by
a first Reidemeister move. -/
theorem isOrientedMove_unknot_kink (dir : Fin 1 → Bool) :
    PD.IsOrientedMove (.inl (false, true)) ⟨unknot, unlinkOrientation 1 dir⟩
      ⟨kink, kinkOrientation⟩ :=
  ⟨((0 : Fin 1), (0 : ZMod 4)), by decide, by decide, by decide, fun x => x.elim0,
    fun x => x.elim0, erasesVia_kink, fun x => x.elim0⟩

end KauffmanWitness

end LinkPoly
