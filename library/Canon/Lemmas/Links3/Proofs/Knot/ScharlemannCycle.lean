import Canon.Lemmas.Links3.Proofs.Manifold3.ScharlemannFace
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.CycleFace
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.NoMonogon

/-!
# Scharlemann cycles of a knot and its surgery dual

`Canon.GordonLuecke.SurgeryPair.ScharlemannCycle` is a disc on a level of a knot in the
three-sphere, whose rim runs along the trace of a level of the dual knot and whose corners lie
between two neighbouring points of the dual knot.  An official Scharlemann cycle in the labelled
graph in which the two levels meet is such a disc.  As two knots in the three-sphere have neither
kind of cycle, the discs exist exactly if there is an official cycle.

## Main results

* `Published3.Links.ScharlemannCycle.nonempty_scharlemannCycle`: official cycles are discs.
* `Published3.Links.ScharlemannCycle.nonempty_scharlemannCycle_iff`: the agreement.
-/

namespace Published3.Links.ScharlemannCycle

open Canon.GordonLuecke

variable {S : SurgeryPair} {L : S.GoodLevels} (D : L.Drawing)

/-- An official Scharlemann cycle in the labelled graph drawn on the level of the knot gives a
Scharlemann cycle of the proof. -/
theorem nonempty_scharlemannCycle {p : ℕ} {v : ZMod p → ZMod L.level.points.card}
    {i : ZMod (S.framing.natAbs * L.dualLevel.points.card)}
    (h : (ScharlemannFace.toKnot D.knotMap).IsScharlemannCycle
      (D.knotDraw.cornerRegion D.knotMap) Set.univ v i) :
    Nonempty (S.ScharlemannCycle L.level L.dualLevel) := by
  obtain ⟨hp0, -, hv, -, hsign, hedge, hface⟩ := h
  have : NeZero p := ⟨hp0⟩
  have hp : 1 < p := by
    by_contra hp
    obtain rfl : p = 1 := by omega
    obtain ⟨c, hc, hcr⟩ := D.exists_ne_cornerRegion_eq_knot (v 0, i)
    obtain ⟨k, rfl⟩ := (hface c).1 hcr
    exact hc (congrArg (v · , i) (Subsingleton.elim k 0))
  refine D.nonempty_scharlemannCycle hp hv (fun k => ?_) hedge hface
  exact (by decide : ∀ a b : Bool, (if a then 1 else -1 : ℤˣ) = (if b then 1 else -1) → a = b) _ _
    (hsign k)

/-- **The agreement.**  There is a Scharlemann cycle of the proof exactly if the labelled graph has
an official one; in fact there is neither. -/
theorem nonempty_scharlemannCycle_iff : Nonempty (S.ScharlemannCycle L.level L.dualLevel) ↔
    ∃ (p : ℕ) (v : ZMod p → ZMod L.level.points.card)
      (i : ZMod (S.framing.natAbs * L.dualLevel.points.card)),
      (ScharlemannFace.toKnot D.knotMap).IsScharlemannCycle
        (D.knotDraw.cornerRegion D.knotMap) Set.univ v i :=
  ⟨fun ⟨C⟩ => ((SurgeryPair.isEmpty_scharlemannCycle _ _).false C).elim,
    fun ⟨_, _, _, h⟩ => nonempty_scharlemannCycle D h⟩

end Published3.Links.ScharlemannCycle
