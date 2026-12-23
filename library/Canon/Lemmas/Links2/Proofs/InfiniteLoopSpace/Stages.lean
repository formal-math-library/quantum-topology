/-
The maps between the stages of an infinite loop space in the proofs are the official ones.
-/
import Canon.Lemmas.CobordismProgram.InfiniteLoop.Families
import Canon.Published2.InfiniteLoopStage

/-!
# The stages of an infinite loop space

The infinite loop space of a spectrum is the colimit of its stages `Ω^n E_n`.  The maps between the
stages and the maps from them to the infinite loop space in the proofs are the official ones.
-/

namespace Published2.Links.InfiniteLoopSpace

open CobordismProgram

/-- The class of a family of loops of the stage `n` in the infinite loop space is its image under
the official canonical map, for every spectrum and every stage. -/
theorem loopClass_eq (E : SequentialSpectrum.{0}) (n : ℕ) :
    loopClass E n = InfiniteLoopStage.toInfiniteLoop E n :=
  rfl

/-- The maps from each stage to the later ones are the official composite structure maps. -/
theorem loopStageTrans_eq (E : SequentialSpectrum.{0}) {p n : ℕ} (h : p ≤ n) :
    loopStageTrans E h = InfiniteLoopStage.stageMap E h :=
  rfl

end Published2.Links.InfiniteLoopSpace
