/-
Values of the parity of the intersection form.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.Examples
import Canon.Lemmas.HandleCalculus.KirbyMove.ParityInvariant

/-!
# Values of the parity of the intersection form

* `HandleCalculus.MoveWitness.not_moveEquivalent_unknot_one`: the unknot with an odd framing, as
  for the projective plane, is related neither to the empty diagram nor to a cancelling pair.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.MoveWitness

open KirbyDiagram

/-- The empty diagram has even form. -/
theorem even_empty : ParityInvariant.Even empty := fun _ _ =>
  Fin.sum_univ_zero _

/-- The unknot has the parity of its framing. -/
theorem even_unknot_iff (f : ℤ) : ParityInvariant.Even (unknot f) ↔ (f : ZMod 2) = 0 := by
  constructor
  · intro h
    have hy : ParityInvariant.IsCycle (unknot f) fun _ => 1 :=
      ⟨fun _ hd => hd.elim, fun _ hd => hd.elim⟩
    have h' : ∑ _k : Fin 1, (1 : ZMod 2) * (f : ZMod 2) = 0 := h _ hy
    simpa using h'
  · intro hf y _
    simp [ParityInvariant.square, unknot, ofUndotted, hf]

/-- The unknot with an odd framing is not related to the empty diagram. -/
theorem not_moveEquivalent_unknot_empty {f : ℤ} (hf : (f : ZMod 2) ≠ 0) :
    ¬ MoveEquivalent (unknot f) empty := fun h =>
  hf ((even_unknot_iff f).1 ((ParityInvariant.even_iff_of_moveEquivalent h).2 even_empty))

/-- The unknot with framing `1` is related neither to the empty diagram, nor to the unknot with
framing `0`. -/
theorem not_moveEquivalent_unknot_one :
    ¬ MoveEquivalent (unknot 1) empty ∧ ¬ MoveEquivalent (unknot 1) (unknot 0) := by
  refine ⟨not_moveEquivalent_unknot_empty (by decide), fun h => ?_⟩
  exact absurd ((even_unknot_iff 1).1 ((ParityInvariant.even_iff_of_moveEquivalent h).2
    ((even_unknot_iff 0).2 Int.cast_zero))) (by decide)

end HandleCalculus.MoveWitness
