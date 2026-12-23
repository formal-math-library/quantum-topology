/-
The gauge orbits of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.PhaseAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes

/-!
# The constant data of a critical class on the flat three-torus

## Main result

* `TorusCube.exists_phase_of_isRepresentedBy`: the constant data of a critical class.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (equivalence_areGaugeEquivalent)

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β : ℝ}
  {a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- Points represent the same class only if they are gauge equivalent. -/
theorem areGaugeEquivalent_of_isRepresentedBy {c c' : BlownUp (FlatTorus 3)}
    (h : a.IsRepresentedBy _ _ _ c) (h' : a.IsRepresentedBy _ _ _ c') :
    AreGaugeEquivalent (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) c c' := by
  obtain ⟨hc, rfl⟩ := h
  obtain ⟨hc', h⟩ := h'
  have h2 := (equivalence_areGaugeEquivalent (he := isLocalFrameOn_torus)
    (u := torusFrame (d := 3) 0) (torusFrame_ne_zero 0)).comap
      (Subtype.val : {c // IsCriticalPoint isLocalFrameOn_torus (torusFrame 0)
        (cubePerturbation ν β) c} → _)
  exact h2.symm (h2.eqvGen_iff.1 (Quot.eqvGen_exact h))

/-- The constant data of a class are unique up to a phase. -/
theorem exists_phase_of_isRepresentedBy {m m' : Fin 3 → ℝ} {p p' : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (h : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
    (h' : a.IsRepresentedBy _ _ _ (cubePoint m' 0 p')) :
    m' = m ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ p' = p * phase z := by
  obtain ⟨g, hg, h1⟩ := areGaugeEquivalent_of_isRepresentedBy h h'
  obtain ⟨z, hz, -, hm, -, hp'⟩ := exists_phase_of_gauge hp hg h1
  exact ⟨hm, z, hz, hp'⟩

end FurtherTheory.TorusCube
