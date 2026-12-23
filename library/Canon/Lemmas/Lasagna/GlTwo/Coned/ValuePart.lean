/-
The quantum degree of the value of a diagram read through a frame.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Euler
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.ValuePart
import Canon.Lemmas.Lasagna.GlTwo.Reading.Value

/-!
# Degree of the value of a diagram

The cut surface of a reading through a frame has the Euler characteristic of the surface of the
diagram, so the value of such a reading raises the quantum degree by that characteristic.

## Main results

* `ConeSetup.sphereValue_mem_part`: the degree of the value.
-/

noncomputable section

namespace Lasagna.GlTwo.ConeSetup

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type}
  [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {F : BallFrame P D} {Tw : ι → Twist P} (X : ConeSetup F Tw)
  (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
  (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier)
  {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)

/-- **The value of a diagram raises the quantum degree by the Euler characteristic of its
surface.** -/
theorem sphereValue_mem_part (p : P) {d j : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m)
    (v : ∀ i, B.space (mirrorRound (L i)) (d i))
    (hv : ∀ i, v i ∈ B.part (mirrorRound (L i)) (d i) (j i)) :
    (X.toReading hfit hpole).sphereValue B Bp p e v ∈ B.part (mirrorRound T) m
      ((∑ i, j i) + AlgebraicTopology.eulerCharacteristic D.surface.carrier) := by
  obtain ⟨a, ha, h⟩ := ConedSurface.exists_sphereValue_mem_part B (X.toReading hfit hpole).ends Bp p
    orderRank_injective e
  rw [← X.eulerCharacteristic_cutSurface hfit hpole (a := a) ha zero_le_one]
  exact h j v hv

end Lasagna.GlTwo.ConeSetup

end
