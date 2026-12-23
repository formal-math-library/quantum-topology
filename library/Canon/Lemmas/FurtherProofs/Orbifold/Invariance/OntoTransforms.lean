/-
Linearised problems which are onto, at gauge transforms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance

/-!
# Linearised problems which are onto, at gauge transforms

## Main result

* `FurtherProofs.Orbifold.Problem.IsLinearization.surjective_of_isGaugeEquivalent`: a linearised
  problem which is onto at a connection is onto at its gauge transforms.
-/

open Function MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem F.theory Λ Φ} {l : Λ} {A B : M → FormSpace}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}

/-- **A linearised problem which is onto** at a connection is onto at its gauge transforms. -/
theorem Problem.IsLinearization.surjective_of_isGaugeEquivalent (h : P.IsLinearization (l, A) L)
    (hL : Surjective L) (hP : P.IsGaugeInvariant) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (hAB : F.IsGaugeEquivalent A B) :
    Surjective (P.linearization (l, B)) := by
  obtain ⟨g, rfl⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB hAB
  have h1 := h.gaugeTransform hP hA g⁻¹
  rw [show (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 from funext fun x => inv_inv _] at h1
  rw [h1.linearization_eq]
  exact (Problem.conjugateValue Φ (g⁻¹).1).surjective.comp
    (hL.comp (Problem.conjugateVariation Λ g⁻¹).symm.surjective)

end FurtherProofs.Orbifold
