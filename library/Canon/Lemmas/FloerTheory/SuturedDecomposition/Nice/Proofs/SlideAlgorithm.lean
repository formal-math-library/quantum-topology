/-
A nice picture from a crossed stage.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Assembly
import Canon.Bridge.Proofs.Sutured.Nice.CrossedOfGenerator
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Exists
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.Slide

/-!
# A nice picture from a crossed stage

Fingers and slides are moves of stages, so the algorithm of Juhász, Theorem 6.4, ends at a stage
with a nice picture as soon as it has a stage whose circles are all crossed, for instance one with
a generator.

## Main results

* `FarFloer.Sutured.exists_nicePicture_of_isCrossed`,
  `FarFloer.Sutured.exists_nicePicture_of_generator`.
-/

noncomputable section

open Sutured Sutured.Nice
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- **A nice picture from a crossed stage.**  In a frame with a crossed stage some stage has an
admissible diagram with a nice picture, if moved surfaces keep the property. -/
theorem exists_nicePicture_of_isCrossed (hQ : IsMoveInvariant Q) (hγ : γ.IsBalanced)
    (s : Stage F Q) (hs : s.IsCrossed) :
    ∃ s' : Stage F Q, s'.diagram.IsAdmissible ∧ Nonempty (s'.diagram.NicePicture s'.cut) := by
  obtain ⟨s₁, hs₁⟩ := Stage.exists_isPolygonal (Stage.hasIsotopies hQ) s hs
  exact Stage.exists_nicePicture
    (fun s c _ _ h₁ h₂ h₃ => Stage.exists_finger (Stage.hasIsotopies hQ) c h₁ h₂ h₃)
    (fun s c _ _ h₁ h₂ h₃ => exists_stage_slide hQ hγ s c h₁ h₂ h₃) hs₁

/-- A stage with a generator is crossed, so it leads to a nice picture. -/
theorem exists_nicePicture_of_generator (hQ : IsMoveInvariant Q) (hγ : γ.IsBalanced)
    (s : Stage F Q) (hgen : Nonempty s.diagram.Generator) :
    ∃ s' : Stage F Q, s'.diagram.IsAdmissible ∧ Nonempty (s'.diagram.NicePicture s'.cut) :=
  exists_nicePicture_of_isCrossed hQ hγ s s.isCrossed_of_generator

end FarFloer.Sutured

end
