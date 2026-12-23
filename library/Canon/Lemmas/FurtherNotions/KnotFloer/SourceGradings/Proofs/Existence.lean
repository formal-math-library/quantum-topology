/-
The knot of every link has a marked diagram with a zero surgery.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.AdmissibleFrame
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.SeifertMap
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroSurgery

/-!
# Marked diagrams with a zero surgery

The knot of a link in the three-sphere has a Seifert framed tube.  Its frame gives an admissible
marked diagram of the knot and an admissible diagram of the zero surgery, in which every generator
of the first has a closest one.  So the source gradings are defined for the knot of every link.

## Main results

* `FurtherNotions.KnotFloer.exists_isZeroSurgery`: the two diagrams.
-/

open scoped Manifold ContDiff
open Metric Set HeegaardFloer Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

/-- The manifold of the knot of a link is compact and connected if that of the link is. -/
theorem IsKnotification.compactSpace_connectedSpace {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {l : ℕ}
    {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l}
    {o' : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o' K o L) :
    ∀ [CompactSpace X] [ConnectedSpace X], CompactSpace Y ∧ ConnectedSpace Y := by
  induction h with
  | knot => exact ⟨‹_›, ‹_›⟩
  | join h _ ih =>
    intro _ _
    obtain ⟨_, _⟩ := h.compactSpace_connectedSpace
    exact ih

/-- **The knot of every link has an admissible marked diagram with an admissible zero surgery.** -/
theorem exists_isZeroSurgery {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    (h : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ (D : AnalyticDiagram o) (z : D.Surface) (Y₀ : Type) (_ : TopologicalSpace Y₀)
      (_ : T2Space Y₀) (_ : CompactSpace Y₀) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀)
      (_ : IsManifold (𝓡 3) ∞ Y₀) (o₀ : Manifold.Orientation (𝓡 3) Y₀)
      (c : Fin (D.genus + 1 - 1) → Circle → D.Surface) (D₀ : AnalyticDiagram o₀)
      (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ),
      D.IsAdmissible ∧ D₀.IsAdmissible ∧
        IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
          (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
          (fun _ => D.inclusion z) K ∧
        IsZeroSurgery D z c D₀ e P := by
  obtain ⟨T, hT, u, hu⟩ := h.exists_isSeifertMap
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨_, _⟩ := h.compactSpace_connectedSpace
  obtain ⟨D, F, hl, hc, hw, hA, hD⟩ := exists_admissibleFrame hT hu
  obtain ⟨Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hA₀, hZ⟩ :=
    exists_isZeroSurgery_of_frame D F hl (fun i => congrArg range (congrFun hc i)) hw hA
  exact ⟨D, F.zPoint, Y₀, _, ‹_›, ‹_›, _, ‹_›, o₀, c, D₀, e, P, hA, hA₀, hD, hZ⟩

end FurtherNotions.KnotFloer

end
