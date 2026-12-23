/-
Diagrams of knots in the three-sphere in the Floer proofs and the official ones.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.DiagramData
import Canon.Lemmas.FloerAnalysis.MINUS.Assembly

/-!
# Diagrams of knots in the three-sphere

The proof that the minus complex of a knot is invariant works with diagrams with analytic data of
the three-sphere and a second basepoint, and says with `FloerAnalysis.MinusLaws.IsDiagramOfKnot`
which of them are diagrams of a knot.  These are the official diagrams `Manifold3.IsKnotDiagram` of
the knot with one basepoint of each kind, exactly those with smooth circles in general position on a
smooth Heegaard surface with a complex structure.

## Main statements

* `Published2.Links.SphereKnotDiagram.isDiagramOfKnot_iff`.
* `Published2.Links.SphereKnotDiagram.exists_isDiagramOfKnot_iff`.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.MinusLaws
open scoped Manifold ContDiff

open Metric (sphere)

namespace Published2.Links.SphereKnotDiagram

variable {K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A diagram `D` with analytic data of the three-sphere and a second basepoint `z` are a diagram of
the knot `K` exactly when the handlebodies, circles and basepoints of `D` with the point `z` form an
official diagram of `K` with one basepoint of each kind. -/
theorem isDiagramOfKnot_iff (D : SphereDiagram) (z : D.Surface) :
    IsDiagramOfKnot D z K ↔ Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K :=
  Iff.rfl

/-- **The diagrams of the proofs.**  Handlebodies `H₁` and `H₂` of the three-sphere with circles `α`
and `β` and basepoints `w` and `z` come from a diagram of the knot `K` in the sense of the proofs
exactly when they form an official diagram of `K` whose Heegaard surface has a complex structure for
which the circles are smooth and in general position. -/
theorem exists_isDiagramOfKnot_iff {g : ℕ} {H₁ H₂ : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {α β : Fin (g + 1 - 1) → Circle → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {w z : ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    (∃ (D : SphereDiagram) (z' : D.Surface), IsDiagramOfKnot D z' K ∧ D.genus = g ∧
      D.lowerBody = H₁ ∧ D.upperBody = H₂ ∧ (fun i => D.inclusion ∘ D.lower i) ≍ α ∧
      (fun i => D.inclusion ∘ D.upper i) ≍ β ∧ D.inclusion D.basepoint = w ∧ D.inclusion z' = z) ↔
    Manifold3.IsKnotDiagram g 1 H₁ H₂ α β (fun _ => w) (fun _ => z) K ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (ι : S → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g 1 H₁ H₂ α β (fun _ => w) ι := by
  constructor
  · rintro ⟨D, z', h, rfl, rfl, rfl, hα, hβ, rfl, rfl⟩
    obtain rfl := eq_of_heq hα
    obtain rfl := eq_of_heq hβ
    exact ⟨h, D.Surface, inferInstance, inferInstance, inferInstance, D.inclusion, D.isDiagram⟩
  · rintro ⟨h, S, _, _, _, ι, hι⟩
    obtain ⟨D, rfl, rfl, rfl, rfl, hα, hβ⟩ :=
      FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram hι
    obtain rfl := eq_of_heq hα
    obtain rfl := eq_of_heq hβ
    have hz : z ∈ range D.inclusion := by
      rw [D.isDiagram.complexStructure.range_eq]
      exact (h.isPointed.2.basepoint_mem 0).1
    obtain ⟨z', rfl⟩ := hz
    exact ⟨D, z', h, rfl, rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩

end Published2.Links.SphereKnotDiagram
