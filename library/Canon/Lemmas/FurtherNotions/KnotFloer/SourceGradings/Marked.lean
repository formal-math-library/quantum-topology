/-
Marked Heegaard diagrams of a knot, and the Alexander grading of their generators.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Basic

/-!
# Marked Heegaard diagrams

A marked Heegaard diagram of a knot has the meridian among its upper circles, with a marked point on
it that is off all other circles.  The two basepoints are the ends of a short arc that crosses the
meridian at the marked point.  The relative `Spin^c` structures of the generators, which live on the
zero surgery, grade them: the Alexander grading of a generator is half the value of the first Chern
class of its structure on the capped Seifert surface.

Ozsváth and Szabó, *Holomorphic disks and knot invariants*, Sections 2.2 and 2.3.

## Main definitions

* `FurtherNotions.KnotFloer.IsMarkedDiagram D z K`: a marked diagram of the knot `K`.
* `FurtherNotions.KnotFloer.HasAlexanderGrading D z i x`: the Alexander grading of the generator `x`.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- The diagram `D` with second basepoint `z` is a *marked Heegaard diagram* of the knot `K`: a
diagram of `K` with two basepoints in which one of the upper circles is a meridian with a marked
point, off all lower circles, and `D.basepoint` and `z` lie on its two sides there, up to moves off
all circles. -/
structure IsMarkedDiagram (D : AnalyticDiagram o) (z : D.Surface) (K : Knot.Link (𝓡 3) Y 1) :
    Prop where
  /-- With the two basepoints it is a diagram of the knot. -/
  isKnotDiagram : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K
  /-- The basepoints lie on the two sides of the meridian at the marked point. -/
  exists_mark : ∃ (i : Fin (D.genus + 1 - 1)) (s : Circle) (ε : ℤˣ),
    D.upper i s ∉ circleSet D.lower ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      besideCurve (D.upper i) s ((ε : ℤ) * r) ∈
          connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ D.basepoint ∧
        besideCurve (D.upper i) s (-((ε : ℤ) * r)) ∈
          connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ z

/-- The generator `x` of the marked diagram `D` with second basepoint `z` has the *Alexander
grading* `i`: the first Chern class of its relative `Spin^c` structure, a structure of the zero
surgery, has the value `2 i` on the capped Seifert surface.  For the knot `κ(L)` of a link every
generator in a torsion structure has exactly one (`existsUnique_hasAlexanderGrading`), whatever the
zero surgery. -/
def HasAlexanderGrading (D : AnalyticDiagram o) (z : D.Surface) (i : ℤ) (x : D.Generator) : Prop :=
  ∃ (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀) (_ : CompactSpace Y₀)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀) (_ : IsManifold (𝓡 3) ∞ Y₀)
    (o₀ : Manifold.Orientation (𝓡 3) Y₀) (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
    (D₀ : AnalyticDiagram o₀) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ)
    (s : Manifold.VectorFieldClass (𝓡 3) Y₀),
    D₀.IsAdmissible ∧ IsZeroSurgery D z c D₀ e P ∧ HasRelativeClass D z c D₀ e x s ∧
      HasChernPairing o₀ D₀.lowerBody D₀.upperBody (fun i => D₀.inclusion ∘ D₀.lower i)
        (fun i => D₀.inclusion ∘ D₀.upper i) P s (2 * i)

end FurtherNotions.KnotFloer

end
