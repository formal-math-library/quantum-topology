import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain
import Canon.Lemmas.FloerAnalysis.NICE.Classify
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting

/-!
# Tori, nice diagrams, disks and point measures in the proofs on Heegaard Floer homology

The proofs on the chain complexes of pointed Heegaard diagrams have their own names for the torus
of the upper circles, for nice diagrams, for the disks of a continuation map and for the sum of
the coefficients at a crossing. They agree with the notions for surfaces with two families of
curves.

## Main results

* `Published3.Links.upperTorus_eq`
* `Published3.Links.isNiceForW_iff`
* `Published3.Links.discs_eq`
* `Published3.Links.vertexSum_dartValue`
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff

namespace Published3.Links

/-- The torus of the upper circles of a pointed diagram. -/
theorem upperTorus_eq (D : PointedDiagram) : TR.upperTorus D = torus (range ∘ D.upper) :=
  rfl

/-- A pointed diagram is nice for its basepoints exactly when its curves form a nice diagram. -/
theorem isNiceForW_iff (D : PointedDiagram) :
    BP.IsNiceForW D ↔ Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
  Iff.rfl

/-- The disks that solve the continuation equation of a family `K` of paths of almost complex
structures, the first argument being the time, form the continuation moduli space of the family
with its arguments exchanged. -/
theorem discs_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X)
    {Tα Tβ : Set X} {x y : X} (φ : WhitneyClass Tα Tβ x y) :
    Continuation.discs K Tα Tβ x y φ =
      continuationModuli 𝓘(ℝ, E) (fun s t => K t s) Tα Tβ x y φ :=
  rfl

/-- For a function constant on the regions of two families of curves on a Riemann surface, the sum
of the four coefficients at the crossing of a dart is four times the point measure there. -/
theorem vertexSum_dartValue {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} {P : Cells.CurvePair S d} {f : S → ℤ} (hf : P.IsRegionConstant f) (e : P.Dart) :
    (DartMap.vertexSum P.dartMap (P.dartValue f) e : ℚ) =
      4 * pointMeasureAt (P.circles false) (P.circles true) f e.1 := by
  rw [Cells.CurvePair.pointMeasureAt_eq hf, mul_div_cancel₀ _ four_ne_zero, Int.cast_inj]
  obtain ⟨p, j⟩ := e
  let F : ZMod 4 → ℤ := fun i => P.dartValue f (p, i)
  refine Eq.trans ?_ (Fin.sum_univ_four F).symm
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
  · rfl
  · change F 1 + F 2 + F 3 + F 0 = F 0 + F 1 + F 2 + F 3
    ring
  · change F 2 + F 3 + F 0 + F 1 = F 0 + F 1 + F 2 + F 3
    ring
  · change F 3 + F 0 + F 1 + F 2 = F 0 + F 1 + F 2 + F 3
    ring

end Published3.Links
