/-
Doubly pointed diagrams of knots with analytic data on winding frames.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingFrameExists

/-!
# Diagrams of knots

The lower circles and the cores of a winding frame of a knot, with the basepoints on the two
sides of the meridian, carry analytic data as soon as the complex structure has no sphere through
their generators.  They are then a diagram of the three-sphere with analytic data and a second
basepoint of the knot, of positive genus.  So every knot has one.

## Main results

* `KnotFloer.SurgeryFormula.exists_knotDiagram_of_isKnotDiagramOf`: the diagram of a frame.
* `KnotFloer.SurgeryFormula.exists_isSecondBasepoint`: every knot has such a diagram.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ}

/-- **The diagram of a frame.**  With analytic data and a complex structure without spheres
through its generators, the pair of the lower circles and the cores is a diagram with analytic
data, with `z` as a second basepoint of the knot. -/
theorem exists_knotDiagram_of_isKnotDiagramOf
    (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf (Manifold.sphereOrientation 3)
      (fun _ => F.zPoint) K)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0)
    (A : AnalyticData ((F.tripleW a b).pair 0 2 (by decide))) :
    ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) d 1 H₁ H₂
        (fun i : Fin (d + 1 - 1) => ι ∘ F.lower i) (fun i : Fin (d + 1 - 1) => ι ∘ F.core i)
        (fun _ => ι F.wPoint) ι),
      IsSecondBasepoint K (analyticDiagramOfData (w := F.wPoint) hc hs A.exists_isNearlySymmetric
        A.meetsEveryRegion (A.w_mem (0 : Fin 1)) A.disjoint_closure) F.zPoint := by
  obtain ⟨H₁, H₂, ι, hc, hk⟩ := hK
  refine ⟨H₁, H₂, ι, hc, ?_⟩
  have e : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ![x] = fun _ : Fin 1 => x := fun x =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  unfold IsSecondBasepoint
  rw [e, e]
  exact hk

/-- **Every knot has a diagram of positive genus with analytic data.** -/
theorem exists_isSecondBasepoint
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧ IsSecondBasepoint K D z := by
  obtain ⟨T, -, -, S, _, _, _, _, d, F, hK, hs, -, -⟩ := exists_windingFrame_surgeries K
  obtain ⟨A⟩ := Diag.nonempty_analyticData ((F.tripleW 0 0).pair 0 2 (by decide))
  obtain ⟨H₁, H₂, ι, hc, h⟩ := exists_knotDiagram_of_isKnotDiagramOf (hK 0 0) hs A
  exact ⟨_, _, F.μ.pos, h⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
