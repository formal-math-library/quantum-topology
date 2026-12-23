/-
Every knot in the three-sphere has a diagram that is read at both of its basepoints.
-/
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.KnotDiagramExists
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Proofs.Existence

/-!
# Diagrams of a knot with two readings

Every knot in the three-sphere has a diagram `(Σ, α, β, w, z)` with analytic data that mark both
basepoints.  So it has a diagram that is read at both of them, with a knot complex and a flip
equivalence of it.

## Main results

* `FurtherNotions.KnotFloer.HeegaardFlip.exists_diagram_isSecondReading`: every knot has a diagram that
  is read at both of its basepoints.
-/

open FloerAnalysis HeegaardFloer KnotFloer Set
open scoped Manifold
open Metric (sphere)

namespace FurtherNotions.KnotFloer.HeegaardFlip

/-- **Every knot has a diagram that is read at both of its basepoints**, with a knot complex and a
flip equivalence of it. -/
theorem exists_diagram_isSecondReading
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (w p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s : (sphereAt w).SpinClass)
      (n : FloerVertex (sphereAt w) .plus s)
      (m : FloerVertex (sphereAt p) .plus s) (z : n.diagram.Surface)
      (C : KnotComplex n.diagram.Generator), IsSecondReading m n ∧ n.diagram.inclusion z = p ∧
        IsKnotComplex K n.diagram z n.path C ∧ Nonempty (FlipEquivalence C) := by
  obtain ⟨E, z, hg, hK⟩ := SurgeryFormula.exists_isSecondBasepoint K
  have hz : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) E.genus 1 E.lowerBody
      E.upperBody (fun i => E.inclusion ∘ E.lower i) (fun i => E.inclusion ∘ E.upper i)
      (fun _ => E.inclusion z) E.inclusion :=
    { E.isDiagram with
      isPointed := (SurgeryFormula.isKnotDiagram_of_isSecondBasepoint hK).isPointed.2 }
  have hoff := DiagramClasses.basepoint_notMem E.isDiagram (fun _ _ => ⟨rfl, rfl⟩)
    (w' := fun _ => E.basepoint) (fun _ => rfl) 0
  have hoff' := DiagramClasses.basepoint_notMem hz (fun _ _ => ⟨rfl, rfl⟩)
    (w' := fun _ => z) (fun _ => rfl) 0
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses E.isDiagram fun _ _ => ⟨rfl, rfl⟩
  -- data that mark both basepoints
  obtain ⟨B, V, η, hB, hmeet, hV, hJ⟩ := Diag.exists_analyticData ha hb hab
    ((finite_singleton z).insert E.basepoint) (disjoint_left.2 fun q hq h => by
      obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h <;> rcases hq with rfl | rfl
      exacts [(hoff k).1 hk, (hoff' k).1 hk, (hoff k).2 hk, (hoff' k).2 hk])
  obtain ⟨J, ha, hJ, m, C, h, hC, hflip⟩ := exists_isSecondReading
    (D := { E with
      marked := B
      nearDiagonal := V
      metric := η
      exists_isNearlySymmetric := hJ
      meetsEveryRegion := hmeet
      basepoint_mem_marked := hB (Or.inl rfl)
      disjoint_closure := hV }) hg hK (hB (Or.inr rfl))
    (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)
  exact ⟨_, _, _, _, m, z, C, h, rfl, hC, hflip⟩

end FurtherNotions.KnotFloer.HeegaardFlip
