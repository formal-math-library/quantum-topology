/-
The column of the knot complex of a diagram of the sphere.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes

/-!
# The column of the knot complex of a diagram

At `U = 0` the complex of a doubly pointed diagram is its hat complex, in which a class counts when
it has multiplicity zero at the first basepoint, since a class has one index and one multiplicity.
So the normalisation of the Maslov grading makes the column `i = 0` a sphere line.

## Main results

* `KnotFloer.SurgeryFormula.constantPart_differential_of_isKnotComplex`: the complex at `U = 0`.
* `KnotFloer.SurgeryFormula.hasSphereColumn_of_isKnotComplex`: the sphere class of the column.
-/

open scoped Manifold ContDiff

open Metric (sphere)

noncomputable section

namespace KnotFloer.SurgeryFormula

open HeegaardFloer Set

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface} {J : D.StructurePath}
  {C : KnotComplex ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))}

/-- At `U = 0` the knot complex of a diagram is its hat complex. -/
theorem constantPart_differential_of_isKnotComplex (h : IsKnotComplex K D z J C) :
    FloerAnalysis.constantPart C.differential =
      IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J := by
  obtain ⟨P, F, hF⟩ := h
  have := C.finite_generator
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  have hw : ∀ j, D.basepoint ∉ range (D.lower j) ∧ D.basepoint ∉ range (D.upper j) := fun j =>
    DiagramClasses.basepoint_notMem D.isDiagram (fun _ _ => ⟨rfl, rfl⟩)
      (w' := fun _ => D.basepoint) (fun _ => rfl) 0 j
  rw [hF.differential_eq, FloerAnalysis.Grid.constantPart_minusDifferential_eq (M := C.maslov)
    fun x y φ μ nw hμ hnw => by
      rw [maslovDifference, Fin.sum_univ_one]
      exact hF.relative.1 x y φ μ (nw 0) hμ (hnw 0)]
  refine congrArg (Finsupp.linearCombination (ZMod 2))
    (funext fun x => finsum_congr fun y => congrArg _ (finsum_congr fun φ => ?_))
  refine @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr_right fun hμ => ⟨fun h => ((h.2 0).1 0).2 rfl, fun h0 => ?_⟩) rfl rfl
  have hn : ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n ↔ n = 0 := fun n =>
    ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (fun j => (hw j).1) (fun j => (hw j).2)
      hn h0, fun e => e ▸ h0⟩
  exact ⟨fun ν hν => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hν hμ,
    fun _ => ⟨hn, hn⟩⟩

/-- The column of the knot complex of a diagram carries a sphere class. -/
theorem hasSphereColumn_of_isKnotComplex (h : IsKnotComplex K D z J C) : HasSphereColumn C := by
  refine hasSphereColumn_of_isSphereHomology C ?_
  rw [constantPart_differential_of_isKnotComplex h]
  obtain ⟨P, F, hF⟩ := h
  exact hF.hat_homology

end KnotFloer.SurgeryFormula
