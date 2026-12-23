/-
The unknot on the diagram of genus zero of the three-sphere.
-/
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.FurtherNotions.KnotFloer.NonVanishing

/-!
# The unknot on the diagram of genus zero

The diagram of genus zero of the three-sphere has one generator and no disks.  With a second
basepoint it is a diagram of the unknot.

## Main results

* `FurtherNotions.KnotFloer.GenusZero.isAdmissible`, `FurtherNotions.KnotFloer.GenusZero.isKnotDiagram`: it
  is an admissible diagram of the unknot.
* `FurtherNotions.KnotFloer.GenusZero.free_integralHomology`: its homology over the integers is free.
* `FurtherNotions.KnotFloer.GenusZero.isRelativeGrading`: the gradings zero.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SphereDiagram

noncomputable section

namespace FurtherNotions.KnotFloer.GenusZero

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- **The diagram is admissible**: without circles a periodic domain is zero. -/
theorem isAdmissible : analyticDiagram.IsAdmissible := by
  have hc := analyticDiagram.isDiagram.complexStructure
  have : PreconnectedSpace analyticDiagram.Surface := inferInstanceAs
    (PreconnectedSpace (OnePoint ℂ))
  have hS := hc.range_eq ▸ isPreconnected_range hc.isEmbedding.continuous
  have h0 : ∀ γ : Fin 0 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Manifold3.circleSet γ = ∅ := fun γ => iUnion_of_empty _
  have h1 : ∀ {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {α β : Fin 0 → Circle → _},
      S \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) = S := by
    intro S α β
    rw [h0, h0, union_empty, sdiff_empty]
  intro f hf _ y hy
  have hx := hc.range_eq.subset (mem_range_self analyticDiagram.basepoint)
  refine (hf.1 _ (h1.symm.subset hx) y ?_).trans (hf.2.1 _ rfl)
  have hy' := h1.subset hy
  exact (congrArg (connectedComponentIn · _) h1).symm.subset
    (hS.subset_connectedComponentIn hx subset_rfl hy')

/-- **It is a diagram of the unknot**, with the second basepoint at infinity. -/
theorem isKnotDiagram : Manifold3.IsKnotDiagram analyticDiagram.genus 1 analyticDiagram.lowerBody
    analyticDiagram.upperBody (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i)
    (fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i)
    (fun _ => analyticDiagram.inclusion analyticDiagram.basepoint)
    (fun _ => analyticDiagram.inclusion OnePoint.infty) Knot.unknot.toSphere := by
  have h := SphereDiagram.isKnotDiagram (fun i => embed ∘ i.elim0) fun i => embed ∘ i.elim0
  have hc : ∀ q, (fun _ : Fin 1 => embed q) = ![embed q] := fun q => funext fun i => by
    fin_cases i; rfl
  rw [← hc, ← hc] at h
  exact h

/-- There is a coherent system of orientations. -/
theorem nonempty_orientations : Nonempty analyticDiagram.Orientations :=
  PointOrientation.nonempty_coherentOrientation_zeroDim
    (d := analyticDiagram.genus + 1 - 1) rfl _ _ _

/-- The diagram has one generator. -/
theorem nonempty_unique : Nonempty (Unique analyticDiagram.Generator) :=
  have : Subsingleton analyticDiagram.SymProduct := subsingleton_symmetricProduct (OnePoint ℂ)
  PointModel.nonempty_unique_generator (S := OnePoint ℂ) SymmetricProductSpace.mk _ _

/-- **The homology over the integers is free.** -/
theorem free_integralHomology (or : analyticDiagram.Orientations)
    (J : analyticDiagram.StructurePath) :
    Module.Free ℤ (analyticDiagram.integralHomology or J .hat univ) := by
  obtain ⟨hU⟩ := nonempty_unique
  have : Unique ↥(univ : Set analyticDiagram.Generator) :=
    { default := ⟨hU.default, trivial⟩, uniq := fun x => Subtype.ext (hU.uniq x.1) }
  obtain ⟨Φ, -, -⟩ := FlavourValues.exists_addEquiv (R := ℤ)
    (G := ↥(univ : Set analyticDiagram.Generator)) (L := Flavour.hat.levels)
    (c := fun x y => AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
      (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper) analyticDiagram.basepoint J
      x.1.1 y.1.1 fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O)
    fun x y n => ite_eq_left_iff.2 fun _ => finsum_eq_zero_of_forall_eq_zero fun φ =>
      if_neg fun h => not_hasClassMaslovIndex rfl φ ((h.1 1).2 rfl)
  exact Module.Free.of_equiv (M' := analyticDiagram.integralHomology or J .hat univ)
    Φ.symm.toIntLinearEquiv

/-- No disks are counted modulo two. -/
theorem hatDifferential_eq_zero (v : analyticDiagram.Surface) (J : analyticDiagram.StructurePath) :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
      (range ∘ analyticDiagram.upper) v J = 0 :=
  VanishingDifferential.linearCombination_diskCount_eq_zero J
    (fun _ _ φ => not_hasClassMaslovIndex rfl φ) fun _ _ φ => HasClassMultiplicity
      SymmetricProductSpace.mk (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper) v φ 0

/-- **The gradings** zero. -/
theorem isRelativeGrading (z : analyticDiagram.Surface) :
    IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk
      (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper) analyticDiagram.basepoint z 0
        0 := by
  have : Subsingleton analyticDiagram.SymProduct := subsingleton_symmetricProduct (OnePoint ℂ)
  have hμ := fun (x y : analyticDiagram.SymProduct) φ μ => (PointModel.hasClassMaslovIndex_iff
    (S := analyticDiagram.Surface) SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
      (range ∘ analyticDiagram.upper) (x := x) (y := y) φ μ).1
  have hn := fun p (x y : analyticDiagram.SymProduct) φ μ => (PointModel.hasClassMultiplicity_iff
    (S := analyticDiagram.Surface) SymmetricProductSpace.mk (a := range ∘ analyticDiagram.lower)
      (b := range ∘ analyticDiagram.upper) (x := x) (y := y) p φ μ).1
  refine ⟨fun x y φ μ n h h' => ?_, fun x y φ k l h h' => ?_⟩
  · rw [hμ _ _ φ μ h, hn _ _ _ φ n h']
    rfl
  · rw [hn _ _ _ φ k h, hn _ _ _ φ l h']
    rfl

end FurtherNotions.KnotFloer.GenusZero
