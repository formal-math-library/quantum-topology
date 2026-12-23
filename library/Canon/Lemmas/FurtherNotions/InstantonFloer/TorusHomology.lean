/-
The instanton homology of the flat three-torus without perturbation.
-/
import Canon.InstantonFloer.Admissible.Complex
import Canon.Lemmas.InstantonFloer.Admissible.TorusClasses
import Canon.Lemmas.FurtherNotions.InstantonFloer.TorusTrajectories

/-!
# The instanton homology of the flat three-torus

On the flat three-torus with a marked circle and without perturbation there are no trajectories of
index one.  So the differential is zero, and the homology has dimension two, one for each generator,
for every orientation data.

## Main results

* `FurtherNotions.InstantonFloer.count_torus_eq_zero`: all numbers of trajectories are zero.
* `FurtherNotions.InstantonFloer.finrank_homology_torus`: **the dimension of the homology**.
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb InstantonFloer.Admissible InstantonFloer.Admissible.TorusModel

noncomputable section

namespace FurtherNotions.InstantonFloer

section Zero

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} {d : OrientationData a}

/-- Where the differential is zero the homology has one dimension for each generator. -/
theorem finrank_homology_of_eq_zero (h : d.differential = 0) :
    finrank ℂ d.homology = Nat.card a.CriticalClass := by
  have hB : boundariesIn d.differential = ⊥ := eq_bot_iff.2 fun z ⟨v, hv⟩ =>
    Subtype.ext (hv.symm.trans (by rw [h]; rfl))
  have hK : LinearMap.ker d.differential = ⊤ := by rw [h, LinearMap.ker_zero]
  refine (Submodule.quotEquivOfEqBot _ hB).finrank_eq.trans ?_
  rw [hK, finrank_top]
  simp [finrank, Nat.card]

end Zero

section Torus

variable {h : IsGoodUpTo metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle) 5}
  (d : OrientationData (data h))

/-- All counts of trajectories of the flat torus are zero. -/
theorem count_torus_eq_zero (x y) : d.count x y = 0 := by
  rw [OrientationData.count, OrientationData.signedCount, trajectories_torus_eq_empty d x y odd_one,
    image_empty]
  exact finsum_mem_empty

/-- The differential of the flat torus is zero. -/
theorem differential_torus_eq_zero : d.differential = 0 := by
  refine Finsupp.lhom_ext fun x c => ?_
  simp [OrientationData.differential, operatorOfMatrix, count_torus_eq_zero]

/-- **The homology of the flat torus** has dimension two. -/
theorem finrank_homology_torus : finrank ℂ d.homology = 2 :=
  (finrank_homology_of_eq_zero (differential_torus_eq_zero d)).trans (card_criticalClass h)

end Torus

end FurtherNotions.InstantonFloer
