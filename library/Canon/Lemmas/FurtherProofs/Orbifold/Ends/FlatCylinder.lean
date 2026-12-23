/-
Flat connections on cylinders over orbifolds which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy

/-!
# Flat connections on cylinders

A flat connection on a three-orbifold is a flat connection on the cylinder over it.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.curvature_pathForm_eq_zero`
-/

open scoped Quaternion
open FurtherProofs.InstantonKnot (pathForm pathVelocity)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Flat connections on the slices** are flat connections on the cylinder. -/
theorem IsConnection.curvature_pathForm_eq_zero (hb : F.IsConnection b)
    (h0 : ∀ i j y, F.curvature b i j y = 0) (i j : Fin 4) (p : ℝ × N) :
    F.cylinder.curvature (pathForm fun _ => b) i j p = 0 := by
  have h1 (j : Fin 3) : F.cylinder.curvature (pathForm fun _ => b) 0 j.succ p = 0 := by
    rw [hb.path.curvature_pathForm_zero]
    simp [pathVelocity]
  refine Fin.cases (Fin.cases ?_ h1 j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact self_eq_neg.1 (F.cylinder.curvature_swap _ 0 0 p)
  · rw [curvature_swap, h1, neg_zero]
  · exact (F.curvature_cylinder_succ (hb.path.isConnection_pathForm.1.isDiffAt p) i j).trans
      (h0 i j p.2)

end FurtherProofs.Orbifold.QuaternionBundle
