/-
The primitive along a line is the homotopy operator of the product with the line.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.LinePrimitive
import Canon.Published3.Manifold.LineHomotopy

/-!
# Primitives along one line

The proof of the extension of a diagram invariant integrates a form on the cylinder over a manifold
in the direction of time after restricting it to the manifold, and pulls the result back to the
cylinder.  As the unit vector of time is already inserted, neither step changes the form, and the
primitive is the homotopy operator.

## Main results

* `Published3.Links.LineHomotopy.linePrimitive_eq`
-/

open MeasureTheory
open scoped Manifold ContDiff

namespace Published3.Links.LineHomotopy

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

/-- Inserting the unit vector of time, restricting to the space and pulling back to the product
with the line is inserting this vector. -/
theorem timeInsertion_compContinuousLinearMap (w : (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (Manifold.timeInsertion E q w).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ) =
      w.curryLeft (0, 1) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := Manifold.linePrimitive_eq_timeIntegral.apply_cons_add_smul.{u, 0, 0} w 1 (0, 1)
    (fun i => ((v i).1, 0)) fun i => (v i).2
  have hv : (fun i => ((v i).1, (0 : ℝ)) + (v i).2 • ((0 : E), (1 : ℝ))) = v :=
    funext fun i => Prod.ext (by simp) (by simp)
  rw [one_smul, one_smul, hv] at h
  exact h.symm

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The primitive of a form along the line is the value of the homotopy operator. -/
theorem linePrimitive_eq [IsManifold I ∞ M]
    (T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ) (a : ℝ) :
    Manifold.linePrimitive T a = Published3.lineHomotopy I a T := by
  funext p
  let L : (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.fst ℝ E ℝ)
  let L' : ((E × ℝ) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)
  have hL : AntilipschitzWith _ L := L'.lipschitz.to_rightInverse fun w => rfl
  let g : ℝ → E [⋀^Fin q]→L[ℝ] ℝ := fun t =>
    Manifold.timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from T (p.1, t))
  show L (∫ t in a..p.2, g t) = ∫ t in a..p.2,
    (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from T (p.1, t)).curryLeft (0, 1)
  rw [intervalIntegral, map_sub, ← L.integral_comp_comm' hL, ← L.integral_comp_comm' hL]
  exact intervalIntegral.integral_congr fun t _ => timeInsertion_compContinuousLinearMap _

end Published3.Links.LineHomotopy
