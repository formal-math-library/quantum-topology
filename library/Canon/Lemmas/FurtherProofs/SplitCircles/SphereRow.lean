/-
Small circles beside the Hopf link of two great circles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Flat
import Canon.Lemmas.FurtherProofs.SplitCircles.RowBump
import Canon.Lemmas.FurtherProofs.SplitCircles.SpherePoint

/-!
# Circles in a row in the 3-sphere

The two complex coordinates of the 3-sphere vanish on two great circles.  A change of one of them
off these circles gives a function that vanishes also on small circles in a row.

## Main definitions and results

* `FurtherProofs.SplitCircles.rowMap`: the two functions.
* `FurtherProofs.SplitCircles.isSplitMap_rowMap`: the coordinates of two angles and a height.
-/

open scoped Manifold ContDiff
open Set Metric Lasagna.SphereSquare

noncomputable section

namespace FurtherProofs.SplitCircles

/-- One coordinate of the 3-sphere, changed by the function `g` of an angle and a height, and the
other coordinate. -/
def rowMap (g : ℝ × ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ × ℂ :=
  let z := complexCoords x
  (z.2 - ‖z.2‖ * g (Complex.arg z.1, Real.log ‖z.2‖ - Real.log ‖z.1‖), z.1)

variable {K : Set ℝ} {r R : ℝ} {g : ℝ × ℝ → ℝ}

/-- The first function in the coordinates. -/
theorem rowMap_spherePoint_fst (hg : ∀ y z, g (y + 2 * Real.pi, z) = g (y, z)) (p : ℝ × ℝ × ℝ) :
    (rowMap g (spherePoint p)).1 =
      ‖(complexCoords (spherePoint p)).2‖ * (Complex.exp (p.1 * Complex.I) - g p.2) := by
  obtain ⟨c, hc, h⟩ := complexCoords_spherePoint p
  have h0 := mul_pos hc (Real.exp_pos p.2.2)
  have h1 : ‖(c : ℂ) * Circle.exp p.2.1‖ = c := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h2 : ‖((c * Real.exp p.2.2 : ℝ) : ℂ) * Circle.exp p.1‖ = c * Real.exp p.2.2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp p.2.1))
  have h3 : Function.Periodic (fun y => g (y, p.2.2)) (2 * Real.pi) := fun y => hg y p.2.2
  have h4 : g (Complex.arg (Circle.exp p.2.1), p.2.2) = g p.2 := by
    rw [hm]
    exact h3.int_mul m p.2.1
  rw [rowMap]
  simp only [h]
  rw [h1, h2, Complex.arg_real_mul _ hc, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp,
    add_sub_cancel_left, h4, Circle.coe_exp, mul_sub]

/-- **Split coordinates** of the 3-sphere for circles in a row. -/
theorem isSplitMap_rowMap (hg : IsRowBump K r R g) :
    Orbifold.IsSplitMap (Manifold.sphereOrientation 3) (rowMap g) (discs K r) spherePoint where
  contMDiff := contMDiff_spherePoint
  frameSign_eq := frameSign_spherePoint
  eq_iff := spherePoint_eq_iff
  exists_eq {x} h1 h2 := exists_spherePoint_eq h2 fun h3 => h1 (by simp [rowMap, h3])
  exists_fst_eq := by
    refine ⟨g, fun p => ‖(complexCoords (spherePoint p)).2‖, hg.contDiff.continuous, ?_, hg.nonneg,
      fun x => (hg.one_lt_iff x).2, fun x => hg.eq_one_of_mem_frontier,
      fun x => hg.lt_one_of_notMem, fun p => ?_, fun t x => ?_⟩
    · exact (complexCoords.continuous.comp (continuous_subtype_val.comp
        contMDiff_spherePoint.continuous)).snd.norm
    · exact norm_pos_iff.2 (complexCoords_spherePoint_snd_ne_zero p)
    · exact rowMap_spherePoint_fst hg.add (t, x)
  exists_snd_eq p := by
    obtain ⟨c, hc, h⟩ := complexCoords_spherePoint p
    refine ⟨c, hc, ?_⟩
    rw [← Circle.coe_exp]
    exact congrArg Prod.fst h

end FurtherProofs.SplitCircles
