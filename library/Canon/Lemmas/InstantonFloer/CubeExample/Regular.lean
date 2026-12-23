/-
The equations of the surfaces of the example are regular off the centre.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface

/-!
# Regular points of the surfaces of the example

## Main result

* `InstantonFloer.CubeExample.surjective_fderiv_turnEquation_space`: off the centre the equations
  are regular in the space directions.
-/

open scoped ContDiff

noncomputable section

namespace InstantonFloer.CubeExample

/-- Off the centre the turned equations are regular already on the space directions. -/
theorem surjective_fderiv_turnEquation_space (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : turnEquation j x = 0) (hne : x.2 ≠ 0) (c : ℂ) :
    ∃ v, fderiv ℝ (turnEquation j) x (0, v) = c := by
  set q := √3 • (Knot.saddleTurn j).symm x.2
  have hq : q 0 ≠ 0 ∨ q 2 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    have hy : q 1 = 0 := by
      have := (saddleEquation_eq_zero.1 hx).1
      rw [planeEquation] at this
      dsimp only at this
      rw [show √3 • (Knot.saddleTurn j).symm x.2 = q from rfl, h.1, h.2] at this
      simpa using this
    have h0 : q = 0 := by
      ext k
      fin_cases k
      · exact h.1
      · exact hy
      · exact h.2
    simp [q, hne] at h0
  obtain ⟨v, hv⟩ := surjective_fderiv_saddleEquation_space (x := (x.1, q)) hx hq c
  refine ⟨(√3)⁻¹ • Knot.saddleTurn j v, ?_⟩
  have hl : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin 3) =>
        (y.1, √3 • (Knot.saddleTurn j).symm y.2))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (√3 • ((Knot.saddleTurn j).symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))) x :=
    hasFDerivAt_fst.prodMk (((Knot.saddleTurn j).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
      hasFDerivAt_snd).const_smul (√3))
  have h : HasFDerivAt (turnEquation j) _ x :=
    HasFDerivAt.comp (g := saddleEquation) (f := fun y : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (y.1, √3 • (Knot.saddleTurn j).symm y.2)) x
      ((contDiff_saddleEquation.differentiable (by simp) (x.1, q)).hasFDerivAt) hl
  rw [h.fderiv, ← hv]
  simp [smul_smul]

end InstantonFloer.CubeExample

end
