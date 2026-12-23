/-
Invariant eigenpairs of the extended Hessian at the radial connections of the three-sphere.
-/
import Canon.Lemmas.FurtherNotions.PoincareGrade.Average
import Canon.Lemmas.FurtherNotions.PoincareGrade.DiracField
import Canon.Lemmas.FurtherNotions.PoincareGrade.RadialTerm

/-!
# Invariant eigenpairs are constant

At the connection `s (i, j, k)`, `0 ≤ s ≤ 1`, of the three-sphere an eigenpair for `ν` with
`|ν| + 3 s < 4` is constant if it does not change under `±1, ±i, ±j, ±k` from the left.

## Main results

* `FurtherNotions.PoincareGrade.eq_of_radial_eigenpair`: they are constant.
-/

open Module InstantonFloer.Closed FarTopology.InstantonClosed MeasureTheory GaugeAnalysis.SphereGrade
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)
open SingularInstanton (imUnit)

noncomputable section

namespace FurtherNotions.PoincareGrade

/-- **Invariant eigenpairs are constant.** -/
theorem eq_of_radial_eigenpair {s ν : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hν : |ν| + 3 * s < 4)
    {u : Pair RoundThree} (hu : IsSmoothPair u)
    (h : extendedHessian sphereModel (radialForm s) u = ν • u)
    (hinv : ∀ k x, pairVec u (leftPoint k x) = pairVec u x ∧
      pairVec u (-leftPoint k x) = pairVec u x) (x y : RoundThree) : pairVec u x = pairVec u y := by
  set φ : SphereFields PairSpace :=
    FrameFields.mk _ (pairVec u) (contMDiff_pairVec hu.1 fun a => (hu.2.2 a).1) with hφ
  refine eq_of_forall_leftUnit (u := φ) (mem_polynomials_of_dirac_eq
    (C := ν • ContinuousLinearMap.id ℝ PairSpace - radialTerm s) (fun p q => ?_)
    (c := |ν| + (1 + 3 * s)) (by positivity) (by push_cast; linarith) (fun p => ?_)
    (FrameFields.ext' (funext fun z => ?_))) hinv x y
  · simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_radialTerm, real_inner_smul_left, real_inner_smul_right]
  · have he : (ν • ContinuousLinearMap.id ℝ PairSpace - radialTerm s) p - p =
        ν • p - (p + radialTerm s p) := by
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
      abel
    rw [he, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_add_radialTerm_le h0 h1 p))
    rw [norm_smul, Real.norm_eq_abs]
  · have hf := fullHessian_pairVec sphereModel (radialForm s) hu.1 (fun a => (hu.2.2 a).1) z
    rw [fullHessian, orderZeroAt_radialForm, h, ← eq_sub_iff_add_eq] at hf
    have hv : pairVec (ν • u) z = ν • pairVec u z := by
      ext k : 1
      fin_cases k <;> simp [pairVec]
    rw [hv] at hf
    rw [dirac, LinearMap.sum_apply]
    refine Eq.trans ?_ hf
    simp only [Fin.sum_univ_three]
    rfl

end FurtherNotions.PoincareGrade
