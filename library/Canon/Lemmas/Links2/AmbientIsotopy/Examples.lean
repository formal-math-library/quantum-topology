/-
Ambient isotopies of the line and of the circle.
-/
import Canon.Published2.AmbientIsotopy.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Ambient isotopies of the line and of the circle

The translations `x ↦ x + t`, the scalings `x ↦ exp t * x` and the accelerated translations
`x ↦ x + t ^ 2` of the line and the rotations `z ↦ exp (i t) z` of the circle, as examples of
ambient isotopies.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.AmbientIsotopyExamples

/-- A smooth function of two real variables is smooth on the product of two lines. -/
theorem contMDiff_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hf.contMDiff

/-- The translations of the line, `x ↦ x + t` at the time `t`. -/
def translation : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ where
  track :=
    { toFun := fun p => (p.1, p.2 + p.1)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun :=
        contMDiff_fst.prodMk (contMDiff_of_contDiff (contDiff_snd.add contDiff_fst))
      contMDiff_invFun :=
        contMDiff_fst.prodMk (contMDiff_of_contDiff (contDiff_snd.sub contDiff_fst)) }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (add_zero x)

/-- The accelerated translations of the line, `x ↦ x + t ^ 2` at the time `t`. -/
def acceleration : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ where
  track :=
    { toFun := fun p => (p.1, p.2 + p.1 ^ 2)
      invFun := fun p => (p.1, p.2 - p.1 ^ 2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun :=
        contMDiff_fst.prodMk (contMDiff_of_contDiff (contDiff_snd.add (contDiff_fst.pow 2)))
      contMDiff_invFun :=
        contMDiff_fst.prodMk (contMDiff_of_contDiff (contDiff_snd.sub (contDiff_fst.pow 2))) }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (show x + 0 ^ 2 = x by ring)

/-- The scalings of the line, `x ↦ exp t * x` at the time `t`. -/
def scaling : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ where
  track :=
    { toFun := fun p => (p.1, Real.exp p.1 * p.2)
      invFun := fun p => (p.1, Real.exp (-p.1) * p.2)
      left_inv := fun p => by simp [← mul_assoc, ← Real.exp_add]
      right_inv := fun p => by simp [← mul_assoc, ← Real.exp_add]
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_of_contDiff
        ((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_of_contDiff
        ((Real.contDiff_exp.comp contDiff_fst.neg).mul contDiff_snd)) }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (show Real.exp 0 * x = x by rw [Real.exp_zero, one_mul])

/-- The rotations of the circle, `z ↦ exp (i t) z` at the time `t`. -/
def rotation : AmbientIsotopy (𝓡 1) Circle where
  track :=
    { toFun := fun p => (p.1, Circle.exp p.1 * p.2)
      invFun := fun p => (p.1, Circle.exp (-p.1) * p.2)
      left_inv := fun p => by simp [← mul_assoc]
      right_inv := fun p => by simp [← mul_assoc]
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contMDiff_circleExp.comp contMDiff_fst).mul contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contMDiff_circleExp.comp (contDiff_neg.contMDiff.comp contMDiff_fst)).mul contMDiff_snd) }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (show Circle.exp 0 * x = x by rw [Circle.exp_zero, one_mul])

end Published2.AmbientIsotopyExamples
