import Canon.Lemmas.Links.PlanarAlgebra.GradedAlgebra

/-!
# Scalars in the graded algebras of a subfactor planar algebra

The product of the graded algebra of a subfactor planar algebra is bilinear over the complex
numbers, and its involution is conjugate linear.

## Main results

* `Published.PlanarAlgebra.gradedMul_smul_left`, `Published.PlanarAlgebra.gradedMul_smul_right`:
  scalars leave the product.
* `Published.PlanarAlgebra.dagger_smul`: the involution conjugates scalars.
-/

noncomputable section

namespace Published.PlanarAlgebra

open ShadedPlanar PlanarEmbedding
open scoped DirectSum ComplexConjugate

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} {k : ℕ} (h : IsSubfactor O δ)

/-- A multiple of a box in the graded space. -/
theorem of_smul (n : ℕ) (c : ℂ) (x : P (false, n + k)) :
    DirectSum.of (fun n => P (false, n + k)) n (c • x) =
      c • DirectSum.of (fun n => P (false, n + k)) n x :=
  (DirectSum.lof ℂ ℕ (fun n => P (false, n + k)) n).map_smul c x

include h

/-- Scalars on the left factor leave the product. -/
theorem gradedMul_smul_left (c : ℂ) (a b : GradedBoxes P k) :
    gradedMul O (c • a) b = c • gradedMul O a b := by
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, gradedMul_zero_left, smul_zero]
  | add a a' ha ha' => rw [smul_add, gradedMul_add_left h, gradedMul_add_left h, ha, ha', smul_add]
  | of m x =>
    induction b using DirectSum.induction_on with
    | zero => rw [gradedMul_zero_right, gradedMul_zero_right, smul_zero]
    | add b b' hb hb' => rw [gradedMul_add_right h, gradedMul_add_right h, hb, hb', smul_add]
    | of n y =>
      rw [← of_smul, gradedMul_of_of h, gradedMul_of_of h, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← of_smul]
      exact congrArg _ (towerSingle_injective (by simp [towerSingle_joinBoxes h, joined]))

/-- Scalars on the right factor leave the product. -/
theorem gradedMul_smul_right (c : ℂ) (a b : GradedBoxes P k) :
    gradedMul O a (c • b) = c • gradedMul O a b := by
  induction a using DirectSum.induction_on with
  | zero => rw [gradedMul_zero_left, gradedMul_zero_left, smul_zero]
  | add a a' ha ha' => rw [gradedMul_add_left h, gradedMul_add_left h, ha, ha', smul_add]
  | of m x =>
    induction b using DirectSum.induction_on with
    | zero => rw [smul_zero, gradedMul_zero_right, smul_zero]
    | add b b' hb hb' =>
      rw [smul_add, gradedMul_add_right h, gradedMul_add_right h, hb, hb', smul_add]
    | of n y =>
      rw [← of_smul, gradedMul_of_of h, gradedMul_of_of h, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← of_smul]
      exact congrArg _ (towerSingle_injective (by simp [towerSingle_joinBoxes h, joined]))

/-- The involution is conjugate linear. -/
theorem dagger_smul (c : ℂ) (a : GradedBoxes P k) :
    dagger O (c • a) = conj c • dagger O a := by
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, dagger_zero, smul_zero]
  | add a a' ha ha' => rw [smul_add, dagger_add h, dagger_add h, ha, ha', smul_add]
  | of m x =>
    rw [← of_smul, dagger_of h, dagger_of h, ← of_smul]
    refine congrArg _ (towerSingle_injective ?_)
    rw [towerSingle_turnPicture_star h, map_smul towerSingle, map_smul towerSingle,
      towerSingle_turnPicture_star h, map_smulₛₗ]
    simp [turned]

end Published.PlanarAlgebra
