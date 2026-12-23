/-
The frame determinant of a tube in the 3-sphere, and its behaviour under reflections.
-/
import Canon.Lemmas.Knot.TubeFlip
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The frame determinant of a tube in the 3-sphere

A tube of a link in the 3-sphere, read as a map `f : ℝ × ℂ → ℝ⁴`, has at each point `x` the frame
formed by `f x` and the derivatives of `f` at `x` in the directions `(1, 0)`, `(0, 1)` and
`(0, i)`.  The sign of the determinant `Knot.Tube.frameDet f x` of this frame tells whether the
tube preserves orientation at `x`.

## Main results

* `Knot.Tube.det_rows`: the determinant of four vectors of `ℝ⁴`, written out.
* `Knot.Tube.frameDet_conj`: conjugating the disc coordinate changes the sign of the determinant.
* `Knot.Tube.frameDet_rev`: reflecting both coordinates does not change the determinant.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

namespace Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The determinant of the matrix whose rows are four vectors of `ℝ⁴`, expanded along the first
row. -/
theorem det_rows (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.of fun (a b : Fin 4) => (![v₀, v₁, v₂, v₃] a) b).det =
      v₀ 0 * (v₁ 1 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₁ 2 * (v₂ 1 * v₃ 3 - v₂ 3 * v₃ 1)
          + v₁ 3 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1))
        - v₀ 1 * (v₁ 0 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₁ 2 * (v₂ 0 * v₃ 3 - v₂ 3 * v₃ 0)
          + v₁ 3 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0))
        + v₀ 2 * (v₁ 0 * (v₂ 1 * v₃ 3 - v₂ 3 * v₃ 1) - v₁ 1 * (v₂ 0 * v₃ 3 - v₂ 3 * v₃ 0)
          + v₁ 3 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0))
        - v₀ 3 * (v₁ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) - v₁ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0)
          + v₁ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

/-- The determinant of the four vectors of `ℝ⁴` formed by the value of a map `f : ℝ × ℂ → ℝ⁴` at
`x` and its derivatives at `x` in the directions `(1, 0)`, `(0, 1)` and `(0, i)`. -/
def frameDet (f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)) (x : ℝ × ℂ) : ℝ :=
  (Matrix.of fun (a b : Fin 4) =>
    (![f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1), fderiv ℝ f x (0, Complex.I)] a) b).det

/-- The parametrization of a tube in the 3-sphere is a smooth map into `ℝ⁴`. -/
theorem contDiff_coe (T : Tube L) (i : Fin n) :
    ContDiff ℝ ∞ fun p => (T i p : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun p => (T i p : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_coe_sphere (m := ∞)).comp (T.contMDiff i)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

/-- The derivative of a tube composed with a linear automorphism `e` of `ℝ × ℂ`. -/
theorem fderiv_coe_comp_cle (T : Tube L) (i : Fin n) (e : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ))
    (x v : ℝ × ℂ) :
    fderiv ℝ (fun p => (T i (e p) : EuclideanSpace ℝ (Fin 4))) x v =
      fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (e x) (e v) := by
  have hd : DifferentiableAt ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (e x) :=
    ((T.contDiff_coe i).differentiable (by simp)) _
  have h : fderiv ℝ ((fun p => (T i p : EuclideanSpace ℝ (Fin 4))) ∘ e) x =
      (fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (e x)).comp (fderiv ℝ e x) :=
    fderiv_comp x hd e.differentiableAt
  have h' : fderiv ℝ (fun p => (T i (e p) : EuclideanSpace ℝ (Fin 4))) x =
      (fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (e x)).comp (fderiv ℝ e x) := h
  rw [h', e.fderiv]
  rfl

/-- Conjugating the disc coordinate of a tube changes the sign of its frame determinant. -/
theorem frameDet_conj (T : Tube L) (i : Fin n) (x : ℝ × ℂ) :
    frameDet (fun p => (T.conj i p : EuclideanSpace ℝ (Fin 4))) x =
      -frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (discConj x) := by
  have hamb : (fun p => (T.conj i p : EuclideanSpace ℝ (Fin 4))) =
      fun p => (T i (discConj p) : EuclideanSpace ℝ (Fin 4)) := rfl
  have h1 : discConj ((1 : ℝ), (0 : ℂ)) = (1, 0) := by simp
  have h2 : discConj ((0 : ℝ), (1 : ℂ)) = (0, 1) := by simp
  have h3 : discConj ((0 : ℝ), Complex.I) = -(0, Complex.I) := by simp
  unfold frameDet
  rw [hamb, fderiv_coe_comp_cle, fderiv_coe_comp_cle, fderiv_coe_comp_cle, h1, h2, h3,
    map_neg, det_rows, det_rows]
  simp only [PiLp.neg_apply]
  ring

/-- Reflecting both the circle coordinate and the disc coordinate of a tube does not change its
frame determinant. -/
theorem frameDet_rev (T : Tube L) (i : Fin n) (x : ℝ × ℂ) :
    frameDet (fun p => (T.rev i p : EuclideanSpace ℝ (Fin 4))) x =
      frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (halfTurn x) := by
  have hamb : (fun p => (T.rev i p : EuclideanSpace ℝ (Fin 4))) =
      fun p => (T i (halfTurn p) : EuclideanSpace ℝ (Fin 4)) := rfl
  have h1 : halfTurn ((1 : ℝ), (0 : ℂ)) = -(1, 0) := by simp
  have h2 : halfTurn ((0 : ℝ), (1 : ℂ)) = (0, 1) := by simp
  have h3 : halfTurn ((0 : ℝ), Complex.I) = -(0, Complex.I) := by simp
  unfold frameDet
  rw [hamb, fderiv_coe_comp_cle, fderiv_coe_comp_cle, fderiv_coe_comp_cle, h1, h2, h3,
    map_neg, map_neg, det_rows, det_rows]
  simp only [PiLp.neg_apply]
  ring

/-- The reflection `discConj` is an involution. -/
theorem discConj_discConj (x : ℝ × ℂ) : discConj (discConj x) = x := by
  obtain ⟨t, w⟩ := x
  simp

/-- The half-turn `halfTurn` is an involution. -/
theorem halfTurn_halfTurn (x : ℝ × ℂ) : halfTurn (halfTurn x) = x := by
  obtain ⟨t, w⟩ := x
  simp

end Tube

end Knot
