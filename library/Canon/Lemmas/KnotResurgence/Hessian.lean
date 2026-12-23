/-
The non-degenerate critical points are those with invertible Hessian.
-/
import Canon.KnotResurgence.CriticalPoint

/-!
# The Hessian at a critical point

The Hessian of the exponent of the state integral of a Neumann–Zagier datum with `det B ≠ 0`, at a
critical point `Z = log z`, is `-B⁻¹ A + diag (1 / (1 - z))`.  Its determinant and the one-loop
invariant vanish together.

## Main results

* `NeumannZagierDatum.mem_nondegenerateCriticalPoints_iff`: the non-degenerate critical points are
  those with invertible Hessian.
-/

open Finset

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The Hessian `-B⁻¹ A + diag (1 / (1 - z))` times `B` and `diag (1 - 1/z)` is minus the matrix
of the one-loop invariant. -/
theorem det_hessian_eq_zero_iff (hB : D.B.det ≠ 0) :
    (-D.quadraticMatrix + Matrix.diagonal (fun j => 1 / (1 - D.z j))).det = 0 ↔
      D.oneLoop = 0 := by
  set Bc := D.B.map (Int.cast : ℤ → ℂ) with hBc
  set Ac := D.A.map (Int.cast : ℤ → ℂ) with hAc
  have hBdet : Bc.det ≠ 0 := by
    rw [hBc, show D.B.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix D.B from rfl,
      ← RingHom.map_det]
    simpa using hB
  have hu : ∀ j, 1 - 1 / D.z j ≠ 0 := fun j h => (D.z_ne j).2 (by
    have := sub_eq_zero.mp h
    field_simp [(D.z_ne j).1] at this
    exact this)
  have key : Bc * (-D.quadraticMatrix + Matrix.diagonal (fun j => 1 / (1 - D.z j))) *
      Matrix.diagonal (fun j => 1 - 1 / D.z j) =
      -(Ac * Matrix.diagonal (fun j => 1 - 1 / D.z j) +
        Bc * Matrix.diagonal (fun j => (D.z j)⁻¹)) := by
    have hd : (fun j => 1 / (1 - D.z j) * (1 - 1 / D.z j)) = fun j => -(D.z j)⁻¹ := by
      funext j
      have h1 : 1 - D.z j ≠ 0 := sub_ne_zero.mpr (D.z_ne j).2.symm
      have h2 := (D.z_ne j).1
      field_simp
      ring
    rw [quadraticMatrix, ← hBc, ← hAc, Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBdet), Matrix.one_mul, Matrix.add_mul,
      Matrix.mul_assoc Bc, Matrix.diagonal_mul_diagonal, hd, ← Matrix.diagonal_neg, Matrix.mul_neg,
      Matrix.neg_mul, neg_add]
  have hm : (∏ j, D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (zpow_ne_zero _ (D.z_ne j).1) (zpow_ne_zero _ (hu j))
  have h := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_neg, Matrix.det_diagonal] at h
  rw [oneLoop, ← hAc, ← hBc, div_eq_zero_iff, or_iff_left two_ne_zero, mul_eq_zero,
    or_iff_left hm]
  constructor <;> intro h0
  · rw [h0] at h
    simpa using h
  · rw [h0] at h
    have hp : (∏ j, (1 - 1 / D.z j)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hu j
    simp only [mul_zero] at h
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp)).resolve_left hBdet)

/-- **The non-degenerate critical points are those with invertible Hessian**, where formal Gaussian
integration applies. -/
theorem mem_nondegenerateCriticalPoints_iff (hB : D.B.det ≠ 0) {z : ι → ℂ}
    (h : z ∈ D.criticalShapes) :
    z ∈ D.nondegenerateCriticalPoints ↔
      (-(D.atCriticalPoint h).quadraticMatrix +
        Matrix.diagonal (fun j => 1 / (1 - z j))).det ≠ 0 := by
  rw [Ne, show (fun j => 1 / (1 - z j)) = fun j => 1 / (1 - (D.atCriticalPoint h).z j) from rfl,
    det_hessian_eq_zero_iff (D.atCriticalPoint h) hB]
  exact ⟨fun hz => hz.2 h, fun hz => ⟨h, fun _ => hz⟩⟩

end NeumannZagierDatum
