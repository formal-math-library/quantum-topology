import Canon.Hyperbolic.CuspCompactification
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Stars
import Canon.Published2.FigureEightTetrahedra

/-!
# The two tetrahedra of the figure-eight knot and their face pairings

The proofs place two regular ideal tetrahedra at cusps over the Eisenstein integers, so that
matrices of Riley's group pair their faces.  One isometry of hyperbolic space carries the two
official tetrahedra to these tetrahedra, and the official face pairings to these matrices.

## Main results

* `moebiusAtInfinity_frame_vertex`: the ideal vertices.
* `toSL_pairingMatrix`: the face pairings.
* `toSL_rileyPairing`: the face pairings as elements of Riley's group.
-/

open Canon (EisensteinInt)
open Canon.EisensteinInt (toSL toComplex toComplex_apply omegaComplex omegaComplex_mul_self)
open Canon.UpperHalfSpace3.FigureEight (pairingMatrix rileyPairing)
open Hyperbolic Published2.FigureEightTetrahedra
open scoped MatrixGroups OnePoint QuadraticAlgebra

namespace Published2.Links.FigureEight

theorem omegaComplex_eq : omegaComplex = omega - 1 := by
  apply Complex.ext <;> simp [omegaComplex, omega]
  norm_num

theorem omega_sq : omega ^ 2 = omega - 1 := by
  have h := omegaComplex_mul_self
  rw [omegaComplex_eq] at h
  linear_combination h

/-- The isometry `z ↦ ω² z + 1`, which carries the official tetrahedra to those of the proofs. -/
noncomputable def frame : SL(2, ℂ) :=
  ⟨!![omega, 1 - omega; 0, 1 - omega], by
    rw [Matrix.det_fin_two_of]
    linear_combination -omega_sq⟩

/-- The numbers that the proofs give to the vertices of the official tetrahedra. -/
def numbering : Fin 2 → Fin 4 → Fin 4 := ![![2, 3, 1, 0], ![2, 1, 3, 0]]

/-! ### The vertices -/

/-- The point of the sphere at infinity with given homogeneous coordinates in the Eisenstein
integers. -/
noncomputable def cusp (v : Fin 2 → EisensteinInt) : OnePoint ℂ :=
  if v 1 = 0 then ∞ else ((toComplex (v 0) / toComplex (v 1) : ℂ) : OnePoint ℂ)

/-- **The ideal vertices of the two tetrahedra of the proofs** are those of the official ones, up to
one isometry of hyperbolic space. -/
theorem moebiusAtInfinity_frame_vertex (i : Fin 2) (j : Fin 4) :
    moebiusAtInfinity frame (vertex i j) =
      cusp (Canon.UpperHalfSpace3.FigureEight.vertex i (numbering i j)) := by
  classical
  have h0 : (1 : ℂ) - omega ≠ 0 := fun h => by
    have h' := omega_sq
    rw [← sub_eq_zero.1 h] at h'
    norm_num at h'
  have hcoe {z : ℂ} {a : EisensteinInt}
      (h : omega * z + (1 - omega) = (a.re + a.im * (omega - 1)) * (1 - omega)) :
      moebiusAtInfinity frame (z : OnePoint ℂ) = cusp ![a, 1] := by
    have h1 : moebiusAtInfinity frame (z : OnePoint ℂ) = _ := OnePoint.smul_some_eq_ite
    have h2 : (0 : ℂ) * z + (1 - omega) = 1 - omega := by ring
    have h3 : cusp ![a, 1] = ((a.re + a.im * (omega - 1) : ℂ) : OnePoint ℂ) := by
      simp [cusp, toComplex_apply, omegaComplex_eq]
    refine (h1.trans (if_neg (h2.trans_ne h0))).trans (h3.trans (congrArg _ ?_)).symm
    exact ((div_eq_iff (h2.trans_ne h0)).2 (h.trans (congrArg _ h2.symm))).symm
  have hinf : moebiusAtInfinity frame ∞ = cusp ![1, 0] :=
    (OnePoint.smul_infty_eq_self_iff.2 rfl).trans (if_pos rfl).symm
  have h2 := omega_sq
  fin_cases i <;> fin_cases j
  · exact hcoe (by simp)
  · exact hcoe (by simp; linear_combination h2)
  · exact hcoe (by simp; linear_combination h2)
  · exact hinf
  · exact hcoe (by simp; linear_combination h2)
  · exact hcoe (by simp; linear_combination h2)
  · exact hcoe (by simp; linear_combination 2 * h2)
  · exact hinf

/-! ### The face pairings -/

/-- The matrices of the proofs over the Eisenstein integers. -/
theorem pairingMatrix_eq : (pairingMatrix 0).1 = !![⟨1, -1⟩, -1; ⟨-1, -1⟩, ⟨1, 1⟩] ∧
    (pairingMatrix 1).1 = !![1, -1; 0, 1] ∧ (pairingMatrix 3).1 = !![1, -1; ⟨0, -1⟩, ⟨1, 1⟩] := by
  decide +kernel

theorem frame_mul_facePairing (j : Fin 4) :
    frame * facePairing j = toSL (pairingMatrix (numbering 0 j)) * frame := by
  have h2 := omega_sq
  have h {A : SL(2, EisensteinInt)} {a b c d : EisensteinInt} (hA : A.1 = !![a, b; c, d]) :
      (toSL A).1 = !![a.re + a.im * (omega - 1), b.re + b.im * (omega - 1);
        c.re + c.im * (omega - 1), d.re + d.im * (omega - 1)] := by
    ext i j
    rw [show (toSL A).1 i j = toComplex (A.1 i j) from rfl, hA, toComplex_apply, omegaComplex_eq]
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨hD, hC, hB⟩ := pairingMatrix_eq
  fin_cases j
  · exact (mul_one _).trans ((congrArg (· * frame) (map_one toSL)).trans (one_mul _)).symm
  all_goals refine Subtype.ext ?_
  · change !![omega, 1 - omega; 0, 1 - omega] * !![omega, omega; omega, -omega ^ 3] =
      (toSL (pairingMatrix 3)).1 * !![omega, 1 - omega; 0, 1 - omega]
    rw [h hB, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
    · ring
    · linear_combination ((omega - 1) * (omega + 1) + 1) * h2
    · linear_combination ((omega - 1) * (omega + 1)) * h2
  · change !![omega, 1 - omega; 0, 1 - omega] * !![1, omega; 0, 1] =
      (toSL (pairingMatrix 1)).1 * !![omega, 1 - omega; 0, 1 - omega]
    rw [h hC, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
    linear_combination h2
  · change !![omega, 1 - omega; 0, 1 - omega] * !![2, -1; 1, 0] =
      (toSL (pairingMatrix 0)).1 * !![omega, 1 - omega; 0, 1 - omega]
    rw [h hD, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
    · linear_combination h2
    · linear_combination -h2
    · linear_combination h2
    · ring

/-- **The face pairings of the proofs** are the official ones, conjugated by the isometry that
carries the official tetrahedra to those of the proofs. -/
theorem toSL_pairingMatrix (j : Fin 4) :
    toSL (pairingMatrix (numbering 0 j)) = frame * facePairing j * frame⁻¹ := by
  rw [frame_mul_facePairing, mul_inv_cancel_right]

/-- The same for the face pairings as elements of Riley's group. -/
theorem toSL_rileyPairing (j : Fin 4) :
    toSL (rileyPairing (numbering 0 j)) = frame * facePairing j * frame⁻¹ :=
  toSL_pairingMatrix j

end Published2.Links.FigureEight
