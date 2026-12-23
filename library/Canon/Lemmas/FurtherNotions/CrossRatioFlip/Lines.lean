/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProjectiveLine

/-!
# The cross-ratio of four flags of the plane

A flag of the plane is a line. Fock and Goncharov use the cross-ratio `r⁺` of four lines, which
does not change under projective transformations and is `t` for the lines `∞, -1, 0, t`. This file
computes how it changes when one of the four lines is replaced. These are the changes of the
cross-ratios at the sides of a quadrilateral when its diagonal is replaced by the other one.

## Main definitions

* `FurtherNotions.CrossRatioFlip.crossRatio`: the cross-ratio `r⁺` of four flags of the plane.

## Main statements

* `FurtherNotions.CrossRatioFlip.crossRatio_smul`, `FurtherNotions.CrossRatioFlip.crossRatio_normalised`:
  the two properties that determine it.
* `FurtherNotions.CrossRatioFlip.crossRatio_eq_inv`: it is the inverse of the edge function.
* `FurtherNotions.CrossRatioFlip.crossRatio_follow`, `FurtherNotions.CrossRatioFlip.crossRatio_precede`:
  the change when one line is replaced.
-/

open Matrix FockGoncharov HigherTeichmuller GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.CrossRatioFlip

variable {K : Type*} [Field K]

/-- The cross-ratio `r⁺` of four flags of the plane, that is of four lines, as in the formula
(10.12) of Fock and Goncharov: `Δ(x₁, x₂) Δ(x₃, x₄) / (Δ(x₁, x₄) Δ(x₂, x₃))`. -/
def crossRatio (G : Fin 4 → Flag K 2) : K :=
  octahedronCrossRatio (fun i => flagFrame (G i)) 0

/-- The determinant of the vectors that span two lines. -/
def bracket (G H : Flag K 2) : K :=
  flagFrame G 0 0 * flagFrame H 0 1 - flagFrame G 0 1 * flagFrame H 0 0

/-- The cross-ratio through the determinants of pairs of lines. -/
theorem crossRatio_eq (G : Fin 4 → Flag K 2) :
    crossRatio G = bracket (G 0) (G 1) * bracket (G 2) (G 3) /
      (bracket (G 0) (G 3) * bracket (G 1) (G 2)) := by
  have h : ∀ (x : Fin 6 → Fin 2 → Fin 2 → K), wedgeMinor x ![0, 0, 0, 0, 1, 1] =
      x 4 0 0 * x 5 0 1 - x 4 0 1 * x 5 0 0 := fun x => by
    rw [wedgeMinor, dif_pos (by decide), det_fin_two]
    rfl
  simp only [crossRatio, octahedronCrossRatio]
  simp only [Pi.zero_apply]
  simp only [h]
  rfl

/-- The edge function of four flags of the plane is the inverse of their cross-ratio. -/
theorem crossRatio_eq_inv (G : Fin 4 → Flag K 2) : crossRatio G = (edgeCoordinate G 1)⁻¹ := by
  have h : ∀ (x : Fin 4 → Fin 2 → Fin 2 → K), wedgeMinor x ![1, 0, 0, 1] =
        x 0 0 0 * x 3 0 1 - x 0 0 1 * x 3 0 0 ∧ wedgeMinor x ![0, 1, 1, 0] =
        x 1 0 0 * x 2 0 1 - x 1 0 1 * x 2 0 0 ∧ wedgeMinor x ![0, 0, 1, 1] =
        x 2 0 0 * x 3 0 1 - x 2 0 1 * x 3 0 0 ∧ wedgeMinor x ![1, 1, 0, 0] =
        x 0 0 0 * x 1 0 1 - x 0 0 1 * x 1 0 0 := fun x => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [wedgeMinor, dif_pos (by decide), det_fin_two]
      rfl
  obtain ⟨h1, h2, h3, h4⟩ := h fun i => flagFrame (G i)
  rw [crossRatio_eq, edgeCoordinate, edgeXRatio, inv_div]
  show _ = wedgeMinor _ ![0, 0, 1, 1] * wedgeMinor _ ![1, 1, 0, 0] /
    (wedgeMinor _ ![1, 0, 0, 1] * wedgeMinor _ ![0, 1, 1, 0])
  rw [h1, h2, h3, h4, mul_comm (bracket (G 0) (G 1))]
  rfl

/-- The cross-ratio does not change under projective transformations. -/
theorem crossRatio_smul (A : PGL(2, K)) (G : Fin 4 → Flag K 2) :
    crossRatio (fun i => A • G i) = crossRatio G := by
  rw [crossRatio_eq_inv, crossRatio_eq_inv, edgeCoordinate_smul]

/-- The cross-ratio of the lines `∞, -1, 0, t` is `t`. -/
theorem crossRatio_normalised (t : K) :
    crossRatio ![infinityFlag K, lineFlag (-1), lineFlag 0, lineFlag t] = t := by
  rw [crossRatio_eq_inv, edgeCoordinate_infinity_lineFlag, sub_zero, zero_sub, neg_div_neg_eq,
    one_div, inv_inv]

/-- Two lines are equal exactly when vectors that span them are proportional. -/
theorem bracket_eq_zero_iff {G H : Flag K 2} : bracket G H = 0 ↔ G = H := by
  rw [bracket, sub_eq_zero]
  exact flag_eq_iff_det.symm.trans (by rw [QuotientGroup.out_eq', QuotientGroup.out_eq'])

/-- Exchanging two lines changes the sign of their determinant. -/
theorem bracket_swap (a b : Flag K 2) : bracket a b = -bracket b a := by
  simp only [bracket]
  ring

/-- The relation of Plücker for four lines. -/
theorem bracket_plucker (a b c d : Flag K 2) :
    bracket a d * bracket b c + bracket a b * bracket c d = bracket a c * bracket b d := by
  simp only [bracket]
  ring

/-- The cross-ratio of four lines read from the second one. -/
theorem crossRatio_shift (a b c d : Flag K 2) :
    crossRatio ![b, c, d, a] = (crossRatio ![a, b, c, d])⁻¹ := by
  rw [crossRatio_eq, crossRatio_eq, inv_div]
  show bracket b c * bracket d a / (bracket b a * bracket c d) =
    bracket a d * bracket b c / (bracket a b * bracket c d)
  rw [bracket_swap b a, bracket_swap d a]
  ring

/-- The cross-ratio of four lines read from the third one. -/
theorem crossRatio_rotate (a b c d : Flag K 2) :
    crossRatio ![c, d, a, b] = crossRatio ![a, b, c, d] := by
  rw [crossRatio_shift b, crossRatio_shift a, inv_inv]

variable {a b c d : Flag K 2}

/-- One plus the cross-ratio of four lines. -/
theorem one_add_crossRatio (hbc : b ≠ c) (had : a ≠ d) : 1 + crossRatio ![a, b, c, d] =
    bracket a c * bracket b d / (bracket a d * bracket b c) := by
  rw [crossRatio_eq, ← bracket_plucker a b c d, add_div,
    div_self (mul_ne_zero (bracket_eq_zero_iff.not.2 had) (bracket_eq_zero_iff.not.2 hbc))]
  rfl

/-- Replacing the fourth line `u • c` by `u • d` multiplies the cross-ratio by one plus the
cross-ratio of the lines `a, b, c, d`. -/
theorem crossRatio_follow (u : PGL(2, K)) (D : Flag K 2) (hbc : b ≠ c) (had : a ≠ d)
    (hac : a ≠ c) : crossRatio ![u • a, D, u • b, u • d] =
      crossRatio ![u • a, D, u • b, u • c] * (1 + crossRatio ![a, b, c, d]) := by
  obtain ⟨D, rfl⟩ : ∃ D', u • D' = D := ⟨u⁻¹ • D, smul_inv_smul u D⟩
  have e : ∀ x, ![u • a, u • D, u • b, u • x] = fun i => u • ![a, D, b, x] i := fun x => by
    funext i
    fin_cases i <;> rfl
  have h1 := bracket_eq_zero_iff.not.2 hbc
  have h2 := bracket_eq_zero_iff.not.2 had
  have h3 := bracket_eq_zero_iff.not.2 hac
  rw [e, e, crossRatio_smul, crossRatio_smul, one_add_crossRatio hbc had, crossRatio_eq,
    crossRatio_eq]
  show bracket a D * bracket b d / (bracket a d * bracket D b) =
    bracket a D * bracket b c / (bracket a c * bracket D b) * _
  field_simp

/-- Replacing the fourth line `u • c` by `u • b` divides the cross-ratio by one plus the inverse of
the cross-ratio of the lines `a, b, c, d`. -/
theorem crossRatio_precede (u : PGL(2, K)) (D : Flag K 2) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (hbd : b ≠ d) : crossRatio ![u • d, D, u • a, u • b] =
      crossRatio ![u • d, D, u • a, u • c] * (1 + (crossRatio ![a, b, c, d])⁻¹)⁻¹ := by
  have h0 : 1 + crossRatio ![d, a, b, c] ≠ 0 := by
    rw [one_add_crossRatio hab hcd.symm]
    exact div_ne_zero
      (mul_ne_zero (bracket_eq_zero_iff.not.2 hbd.symm) (bracket_eq_zero_iff.not.2 hac))
      (mul_ne_zero (bracket_eq_zero_iff.not.2 hcd.symm) (bracket_eq_zero_iff.not.2 hab))
  rw [crossRatio_shift d a b c, inv_inv, crossRatio_follow u D hab hcd.symm hbd.symm,
    mul_inv_cancel_right₀ h0]

/-- Three lines in general position are different. -/
theorem injective_of_isGenericTriple {G : Fin 3 → Flag K 2} (hG : IsGenericTriple G) :
    Function.Injective G := by
  have h : ∀ (x : Fin 3 → Fin 2 → Fin 2 → K), wedgeMinor x ![1, 1, 0] =
        x 0 0 0 * x 1 0 1 - x 0 0 1 * x 1 0 0 ∧ wedgeMinor x ![0, 1, 1] =
        x 1 0 0 * x 2 0 1 - x 1 0 1 * x 2 0 0 ∧ wedgeMinor x ![1, 0, 1] =
        x 0 0 0 * x 2 0 1 - x 0 0 1 * x 2 0 0 := fun x => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [wedgeMinor, dif_pos (by decide), det_fin_two]
      rfl
  obtain ⟨h1, h2, h3⟩ := h fun i => flagFrame (G i)
  have n1 : G 0 ≠ G 1 := fun e => hG ![1, 1, 0] (by decide) (h1.trans (bracket_eq_zero_iff.2 e))
  have n2 : G 1 ≠ G 2 := fun e => hG ![0, 1, 1] (by decide) (h2.trans (bracket_eq_zero_iff.2 e))
  have n3 : G 0 ≠ G 2 := fun e => hG ![1, 0, 1] (by decide) (h3.trans (bracket_eq_zero_iff.2 e))
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd hij n1
      | exact absurd hij n2
      | exact absurd hij n3
      | exact absurd hij.symm n1
      | exact absurd hij.symm n2
      | exact absurd hij.symm n3

end FurtherNotions.CrossRatioFlip
