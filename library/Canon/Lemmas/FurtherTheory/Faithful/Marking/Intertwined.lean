/-
Markings that a real matrix intertwines are one point of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Points

/-!
# Intertwined markings

## Main result

* `LowDimensionalTopology.SUn.sameMarkedStructure_of_intertwines`
-/

open FurtherTheory.Faithful.Marking Matrix FlatConnection QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.SUn

variable {g : ℕ}

/-- Markings intertwined by a real matrix of non-zero determinant give one point of Teichmüller
space: the determinant is positive, as both have positive area. -/
theorem sameMarkedStructure_of_intertwines {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.det ≠ 0)
    (e : ∀ x, (markedGenerator h' x).1 * M = M * (markedGenerator h x).1) :
    SameMarkedStructure h h' := by
  have hall : ∀ y, (h' y).1 * M = M * (h y).1 := by
    let H : Subgroup (SurfaceGroupExtension g) :=
      { carrier := {y | (h' y).1 * M = M * (h y).1}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_mul, Matrix.SpecialLinearGroup.coe_mul] at *
          rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        inv_mem' := fun {x} hx => by
          simp only [Set.mem_ofPred_eq, map_inv] at *
          calc ((h' x)⁻¹).1 * M = ((h' x)⁻¹).1 * (M * (h x).1) * ((h x)⁻¹).1 := by
                rw [mul_assoc, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul (h x),
                  mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, mul_one]
            _ = M * ((h x)⁻¹).1 := by
                rw [← hx, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                  Matrix.SpecialLinearGroup.coe_one, one_mul] }
    refine PresentedGroup.generated_by _ H fun o => ?_
    cases o with
    | none =>
      show (h' (SurfaceGroupExtension.centre g)).1 * M =
        M * (h (SurfaceGroupExtension.centre g)).1
      simp [hh.1, hh'.1]
    | some x => exact e x
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · exfalso
    set s := Real.sqrt (-M.det)
    have hs : s * s = -M.det := Real.mul_self_sqrt (neg_pos.2 hneg).le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hneg)).ne'
    let b : SL(2, ℝ) := ⟨s⁻¹ • (M * !![-1, 0; 0, 1]), by
      rw [det_smul, det_mul, det_fin_two_of, Fintype.card_fin]
      field_simp
      linear_combination -hs⟩
    set h'' := (MulAut.conj b⁻¹).toMonoidHom.comp h'
    have hconj : ∀ y, (h'' y).1 = !![-1, 0; 0, 1] * (h y).1 * !![-1, 0; 0, 1] := fun y => by
      have hD : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![-1, 0; 0, 1] = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      have hb : (h' y).1 * b.1 = b.1 * (!![-1, 0; 0, 1] * (h y).1 * !![-1, 0; 0, 1]) := by
        show (h' y).1 * (s⁻¹ • (M * !![-1, 0; 0, 1])) = (s⁻¹ • (M * !![-1, 0; 0, 1])) * _
        rw [Matrix.mul_smul, ← mul_assoc (h' y).1, hall, Matrix.smul_mul]
        simp only [← mul_assoc]
        rw [mul_assoc M !![(-1 : ℝ), 0; 0, 1] !![-1, 0; 0, 1], hD, mul_one]
      show (b⁻¹ * h' y * b⁻¹⁻¹).1 = _
      rw [inv_inv, mul_assoc, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        hb, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul]
    have harea := relatorArea_reflect (h := h) (h' := h'') (fun y p => by
      show Matrix.SpecialLinearGroup.mapGL ℝ (h'' y) • UpperHalfPlane.J • p =
        UpperHalfPlane.J • Matrix.SpecialLinearGroup.mapGL ℝ (h y) • p
      rw [smul_smul, smul_smul]
      congr 1
      refine Units.ext ?_
      show (h'' y).1 * !![-1, 0; 0, 1] = !![-1, 0; 0, 1] * (h y).1
      rw [hconj, mul_assoc, show (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![-1, 0; 0, 1] = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp, mul_one])
      UpperHalfPlane.I
    rw [show UpperHalfPlane.J • UpperHalfPlane.I = UpperHalfPlane.I by
      ext; rw [UpperHalfPlane.coe_J_smul]; simp] at harea
    have hpos : 0 < relatorArea h'' UpperHalfPlane.I :=
      (sameMarkedStructure_conj hh' b⁻¹).2.1.2.2.2
    linarith [hh.2.2.2]
  · set s := Real.sqrt M.det
    have hs : s * s = M.det := Real.mul_self_sqrt hpos.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    let b : SL(2, ℝ) := ⟨s⁻¹ • M, by
      rw [det_smul, Fintype.card_fin]
      field_simp
      linear_combination -hs⟩
    have e' : h' = (MulAut.conj b).toMonoidHom.comp h := MonoidHom.ext fun y => by
      show h' y = b * h y * b⁻¹
      rw [eq_mul_inv_iff_mul_eq]
      refine Subtype.ext ?_
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      show (h' y).1 * (s⁻¹ • M) = (s⁻¹ • M) * (h y).1
      rw [Matrix.mul_smul, hall, Matrix.smul_mul]
    rw [e']
    exact sameMarkedStructure_conj hh b

end LowDimensionalTopology.SUn

end
