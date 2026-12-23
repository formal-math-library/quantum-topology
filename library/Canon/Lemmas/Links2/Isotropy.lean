/-
The matrices of SU(2) fix a point of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary matrices and the base point of hyperbolic 3-space

* `Published2.Isotropy.toSL`: a matrix of `SU(2)` as a matrix of `SL(2, ℂ)`.
* `Published2.Isotropy.moebius_toSL`: it fixes the point `(0, 1)`.
* `Published2.Isotropy.tangentMatrix_fderiv`: its differential there, as conjugation of traceless
  Hermitian matrices.
-/

noncomputable section

namespace Published2.Isotropy

open Hyperbolic Matrix UpperHalfSpace
open scoped MatrixGroups

/-- A matrix of `SU(2)` as a matrix of `SL(2, ℂ)`. -/
def toSL : specialUnitaryGroup (Fin 2) ℂ →* SL(2, ℂ) where
  toFun U := ⟨U, (mem_specialUnitaryGroup_iff.1 U.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A matrix of `SU(2)` fixes the point `(0, 1)`. -/
theorem moebius_toSL (U : specialUnitaryGroup (Fin 2) ℂ) :
    moebius (toSL U) basePoint = basePoint := by
  have h : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 U.2).1)
  have h1 := HalfSpaceAux.herm_mob (toSL U) 0 one_pos
  have h2 : HalfSpaceAux.herm 0 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm]
  rw [h2, mul_one] at h1
  have h3 := HalfSpaceAux.herm_inj
    (HalfSpaceAux.mobT_pos (HalfSpaceAux.det_entries (toSL U)) 0 one_pos).ne'
    one_ne_zero (h1.trans (h.trans h2.symm))
  exact UpperHalfSpace.ext h3.1 h3.2

/-- The traceless Hermitian matrix of a tangent vector of hyperbolic 3-space at the point `(0, 1)`.
-/
def tangentMatrix (v : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v.2 : ℂ), v.1; (starRingEnd ℂ) v.1, -v.2]

/-- The derivative of the Hermitian matrix of a point that moves away from `(0, 1)`. -/
theorem hasDerivAt_herm {q : ℝ → ℂ × ℝ} {v : ℂ × ℝ} (hq : HasDerivAt q v 0) (h0 : q 0 = (0, 1))
    (i j : Fin 2) :
    HasDerivAt (fun s => HalfSpaceAux.herm (q s).1 (q s).2 i j) (tangentMatrix v i j) 0 := by
  have h1 : HasDerivAt (fun s => (q s).1) v.1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q 0)).comp_hasDerivAt 0 hq
  have h2 : HasDerivAt (fun s => (q s).2) v.2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q 0)).comp_hasDerivAt 0 hq
  have h3 : HasDerivAt (fun s => ((q s).2 : ℂ)) v.2 0 := h2.ofReal_comp
  have h4 : HasDerivAt (fun s => (starRingEnd ℂ) (q s).1) ((starRingEnd ℂ) v.1) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h1
  have h5 : ((q 0).2 : ℂ) ≠ 0 := by simp [h0]
  fin_cases i <;> fin_cases j
  · have h6 : HasDerivAt (fun s => ((q s).1 * (starRingEnd ℂ) (q s).1 + ((q s).2 : ℂ) ^ 2) /
        (q s).2)
        (v.2 : ℂ) 0 := by
      refine (((h1.mul h4).add (h3.pow 2)).div h3 h5).congr_deriv ?_
      simp [h0]
      ring
    refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [HalfSpaceAux.herm, Complex.mul_conj]
  · refine (h1.div h3 h5).congr_deriv ?_
    simp [h0, tangentMatrix]
  · refine (h4.div h3 h5).congr_deriv ?_
    simp [h0, tangentMatrix]
  · refine ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).div h3 h5).congr_deriv ?_
    simp [h0, tangentMatrix]

/-- The differential at the point `(0, 1)` of the isometry of a matrix of `SU(2)` is the conjugation
of traceless Hermitian matrices. -/
theorem tangentMatrix_fderiv (U : specialUnitaryGroup (Fin 2) ℂ) (v : ℂ × ℝ) :
    tangentMatrix (fderiv ℝ (coordinateMap (moebius (toSL U))) (0, 1) v) =
      U * tangentMatrix v * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hq : HasDerivAt (fun s : ℝ => ((0, 1) + s • v : ℂ × ℝ)) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((0, 1) : ℂ × ℝ)
  have hF : HasDerivAt (fun s : ℝ => coordinateMap (moebius (toSL U)) ((0, 1) + s • v))
      (fderiv ℝ (coordinateMap (moebius (toSL U))) (0, 1) v) 0 :=
    (differentiableAt_coordinateMap (moebius (toSL U)) basePoint).hasFDerivAt.hasLineDerivAt v
  have h0 : coordinateMap (moebius (toSL U)) ((0, 1) + (0 : ℝ) • v) = (0, 1) := by
    rw [zero_smul, add_zero]
    exact (coordinateMap_coords _ basePoint).trans (congrArg coords (moebius_toSL U))
  have hpos : ∀ᶠ s : ℝ in nhds 0, 0 < ((0, 1) + s • v : ℂ × ℝ).2 :=
    (continuous_snd.continuousAt.comp hq.continuousAt).eventually (lt_mem_nhds (by simp))
  ext i j
  refine (hasDerivAt_herm hF h0 i j).unique ?_
  have h1 (k l : Fin 2) := hasDerivAt_herm hq (by simp) k l
  have h2 : HasDerivAt (fun s : ℝ => ((U : Matrix (Fin 2) (Fin 2) ℂ) *
      HalfSpaceAux.herm ((0, 1) + s • v : ℂ × ℝ).1 ((0, 1) + s • v : ℂ × ℝ).2 *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) i j)
      (((U : Matrix (Fin 2) (Fin 2) ℂ) * tangentMatrix v * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) i j)
        0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((((h1 0 0).const_mul _).add ((h1 1 0).const_mul _)).mul_const _).add
      ((((h1 0 1).const_mul _).add ((h1 1 1).const_mul _)).mul_const _)
  refine h2.congr_of_eventuallyEq (hpos.mono fun s hs => ?_)
  have h3 := HalfSpaceAux.herm_mob (toSL U) ((0, 1) + s • v : ℂ × ℝ).1 hs
  have h4 : coordinateMap (moebius (toSL U)) ((0, 1) + s • v) =
      coords (moebius (toSL U) (UpperHalfSpace.mk _ _ hs)) := dif_pos hs
  simp only [h4]
  exact congrFun (congrFun h3 i) j

end Published2.Isotropy

end
