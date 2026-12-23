/-
The moments of the trinion of SL₃ on the part u = 0 of the cell.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellGenerators
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellTame

/-!
# The moments where the first rows vanish

Where the corner `t` of the tensor is not zero and the first rows of the three moments are zero
off the diagonal, the quadrics give the three moments by `h`, the quotients `w` of the neighbours
of the corner by it, and the symmetric moments of the eight entries `z` of the cotensor.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Triple.moment_eq_cellMoment`: the formula.
-/

noncomputable section

open Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree.Triple

/-- The entries of the cotensor away from the index `0`, along the last leg. -/
def innerSlices {B : Type*} (x : Triple B) (a : Fin 2) : Matrix (Fin 2) (Fin 2) B :=
  Matrix.of fun i j ↦ x.cotensor i.succ j.succ a.succ

variable {x : Triple ℂ}

/-- The third moment on the part `u = 0` of the cell. -/
theorem Relations.moment_two_eq (hx : x.Relations) (ht : x.tensor 0 0 0 ≠ 0)
    (hrow : ∀ l (i : Fin 2), x.moment l 0 i.succ = 0) :
    x.moment 2 0 0 = x.moment 0 0 0 ∧
    (∀ i k : Fin 2, x.moment 2 i.succ k.succ = (-(x.moment 0 0 0 / 2) • 1 -
      ((x.tensor 0 0 0)⁻¹ / 2) •
        (planeForm * sliceGram x.innerSlices) : Matrix (Fin 2) (Fin 2) ℂ) i k) ∧
    ∀ k : Fin 2, x.moment 2 k.succ 0 = x.moment 0 0 0 * (x.tensor 0 0 k.succ / x.tensor 0 0 0) -
      ∑ j : Fin 2, x.moment 2 k.succ j.succ * (x.tensor 0 0 j.succ / x.tensor 0 0 0) := by
  have h01 : ∀ l, x.moment l 0 1 = 0 := fun l ↦ hrow l 0
  have h02 : ∀ l, x.moment l 0 2 = 0 := fun l ↦ hrow l 1
  set t := x.tensor 0 0 0
  set h := x.moment 0 0 0
  have hh : x.moment 2 0 0 = h := by
    have e := hx.sum_moment_mul_tensor 0 0 0
    simp only [Fin.sum_univ_three, h01, h02, zero_mul, add_zero] at e
    exact (mul_right_cancel₀ ht e).symm
  refine ⟨hh, fun i k ↦ ?_, fun k ↦ ?_⟩
  · have c₁ := hx.coslice_cofactor ![0, 1, 0]
    have c₂ := hx.coslice_cofactor ![0, 0, 1]
    have c₃ := hx.coslice_cofactor ![0, 1, 1]
    have htr := (Matrix.trace_fin_three _).symm.trans (hx.trace_moment 2)
    simp [slice, mulVec, dotProduct, cross_apply, Fin.sum_univ_three, h01, h02] at c₁ c₂ c₃
    rw [hh] at htr
    fin_cases i <;> fin_cases k <;>
      simp [(planeForm_mul_apply _ _).1, (planeForm_mul_apply _ _).2, sliceGram, innerSlices,
        detPolar] <;>
      field_simp
    · linear_combination t * htr + c₃ - c₁ - c₂
    · linear_combination 2 * c₂
    · linear_combination -2 * c₁
    · linear_combination t * htr + c₁ + c₂ - c₃
  · have e := hx.sum_moment_mul_tensor 0 0 k.succ
    simp only [Fin.sum_univ_three, h01, h02, zero_mul, add_zero] at e
    fin_cases k <;> simp [Fin.sum_univ_two] at e ⊢ <;> field_simp <;> linear_combination -e

/-- The symmetric moments are the Gram matrices along the three legs. -/
theorem sliceMoments_innerSlices (x : Triple ℂ) :
    sliceGram x.rotLast.innerSlices = sliceMoments x.innerSlices 0 ∧
    sliceGram x.rotLast.rotLast.innerSlices = sliceMoments x.innerSlices 1 := by
  constructor <;>
    · ext a b
      simp [sliceMoments, sliceMoment₁, sliceMoment₂, sliceGram, detPolar, innerSlices, rotLast,
        planeForm, mul_apply]
      ring

/-- The moments on the part `u = 0` of the cell. -/
theorem moment_eq_cellMoment (hx : x.Relations) (hx' : x.rotLast.Relations)
    (hx'' : x.rotLast.rotLast.Relations) (ht : x.tensor 0 0 0 ≠ 0)
    (hrow : ∀ l (i : Fin 2), x.moment l 0 i.succ = 0) {w : Fin 3 → Fin 2 → ℂ}
    (hw₀ : ∀ i, w 0 i = x.tensor i.succ 0 0 / x.tensor 0 0 0)
    (hw₁ : ∀ i, w 1 i = x.tensor 0 i.succ 0 / x.tensor 0 0 0)
    (hw₂ : ∀ i, w 2 i = x.tensor 0 0 i.succ / x.tensor 0 0 0) (l : Fin 3) :
    x.moment l = cellMoment (x.moment 0 0 0) w x.innerSlices (x.tensor 0 0 0)⁻¹ l := by
  obtain ⟨hh₂, hB₂, hc₂⟩ := hx.moment_two_eq ht hrow
  obtain ⟨hh₁, hB₁, hc₁⟩ := hx''.moment_two_eq ht
    fun m i ↦ by fin_cases m <;> exact hrow _ i
  obtain ⟨-, hB₀, hc₀⟩ := hx'.moment_two_eq ht fun m i ↦ by fin_cases m <;> exact hrow _ i
  change x.moment 1 0 0 = x.moment 2 0 0 at hh₁
  rw [hh₂] at hh₁
  rw [(sliceMoments_innerSlices x).1] at hB₀
  rw [(sliceMoments_innerSlices x).2] at hB₁
  simp only [rotLast, cons_val_zero, cons_val_one, cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hh₁, hh₂] at hB₀ hc₀ hB₁ hc₁
  simp only [← hw₀] at hc₀
  simp only [← hw₁] at hc₁
  simp only [← hw₂] at hc₂
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun k' ↦ ?_) j <;> fin_cases l <;>
    simp [cellMoment, hh₁, hh₂, hrow, hc₀, hc₁, hc₂, hB₀, hB₁, hB₂, cellBlock, mulVec,
      dotProduct, sliceMoments]

end GarsideBaxter.MooreTachikawa.SlThree.Triple
