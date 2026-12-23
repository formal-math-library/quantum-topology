/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.ExpMatrix
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Projection
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.UnipotentLoops

/-!
# The frames of words of loops

A word of matrices of Laurent series moves the standard frame, one letter at a time.  The
determinant of the projection of the frame to the power series is that of the twisted corner of the
word.

## Main definitions

* `BasicBundle.Theta.wordFrame q p w`: the frame of a word.

## Main results

* `BasicBundle.Theta.hasDet_projectionForm`: the determinant.
* `BasicBundle.Theta.wordFrame_cons`: the frame of a longer word.
-/

noncomputable section

open Function PowerSeries LaszloTheta Module.End

namespace BasicBundle.Theta

variable {b : Type*} [Fintype b] [DecidableEq b] {q : ℕ → ℂ⟦X⟧} {p : ℕ}

variable (q p) in
/-- **The frame of a word.** -/
def wordFrame (w : List (Matrix b b (LaurentSeries ℂ))ˣ) (k : ℕ × b) : b → LaurentSeries ℂ :=
  ((w.prod : (Matrix b b (LaurentSeries ℂ))ˣ) : Matrix b b (LaurentSeries ℂ)).mulVec
    (laurentVector (wordTwist q p w (Pi.single k.2 (X ^ k.1))))

omit [Fintype b] in
theorem laurentVector_single (k : ℕ × b) :
    laurentVector (Pi.single k.2 (X ^ k.1)) = (standardFrame k : b → LaurentSeries ℂ) := by
  funext i
  rw [laurentVector, standardFrame, Pi.single_apply, Pi.single_apply]
  split_ifs
  · exact HahnSeries.ofPowerSeries_X_pow k.1
  · exact map_zero _

omit [Fintype b] in
theorem le_orderTop_standardFrame {n : ℕ} {k : ℕ × b} (hk : n ≤ k.1) (i : b) :
    ((n : ℤ) : WithTop ℤ) ≤ (standardFrame k i).orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun j hj =>
    standardFrame_mem (n := n) (by exact_mod_cast hk) i j (by exact_mod_cast hj)

/-- Vectors of small degree are not changed. -/
theorem tailTwist_single {m : ℕ} {k : ℕ × b} (hk : k.1 < m) (g : Matrix b b (LaurentSeries ℂ)) :
    tailTwist q m g (Pi.single k.2 (X ^ k.1)) = Pi.single k.2 (X ^ k.1) := by
  have h : tailPart m (Pi.single k.2 (X ^ k.1) : b → ℂ⟦X⟧) = 0 := by
    ext i j
    rw [coeff_tailPart, Pi.single_apply]
    split_ifs
    · rw [coeff_X_pow, if_neg (by omega)]
      rfl
    · rfl
    · rfl
  rw [tailTwist_apply, h, map_zero, sub_zero, add_zero]

section Word

variable {w : List (Matrix b b (LaurentSeries ℂ))ˣ}
  (hw : ∀ a ∈ w, ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix b b (LaurentSeries ℂ))ˣ) :
    Matrix b b (LaurentSeries ℂ)) i j).orderTop)

include hw

theorem isStandardFrom_wordFrame : IsStandardFrom (w.length * p) (wordFrame q p w) := fun k hk =>
  (laurentVector_wordTwist hw fun i => by
    rw [laurentVector_single]
    exact_mod_cast le_orderTop_standardFrame hk i).trans (laurentVector_single k)

/-- **The determinant of the twisted corner** is that of the projection of the frame. -/
theorem hasDet_projectionForm :
    HasDet (twistedCorner q p w) ((projectionForm b q).1 (wordFrame q p w)) := by
  refine ⟨w.length * p, fun n hn => ?_⟩
  rw [projectionForm_apply ((isStandardFrom_wordFrame hw).mono hn), ← Matrix.det_transpose,
    ← Matrix.det_submatrix_equiv_self (Equiv.prodComm b (Fin n))]
  refine congrArg Matrix.det (Matrix.ext fun k l => ?_)
  exact (LaurentSeries.coeff_coe_powerSeries
    (regularPart q (wordFrame q p w (k.2, k.1) l.1)) (l.2 : ℕ)).symm

/-- **The frame of a longer word.** -/
theorem wordFrame_cons {a : (Matrix b b (LaurentSeries ℂ))ˣ}
    {Y : Module.End ℂ (b → LaurentSeries ℂ)} {d : ℕ}
    (ha : ∀ v, (a : Matrix b b (LaurentSeries ℂ)).mulVec v = truncExp Y d v)
    (ha' : ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix b b (LaurentSeries ℂ))ˣ) :
      Matrix b b (LaurentSeries ℂ)) i j).orderTop) :
    wordFrame q p (a :: w) = movedFrame Y d ((w.length + 1) * p) (wordFrame q p w) := by
  funext k
  by_cases hk : k.1 < (w.length + 1) * p
  · rw [movedFrame, Finset.piecewise_eq_of_mem _ _ _ (mem_window.2 hk), ← ha, wordFrame, wordFrame,
      List.prod_cons, Units.val_mul, ← Matrix.mulVec_mulVec, wordTwist, Module.End.mul_apply,
      tailTwist_single hk]
  · rw [movedFrame, Finset.piecewise_eq_of_notMem _ _ _ fun h => hk (mem_window.1 h),
      isStandardFrom_wordFrame hw k ((Nat.mul_le_mul_right p (Nat.le_succ _)).trans (not_lt.1 hk))]
    exact isStandardFrom_wordFrame (List.forall_mem_cons.2 ⟨ha', hw⟩) k (not_lt.1 hk)

end Word

end BasicBundle.Theta
