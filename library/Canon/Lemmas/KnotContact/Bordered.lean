import Canon.Lemmas.KnotContact.AddStrand
import Canon.Lemmas.KnotContact.Augments

/-!
# The equations of an augmentation after a new last crossing

A character of the cords on one more strand is a character of the old cords with its values `u` on
the cords to the new strand and `w` on those from it, and its two cord matrices are the old ones
bordered by these values. Here the equations of augmentation of an extended twist followed by a
crossing and a scaling are written in these terms.
-/

noncomputable section

namespace KnotContact

open NgDGA Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A square matrix bordered by a last column, a last row and a corner. -/
def border {S : Type*} (M : Matrix (Fin n) (Fin n) S) (c r : Fin n → S) (d : S) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) S := fun i j =>
  Fin.lastCases (Fin.lastCases d r j) (fun i => Fin.lastCases (c i) (M i) j) i

section

variable {S : Type*} (M : Matrix (Fin n) (Fin n) S) (c r : Fin n → S) (d : S) (i j : Fin n)

/-- An inner entry of a bordered matrix. -/
@[simp]
theorem border_castSucc_castSucc : border M c r d i.castSucc j.castSucc = M i j := by
  simp [border]

/-- The last column of a bordered matrix. -/
@[simp]
theorem border_castSucc_last : border M c r d i.castSucc (Fin.last n) = c i := by
  simp [border]

/-- The last row of a bordered matrix. -/
@[simp]
theorem border_last_castSucc : border M c r d (Fin.last n) j.castSucc = r j := by
  simp [border]

/-- The corner of a bordered matrix. -/
@[simp]
theorem border_last_last : border M c r d (Fin.last n) (Fin.last n) = d := by
  simp [border]

end

/-- An extended matrix acts on a bordered one on its block and column. -/
theorem addStrand_mul_border (L M : Matrix (Fin n) (Fin n) R) (c r : Fin n → R) (d : R) :
    addStrand L * border M c r d = border (L * M) (L *ᵥ c) r d := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]

/-- An extended matrix acts from the right on a bordered one on its block and row. -/
theorem border_mul_addStrand (M N : Matrix (Fin n) (Fin n) R) (c r : Fin n → R) (d : R) :
    border M c r d * addStrand N = border (M * N) c (r ᵥ* N) d := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.vecMul, dotProduct]

variable (ε' : CordAlg R (Fin (n + 1)) →ₐ[R] R)

/-- The values of a character on the cords to the new strand. -/
def toLastVal (i : Fin n) : R :=
  ε' (FreeAlgebra.ι R (⟨(i.castSucc, Fin.last n), (Fin.castSucc_lt_last i).ne⟩ : OffDiag _))

/-- The values of a character on the cords from the new strand. -/
def fromLastVal (j : Fin n) : R :=
  ε' (FreeAlgebra.ι R (⟨(Fin.last n, j.castSucc), (Fin.castSucc_lt_last j).ne'⟩ : OffDiag _))

/-- The matrix `A` on one more strand is the old one bordered. -/
theorem mA_map_eq_border (μ U V : R) :
    (augWeight μ U V (n + 1)).mA.map ε' =
      border ((augWeight μ U V n).mA.map (ε'.comp cordEmb)) (toLastVal ε')
        (fun j => -(V * μ) * fromLastVal ε' j) (1 - V * μ) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Weight.mA, augWeight]
    | cast j =>
      simp [Weight.mA, augWeight, weighted, fromLastVal, (Fin.castSucc_lt_last j).ne',
        (Fin.castSucc_lt_last j).not_gt]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp [Weight.mA, augWeight, weighted, toLastVal, (Fin.castSucc_lt_last i).ne,
        Fin.castSucc_lt_last i]
    | cast j =>
      by_cases h : i = j <;>
        simp [Weight.mA, augWeight, weighted, h, Fin.castSucc_inj, apply_ite ε',
          apply_ite cordEmb]

/-- The matrix `Â` on one more strand is the old one bordered. -/
theorem mH_map_eq_border (μ U V : R) :
    (augWeight μ U V (n + 1)).mH.map ε' =
      border ((augWeight μ U V n).mH.map (ε'.comp cordEmb)) (fun i => U * toLastVal ε' i)
        (fun j => -μ * fromLastVal ε' j) (U - μ) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Weight.mH, augWeight]
    | cast j =>
      simp [Weight.mH, augWeight, weighted, fromLastVal, (Fin.castSucc_lt_last j).ne',
        (Fin.castSucc_lt_last j).not_gt]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp [Weight.mH, augWeight, weighted, toLastVal, (Fin.castSucc_lt_last i).ne,
        Fin.castSucc_lt_last i]
    | cast j =>
      by_cases h : i = j <;>
        simp [Weight.mH, augWeight, weighted, h, Fin.castSucc_inj, apply_ite ε',
          apply_ite cordEmb]

/-- The character on one more strand with given values on the old cords, to the new strand and
from it. -/
def borderChar (ε : CordAlg R (Fin n) →ₐ[R] R) (u w : Fin n → R) :
    CordAlg R (Fin (n + 1)) →ₐ[R] R :=
  FreeAlgebra.lift R fun x =>
    border (Matrix.of fun i j => if h : i = j then 0 else
      ε (FreeAlgebra.ι R (⟨(i, j), h⟩ : OffDiag _)))
      u w 0 x.1.1 x.1.2

/-- A bordered character restricts to the old one. -/
@[simp]
theorem borderChar_comp_cordEmb (ε : CordAlg R (Fin n) →ₐ[R] R) (u w : Fin n → R) :
    (borderChar ε u w).comp cordEmb = ε := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [borderChar, Function.comp_apply, AlgHom.comp_apply, cordEmb_ι,
    FreeAlgebra.lift_ι_apply]
  rw [border_castSucc_castSucc, Matrix.of_apply, dif_neg hij]

/-- The values of a bordered character on the cords to the new strand. -/
@[simp]
theorem toLastVal_borderChar (ε : CordAlg R (Fin n) →ₐ[R] R) (u w : Fin n → R) :
    toLastVal (borderChar ε u w) = u := by
  ext i
  simp only [toLastVal, borderChar, FreeAlgebra.lift_ι_apply]
  rw [border_castSucc_last]

/-- The values of a bordered character on the cords from the new strand. -/
@[simp]
theorem fromLastVal_borderChar (ε : CordAlg R (Fin n) →ₐ[R] R) (u w : Fin n → R) :
    fromLastVal (borderChar ε u w) = w := by
  ext j
  simp only [fromLastVal, borderChar, FreeAlgebra.lift_ι_apply]
  rw [border_last_castSucc]

variable {T : Twist R (Fin (n + 1))} {t : Twist R (Fin n)} (hT : Extends T t)
include hT

/-- The value of an extension on an old cord. -/
theorem Extends.eval_cord (x : CordAlg R (Fin n)) :
    ε' (T.φ (cordEmb x)) = ε'.comp cordEmb (t.φ x) := by
  rw [← AlgHom.comp_apply T.φ, hT.cord]
  rfl

/-- The value of an extension on a cord to the new strand. -/
theorem Extends.eval_to_last (i : Fin n) :
    ε' (T.φ (FreeAlgebra.ι R
        (⟨(i.castSucc, Fin.last n), (Fin.castSucc_lt_last i).ne⟩ : OffDiag _))) =
      (t.L.map (ε'.comp cordEmb) *ᵥ toLastVal ε') i := by
  simp [hT.to_last, Matrix.mulVec, dotProduct, toLastVal]

/-- The value of an extension on a cord from the new strand. -/
theorem Extends.eval_from_last (j : Fin n) :
    ε' (T.φ (FreeAlgebra.ι R
        (⟨(Fin.last n, j.castSucc), (Fin.castSucc_lt_last j).ne'⟩ : OffDiag _))) =
      (fromLastVal ε' ᵥ* t.R'.map (ε'.comp cordEmb)) j := by
  simp [hT.from_last, Matrix.vecMul, dotProduct, fromLastVal]

variable {p q : Fin (n + 1)} (hpq : p ≠ q) (v : Fin (n + 1) → Rˣ)

/-- The left matrix of an extension followed by a crossing and a scaling, evaluated. -/
theorem Extends.eval_left :
    (T * swapTwist R hpq * scaleTwist v).L.map ε' =
      Matrix.diagonal (fun i => (v i : R)) *
        (swapMat p q (ε' (T.φ (FreeAlgebra.ι R (⟨(q, p), hpq.symm⟩ : OffDiag _)))) *
          addStrand (t.L.map (ε'.comp cordEmb))) := by
  simp only [Twist.mul_L, scaleTwist, swapTwist, Matrix.map_mul, swapMat_map, hT.left,
    addStrand_map, Matrix.map_map]
  simp [Matrix.diagonal_map, Function.comp_def]

/-- The right matrix of an extension followed by a crossing and a scaling, evaluated. -/
theorem Extends.eval_right :
    (T * swapTwist R hpq * scaleTwist v).R'.map ε' =
      addStrand (t.R'.map (ε'.comp cordEmb)) *
        swapMat p q (ε' (T.φ (FreeAlgebra.ι R (⟨(p, q), hpq⟩ : OffDiag _)))) *
          Matrix.diagonal (fun i => (((v i)⁻¹ : Rˣ) : R)) := by
  simp only [Twist.mul_R', scaleTwist, swapTwist, Matrix.map_mul, swapMat_map, hT.right,
    addStrand_map, Matrix.map_map]
  simp [Matrix.diagonal_map, Function.comp_def]

omit hT in
/-- The endomorphism of a twist followed by a crossing and a scaling on a cord, evaluated. -/
theorem eval_phi_mul_swapTwist_mul_scaleTwist (T : Twist R (Fin (n + 1)))
    (x : OffDiag (Fin (n + 1))) :
    ε' ((T * swapTwist R hpq * scaleTwist v).φ (FreeAlgebra.ι R x)) =
      (v x.1.1 : R) * ((v x.1.2)⁻¹ : Rˣ) * ε' (T.φ (swapVal R hpq x)) := by
  simp [scaleTwist, swapTwist]

end KnotContact
