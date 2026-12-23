/-
Matrices from their plane rows and a third row.
-/
import Canon.Lemmas.HigherFusion.Ribbon.FrameExtension
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The third row of a frame

A matrix with given first two rows has as determinant the scalar product of its third row with
their cross product.  When the two rows map onto the plane the cross product is not zero, so
adding a positive multiple of it to the third row increases the determinant.

## Main definitions

* `HigherFusion.frameMatrix R r`: the matrix with the rows of `R` and the row `r`.
* `HigherFusion.rowCross R`: the cross product of the rows of `R`.
* `HigherFusion.pushThird A c`: the third row moved by `c` times the cross product.
-/

open scoped Matrix unitInterval

open Set

noncomputable section

namespace HigherFusion

/-- The matrix with the rows of a map to the plane and a third row. -/
def frameMatrix (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  setPlaneRows (Matrix.of fun _ => r) R

/-- The cross product of the two rows of a map to the plane. -/
def rowCross (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) : Fin 3 → ℝ :=
  (fun j => R (Pi.single j 1) 0) ⨯₃ fun j => R (Pi.single j 1) 1

/-- The rows of the matrix. -/
theorem frameMatrix_eq (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    frameMatrix R r =
      Matrix.of ![fun j => R (Pi.single j 1) 0, fun j => R (Pi.single j 1) 1, r] := by
  ext i j
  fin_cases i <;> simp [frameMatrix, setPlaneRows, Fin.snoc]

/-- The determinant is linear in the third row. -/
theorem det_frameMatrix (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    (frameMatrix R r).det = r ⬝ᵥ rowCross R := by
  rw [frameMatrix_eq, Matrix.det_fin_three]
  simp [rowCross, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The plane rows of the matrix. -/
@[simp]
theorem planeRows_frameMatrix (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    planeRows (frameMatrix R r) = R :=
  planeRows_setPlaneRows _ _

/-- A matrix from its rows. -/
theorem frameMatrix_planeRows (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frameMatrix (planeRows A) (A 2) = A := by
  ext i j
  cases i using Fin.lastCases with
  | last => exact congrFun (setPlaneRows_last _ _) j
  | cast i => simp [frameMatrix, setPlaneRows_castSucc, planeRows_apply]

/-- The third row of the matrix. -/
theorem frameMatrix_two (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    frameMatrix R r 2 = r :=
  setPlaneRows_last _ R

/-- The cross product of rows onto the plane is not zero. -/
theorem rowCross_dotProduct_self_pos {R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (h : Function.Surjective R) : 0 < rowCross R ⬝ᵥ rowCross R := by
  have hne : rowCross R ≠ 0 := by
    rw [rowCross, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro s t hst
    have hv : ∀ v, s * R v 0 + t * R v 1 = 0 := fun v => by
      have hlin : s • (LinearMap.proj (0 : Fin 2)).comp R.toLinearMap +
          t • (LinearMap.proj (1 : Fin 2)).comp R.toLinearMap = 0 :=
        LinearMap.pi_ext' fun j => LinearMap.ext_ring (by simpa using congrFun hst j)
      simpa using LinearMap.congr_fun hlin v
    obtain ⟨v, hv'⟩ := h ![s, t]
    have := hv v
    simp [hv'] at this
    constructor <;> nlinarith
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

/-- A combination of a third row and the cross product. -/
theorem det_frameMatrix_add (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (r : Fin 3 → ℝ) (a c : ℝ) :
    (frameMatrix R (a • r + c • rowCross R)).det =
      a * (frameMatrix R r).det + c * (rowCross R ⬝ᵥ rowCross R) := by
  simp [det_frameMatrix, add_dotProduct, smul_dotProduct]

/-- The matrix from rows is continuous in them. -/
theorem continuous_frameMatrix :
    Continuous fun p : ((Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) × (Fin 3 → ℝ) => frameMatrix p.1 p.2 :=
  continuous_setPlaneRows.comp
    ((continuous_matrix fun _ j => (continuous_apply j).comp continuous_snd).prodMk continuous_fst)

/-- The cross product is continuous in the rows. -/
theorem continuous_rowCross : Continuous rowCross := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [rowCross, crossProduct] <;> fun_prop

/-- A matrix with its third row moved by a multiple of the cross product of the others. -/
def pushThird (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (planeRows A) (A 2 + c • rowCross (planeRows A))

/-- Moving the third row keeps the plane rows. -/
@[simp]
theorem planeRows_pushThird (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    planeRows (pushThird A c) = planeRows A :=
  planeRows_frameMatrix _ _

/-- Moving by zero. -/
@[simp]
theorem pushThird_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : pushThird A 0 = A := by
  simp [pushThird, frameMatrix_planeRows]

/-- The determinant after moving. -/
theorem det_pushThird (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    (pushThird A c).det = A.det + c * (rowCross (planeRows A) ⬝ᵥ rowCross (planeRows A)) := by
  have h := det_frameMatrix_add (planeRows A) (A 2) 1 c
  rwa [one_smul, one_mul, frameMatrix_planeRows] at h

/-- Moving is continuous. -/
theorem continuous_pushThird :
    Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × ℝ => pushThird p.1 p.2 := by
  have hrow : Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × ℝ => planeRows p.1 := by
    refine continuous_clm_apply.2 fun v => continuous_pi fun i => ?_
    simp only [planeRows_apply, Matrix.mulVec, dotProduct]
    fun_prop
  exact continuous_frameMatrix.comp (hrow.prodMk
    (((continuous_apply (2 : Fin 3)).comp continuous_fst).add
      (continuous_snd.smul (continuous_rowCross.comp hrow))))

end HigherFusion

end
