/-
The squared norm of a one-form with values in the traceless matrices and the norm of a form with
values in a flat bundle.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Bochner
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Frame
import Canon.Published2.FlatForm.HalfSpace
import Mathlib.Analysis.Matrix.Normed

/-!
# The squared norm of a one-form with values in the traceless matrices

The proof of infinitesimal rigidity writes a traceless matrix with rows `b, a` and `c, -b` as the
triple `(a, b, c)`, and takes the squared norm of a one-form with such values in the triangular
frame of hyperbolic 3-space.  It is the squared norm of Matsushima and Murakami for the
representation of `SL(2, ℂ)` on the matrices by conjugation, with the norm that adds the squares of
the entries.

## Main results

* `Published2.Links.FlatForm.formDensity_eq_normSq`: the two squared norms agree.
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity
open scoped Manifold MatrixGroups Matrix.Norms.Frobenius

namespace Published2.Links.FlatForm

attribute [local instance] Published2.FlatForm.halfSpaceChart

/-- The representation of `SL(2, ℂ)` on the matrices by conjugation. -/
def conjugation :
    SL(2, ℂ) →* Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ (g : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
    LinearMap.mulRight ℝ ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))
  map_one' := by
    ext1 M
    simp
  map_mul' g h := by
    ext1 M
    simp [mul_assoc]

/-- The traceless matrix with rows `b, a` and `c, -b` of the triple `(a, b, c)`. -/
def toMatrix : (Fin 3 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun v := !![v 1, v 0; v 2, -v 1]
      map_add' v w := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' c v := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp }

theorem toMatrix_apply (v : Fin 3 → ℂ) : toMatrix v = !![v 1, v 0; v 2, -v 1] :=
  rfl

/-- The conjugation of a triple is that of its matrix. -/
theorem toMatrix_adVec (g : SL(2, ℂ)) (v : Fin 3 → ℂ) :
    toMatrix (adVec g v) = conjugation g (toMatrix v) := by
  have h : conjugation g (toMatrix v) = g.1 * (toMatrix v * (g⁻¹ : SL(2, ℂ)).1) := rfl
  rw [h, toMatrix_apply, toMatrix_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adVec, adjointMatrixHom, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The squared norm of a triple is that of its matrix. -/
theorem norm_toMatrix_sq (v : Fin 3 → ℂ) : ‖toMatrix v‖ ^ 2 = frobInner v v := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), frobInner_self,
    toMatrix_apply]
  simp [Fin.sum_univ_two]
  ring

/-- The squared norm of a one-form with values in the traceless matrices is that of the form with
values in the representation of `SL(2, ℂ)` by conjugation. -/
theorem formDensity_eq_normSq (A : UpperHalfSpace → ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (x : UpperHalfSpace) :
    formDensity (coords x) (A x) = Published2.FlatForm.normSq conjugation
      (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℝ) (Matrix (Fin 2) (Fin 2) ℂ)
        (0 : Fin 1) (toMatrix ∘L A y)) x := by
  have h : ∀ i, frobInner (frameTriple (coords x) (A x) i) (frameTriple (coords x) (A x) i) =
      ‖conjugation (toPointMatrix x)⁻¹ (toMatrix (A x (x.t • tangentBasis i)))‖ ^ 2 := fun i => by
    rw [← toMatrix_adVec, norm_toMatrix_sq, ← frameAd_coords]
    rfl
  refine (Finset.sum_congr rfl fun i _ => h i).trans <|
    ((Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp fun f =>
      ‖conjugation (toPointMatrix x)⁻¹ (toMatrix (A x (x.t • tangentBasis (f 0))))‖ ^ 2).trans ?_
  refine (one_mul _).symm.trans (congrArg₂ (· * ·) (by simp) rfl)

end Published2.Links.FlatForm

end
