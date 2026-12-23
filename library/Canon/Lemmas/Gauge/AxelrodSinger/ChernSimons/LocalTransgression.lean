/-
The square of the curvature of a vector valued one-form is exact.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.TwistedForm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Fin

/-!
# The transgression of the square of the curvature

A one-form `a` with values in three-space, acting by the cross product, has the curvature
`F = da + a × a`.  The four-form `∑ F_i ∧ F_i` is the exterior derivative of the three-form
`∑ a_i ∧ da_i + 2 a_0 ∧ a_1 ∧ a_2`.  The curvature follows smooth maps by pull-back.

## Main definitions

* `Gauge.AxelrodSinger.connectionDifferential`: the components of `da` at a point.
* `Gauge.AxelrodSinger.transgressionValue`: the three-form.

## Main results

* `Gauge.AxelrodSinger.sum_fourValue_curvature`: it is a transgression.
* `Gauge.AxelrodSinger.curvature_pullback`: naturality.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold3.KKT (curvature curvature_apply cross cross_apply fourValue)
open scoped ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The component `i` at `q` of the exterior derivative of the one-form `a`. -/
def connectionDifferential (a : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)) (q : P) (i : Fin 3) :
    P →ₗ[ℝ] P →ₗ[ℝ] ℝ :=
  (fderiv ℝ a q - (fderiv ℝ a q).flip).toLinearMap₁₂.compr₂
    (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

theorem connectionDifferential_apply (a : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)) (q : P) (i : Fin 3)
    (X Z : P) :
    connectionDifferential a q i X Z = fderiv ℝ a q X Z i - fderiv ℝ a q Z X i := by
  simp [connectionDifferential]

/-- The value on three vectors of `∑ a_i ∧ da_i + 2 a_0 ∧ a_1 ∧ a_2` at `q`. -/
def transgressionValue (a : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)) (q u v w : P) : ℝ :=
  (∑ i, (a q u i * connectionDifferential a q i v w - a q v i * connectionDifferential a q i u w +
      a q w i * connectionDifferential a q i u v)) +
    2 * (a q u 0 * (a q v 1 * a q w 2 - a q w 1 * a q v 2) -
      a q v 0 * (a q u 1 * a q w 2 - a q w 1 * a q u 2) +
      a q w 0 * (a q u 1 * a q v 2 - a q v 1 * a q u 2))

/-- The antisymmetrised square of an antisymmetric form on four vectors. -/
theorem fourValue_self {α : P →ₗ[ℝ] P →ₗ[ℝ] ℝ} (h : ∀ X Z, α X Z = -α Z X) (Y : Fin 4 → P) :
    fourValue α α Y = 8 * (α (Y 0) (Y 1) * α (Y 2) (Y 3) - α (Y 0) (Y 2) * α (Y 1) (Y 3) +
      α (Y 0) (Y 3) * α (Y 1) (Y 2)) := by
  have h₂ : ∀ p e, Equiv.Perm.decomposeFin.symm (p, e) (2 : Fin 4) = Equiv.swap 0 p (e 1).succ :=
    fun p e => Equiv.Perm.decomposeFin_symm_apply_succ e p 1
  have h₃ : ∀ p e, Equiv.Perm.decomposeFin.symm (p, e) (3 : Fin 4) = Equiv.swap 0 p (e 2).succ :=
    fun p e => Equiv.Perm.decomposeFin_symm_apply_succ e p 2
  have k₂ : ∀ p e, Equiv.Perm.decomposeFin.symm (p, e) (2 : Fin 3) = Equiv.swap 0 p (e 1).succ :=
    fun p e => Equiv.Perm.decomposeFin_symm_apply_succ e p 1
  rw [fourValue, Finset.univ_perm_fin_succ, Finset.sum_map]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fintype.sum_unique, Equiv.toEmbedding_apply, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.default_eq]
  simp [h₂, h₃, k₂, Equiv.swap_apply_def, Fin.ext_iff]
  rw [h (Y 1) (Y 0), h (Y 2) (Y 0), h (Y 3) (Y 0), h (Y 2) (Y 1), h (Y 3) (Y 1), h (Y 3) (Y 2)]
  ring

/-- The curvature is antisymmetric. -/
theorem curvature_swap (a : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)) (q : P) (i : Fin 3) (X Z : P) :
    curvature (a q).toLinearMap (connectionDifferential a q) i X Z =
      -curvature (a q).toLinearMap (connectionDifferential a q) i Z X := by
  fin_cases i <;> simp [curvature_apply, connectionDifferential_apply, cross_apply] <;> ring

set_option maxHeartbeats 1000000 in
-- the last step is a polynomial identity with some thousand terms
/-- **The square of the curvature is a transgression.** -/
theorem sum_fourValue_curvature {a : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)} {q : P}
    (ha : ContDiffAt ℝ 2 a q) (Y : Fin 4 → P) :
    ∑ i, fourValue (curvature (a q).toLinearMap (connectionDifferential a q) i)
        (curvature (a q).toLinearMap (connectionDifferential a q) i) Y =
      4 * (fderiv ℝ (fun y => transgressionValue a y (Y 1) (Y 2) (Y 3)) q (Y 0) -
        fderiv ℝ (fun y => transgressionValue a y (Y 0) (Y 2) (Y 3)) q (Y 1) +
        fderiv ℝ (fun y => transgressionValue a y (Y 0) (Y 1) (Y 3)) q (Y 2) -
        fderiv ℝ (fun y => transgressionValue a y (Y 0) (Y 1) (Y 2)) q (Y 3)) := by
  have h1 : DifferentiableAt ℝ a q := ha.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ a) q :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ a q := ha.isSymmSndFDerivAt (by simp)
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  -- the first derivatives of the entries
  have hg : ∀ (u : P) (i : Fin 3), HasFDerivAt (fun y => a y u i)
      ((π i).comp ((fderiv ℝ a q).flip u)) q := fun u i =>
    (π i).hasFDerivAt.comp q
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) u).hasFDerivAt.comp q h1.hasFDerivAt)
  have hh : ∀ (u v : P) (i : Fin 3), HasFDerivAt (fun y => connectionDifferential a y i u v)
      ((π i).comp ((((fderiv ℝ (fderiv ℝ a) q).flip u).flip v) -
        (((fderiv ℝ (fderiv ℝ a) q).flip v).flip u))) q := fun u v i => by
    have hd : ∀ u v : P, HasFDerivAt (fun y => fderiv ℝ a y u v)
        (((fderiv ℝ (fderiv ℝ a) q).flip u).flip v) q := fun u v => by
      simpa using (h2.hasFDerivAt.clm_apply (hasFDerivAt_const u q)).clm_apply (hasFDerivAt_const v q)
    refine ((π i).hasFDerivAt.comp q ((hd u v).sub (hd v u))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    simp [connectionDifferential_apply, π]
  have hτ : ∀ u v w : P, HasFDerivAt (fun y => transgressionValue a y u v w) _ q := fun u v w =>
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((((hg u i).fun_mul (hh v w i)).fun_sub ((hg v i).fun_mul (hh u w i))).fun_add
        ((hg w i).fun_mul (hh u v i)))).fun_add
      (((((hg u 0).fun_mul (((hg v 1).fun_mul (hg w 2)).fun_sub ((hg w 1).fun_mul (hg v 2)))).fun_sub
        ((hg v 0).fun_mul (((hg u 1).fun_mul (hg w 2)).fun_sub ((hg w 1).fun_mul (hg u 2))))).fun_add
        ((hg w 0).fun_mul
          (((hg u 1).fun_mul (hg v 2)).fun_sub ((hg v 1).fun_mul (hg u 2))))).const_mul 2)
  simp only [(hτ _ _ _).fderiv, fourValue_self (curvature_swap a q _), Fin.sum_univ_three]
  simp only [curvature_apply, cross_apply, connectionDifferential_apply, π,
    ContinuousLinearMap.coe_coe, add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [hsymm.eq (Y 1) (Y 0), hsymm.eq (Y 2) (Y 0), hsymm.eq (Y 3) (Y 0), hsymm.eq (Y 2) (Y 1),
    hsymm.eq (Y 3) (Y 1), hsymm.eq (Y 3) (Y 2)]
  ring

/-- **The curvature follows maps by pull-back.** -/
theorem curvature_pullback {a : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)} {φ : Q → P} {q : Q}
    (ha : DifferentiableAt ℝ a (φ q)) (hφ : ContDiffAt ℝ 2 φ q) (i : Fin 3) (X Z : Q) :
    curvature ((a (φ q)).comp (fderiv ℝ φ q)).toLinearMap
        (connectionDifferential (fun y => (a (φ y)).comp (fderiv ℝ φ y)) q) i X Z =
      curvature (a (φ q)).toLinearMap (connectionDifferential a (φ q)) i (fderiv ℝ φ q X)
        (fderiv ℝ φ q Z) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hb := ((ha.hasFDerivAt.comp q (hφ.differentiableAt (by simp)).hasFDerivAt).clm_comp
    hd.hasFDerivAt).fderiv
  simp only [curvature_apply, connectionDifferential_apply, Function.comp_def] at hb ⊢
  rw [hb]
  simp [(hφ.isSymmSndFDerivAt (by simp)).eq Z X]

end Gauge.AxelrodSinger

end
