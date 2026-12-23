/-
Rotations of the sphere of `ℂ²` and the isotopies they give.
-/
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.TransverseCLink.Coordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Unitary rotations

For a unit vector `p` of `ℂ²` the unitary map `Knot.unitary p` carries `(0, -1)` to `p`; along a
path of unit vectors from `(0, -1)`, followed by the turn of the second coordinate by `-i`, its
inverse gives an isotopy of links (`Knot.isotopicB_turned`).
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Complex Knot.TransverseCLink

noncomputable section

namespace Knot

/-- The unitary map of determinant one with `(0, -1) ↦ p`. -/
def unitary (p w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-(conj (p 1)) * w 0 - p 0 * w 1, conj (p 0) * w 0 - p 1 * w 1]

/-- The inverse of `unitary p`. -/
def unitaryInv (p w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-(p 1) * w 0 + p 0 * w 1, -(conj (p 0)) * w 0 - conj (p 1) * w 1]

/-- The image of `(0, -1)`. -/
theorem unitary_apply_pole (p : Fin 2 → ℂ) : unitary p ![0, -1] = p := by
  funext j
  fin_cases j <;> simp [unitary]

/-- The map is homogeneous. -/
theorem unitary_smul (p w : Fin 2 → ℂ) (c : ℂ) : unitary p (c • w) = c • unitary p w := by
  funext j
  fin_cases j <;> simp [unitary] <;> ring

/-- The inverse at `(0, -1)` is the identity. -/
theorem unitaryInv_pole (w : Fin 2 → ℂ) : unitaryInv ![0, -1] w = w := by
  funext j
  fin_cases j <;> simp [unitaryInv]

variable {p : Fin 2 → ℂ} (hp : ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 = 1)

include hp in
/-- The norm of a unit vector in terms of conjugates. -/
theorem conj_mul_add_conj_mul : conj (p 0) * p 0 + conj (p 1) * p 1 = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact_mod_cast hp

include hp in
/-- The inverse is a right inverse. -/
theorem unitary_unitaryInv (w : Fin 2 → ℂ) : unitary p (unitaryInv p w) = w := by
  funext j
  fin_cases j <;> simp [unitary, unitaryInv]
  · linear_combination w 0 * conj_mul_add_conj_mul hp
  · linear_combination w 1 * conj_mul_add_conj_mul hp

include hp in
/-- The inverse is a left inverse. -/
theorem unitaryInv_unitary (w : Fin 2 → ℂ) : unitaryInv p (unitary p w) = w := by
  funext j
  fin_cases j <;> simp [unitary, unitaryInv]
  · linear_combination w 0 * conj_mul_add_conj_mul hp
  · linear_combination w 1 * conj_mul_add_conj_mul hp

include hp in
/-- The inverse preserves the hermitian product. -/
theorem hermitian_unitaryInv (v w : Fin 2 → ℂ) :
    hermitian (unitaryInv p v) (unitaryInv p w) = hermitian v w := by
  simp only [hermitian, unitaryInv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_add, map_sub, map_mul, map_neg, Complex.conj_conj]
  linear_combination (conj (v 0) * w 0 + conj (v 1) * w 1) * conj_mul_add_conj_mul hp

include hp in
/-- The map preserves the norm. -/
theorem norm_sq_unitary (w : Fin 2 → ℂ) :
    ‖unitary p w 0‖ ^ 2 + ‖unitary p w 1‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  have h := congrArg Complex.re
    (hermitian_unitaryInv hp (unitary p w) (unitary p w))
  rw [unitaryInv_unitary hp] at h
  simp only [hermitian, Fin.sum_univ_two, ← Complex.normSq_eq_conj_mul_self, Complex.add_re,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
  exact h.symm

include hp in
/-- The inverse preserves the norm. -/
theorem norm_sq_unitaryInv (w : Fin 2 → ℂ) :
    ‖unitaryInv p w 0‖ ^ 2 + ‖unitaryInv p w 1‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  conv_rhs => rw [← unitary_unitaryInv hp w, norm_sq_unitary hp]

/-- The inverse rotation followed by the turn `b ↦ c b`, as a real linear map. -/
def turnedRotation (p : Fin 2 → ℂ) (c : ℂ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![unitaryInv p w 0, c * unitaryInv p w 1]
      map_add' := fun v w => by
        funext j
        fin_cases j <;> simp [unitaryInv] <;> ring
      map_smul' := fun r w => by
        funext j
        fin_cases j <;> simp [unitaryInv, Complex.real_smul] <;> ring }

/-- The values of the turned rotation. -/
theorem turnedRotation_apply (p w : Fin 2 → ℂ) (c : ℂ) :
    turnedRotation p c w = ![unitaryInv p w 0, c * unitaryInv p w 1] := rfl

include hp in
/-- The turned rotation is injective. -/
theorem turnedRotation_injective {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (turnedRotation p c) := by
  intro v w h
  rw [turnedRotation_apply, turnedRotation_apply] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  rw [← unitary_unitaryInv hp v, ← unitary_unitaryInv hp w]
  congr 1
  funext j
  fin_cases j
  exacts [h0, mul_left_cancel₀ hc h1]

include hp in
/-- Every unit vector is joined to `(0, -1)` by a smooth path of unit vectors. -/
theorem exists_unitPath :
    ∃ P : ℝ → Fin 2 → ℂ, ContDiff ℝ ∞ P ∧ P 0 = ![0, -1] ∧ P 1 = p ∧
      ∀ u, ‖P u 0‖ ^ 2 + ‖P u 1‖ ^ 2 = 1 := by
  set θ := Real.arcsin ‖p 0‖ with hθ
  have hle : ‖p 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖p 1‖, norm_nonneg (p 0)]
  have hsin : Real.sin θ = ‖p 0‖ :=
    Real.sin_arcsin (le_trans (by norm_num) (norm_nonneg _)) hle
  have hcos : Real.cos θ = ‖p 1‖ := by
    rw [hθ, Real.cos_arcsin, sub_eq_of_eq_add' hp.symm, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨fun u => ![(Real.sin (u * θ) : ℂ) * exp ((arg (p 0) : ℂ) * I),
    -((Real.cos (u * θ) : ℂ) * exp ((u * arg (-p 1) : ℝ) * I))], ?_, ?_, ?_, fun u => ?_⟩
  · refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · exact ((Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))).mul contDiff_const)
    · exact ((Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))).mul
          (((Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul
            contDiff_const).cexp)).neg
  · simp
  · funext j
    fin_cases j
    · simp [hsin, norm_mul_exp_arg_mul_I, -Complex.ofReal_sin]
    · have h := norm_mul_exp_arg_mul_I (-p 1)
      rw [norm_neg] at h
      simp [hcos, h, -Complex.ofReal_cos]
  · simp [Complex.norm_exp_ofReal_mul_I, -Complex.ofReal_mul, -Complex.ofReal_sin,
      -Complex.ofReal_cos]

include hp in
/-- **Rotations of the sphere move links by isotopies.** -/
theorem isotopicB_turned {m : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hK : ∀ i t, toC2 (K i t) = turnedRotation p (-I) (toC2 (L i t))) : L.IsotopicB K := by
  obtain ⟨P, hP, hP0, hP1, hPn⟩ := exists_unitPath hp
  let c : ℝ → ℂ := fun u => exp ((-(Real.pi / 2 * u) : ℝ) * I)
  have hc : ContDiff ℝ ∞ c :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).neg).mul
      contDiff_const).cexp
  have hcn : ∀ u, ‖c u‖ = 1 := fun u => Complex.norm_exp_ofReal_mul_I _
  refine Link.isotopic_of_sphereCurveFamily L K
    (fun u i t => coordsEquiv.symm (turnedRotation (P u) (c u) (toC2 (L i t)))) (fun i => ?_)
    (fun u _ i t => ?_) (fun u _ i t => ?_) (fun u _ i t => ?_) (fun u _ i j s t h => ?_)
    (fun i t => ?_) (fun i t => ?_)
  · simp only [turnedRotation_apply, unitaryInv]
    refine coordsEquiv.symm.contDiff.comp (contDiff_pi.2 fun j => ?_)
    have hp : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 k := fun k =>
      (contDiff_pi.1 hP k).comp contDiff_fst
    have hl : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × ℝ => toC2 (L i q.2) k := fun k =>
      (contDiff_pi.1 (contDiff_toC2_link L i) k).comp contDiff_snd
    have hcj : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × ℝ => conj (P q.1 k) := fun k =>
      Complex.conjCLE.contDiff.comp (hp k)
    fin_cases j <;> simp
    · exact (((hp 1).mul (hl 0)).neg).add ((hp 0).mul (hl 1))
    · exact (hc.comp contDiff_fst).mul ((((hcj 0).mul (hl 0)).neg).sub ((hcj 1).mul (hl 1)))
  · rw [mem_sphere_iff, toC2_coordsEquiv_symm, turnedRotation_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul, hcn,
      one_mul]
    rw [norm_sq_unitaryInv (hPn u)]
    exact mem_sphere_iff.1 (L i t).2
  · show coordsEquiv.symm _ = coordsEquiv.symm _
    rw [L.periodic i t]
  · have h := ((coordsEquiv.symm.toContinuousLinearMap.comp
      (turnedRotation (P u) (c u))).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_velocity L i t))
    refine ne_of_eq_of_ne h.deriv fun h0 => velocity_ne_zero L i t ?_
    exact turnedRotation_injective (hPn u) (Complex.exp_ne_zero _)
      ((coordsEquiv.symm.map_eq_zero_iff.1 h0).trans (map_zero _).symm)
  · exact L.injective (Subtype.ext (coordsEquiv.injective (turnedRotation_injective (hPn u)
      (Complex.exp_ne_zero _) (coordsEquiv.symm.injective h))))
  · have h0 : c 0 = 1 := by simp [c]
    rw [hP0, h0, turnedRotation_apply, unitaryInv_pole, one_mul]
    refine coordsEquiv.injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext j
    fin_cases j <;> rfl
  · have h1 : c 1 = -I := by
      simp [c, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    rw [hP1, h1, ← hK i t]
    exact coordsEquiv.symm_apply_apply _

end Knot

end
