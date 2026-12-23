/-
The Eichler integral of a quadratic differential and its vector field.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms

/-!
# Eichler integrals of quadratic differentials

A holomorphic quadratic differential `q` of a quotient of the half-plane, times the quadratic vector
fields, has a primitive with values in the matrices of trace zero.  Its real part changes by a
cocycle under the group, and as a vector field on the half-plane it has the derivative
`∂̄ = 2y² q̄`.

## Main definitions

* `FurtherNotions.HitchinFormula.quadraticDifferentials`: the quadratic differentials.
* `FurtherNotions.HitchinFormula.eichlerIntegral`: the primitive.
* `FurtherNotions.HitchinFormula.eichlerCocycle`: the cocycle of its real part.
* `FurtherNotions.HitchinFormula.eichlerField`: the vector field.

## Main results

* `FurtherNotions.HitchinFormula.eichlerCocycle_mul`: the cocycle equation.
* `FurtherNotions.HitchinFormula.eichlerField_moebius`: the field under the group.
* `FurtherNotions.HitchinFormula.dzbar_eichlerField`: its derivative.
-/

open Complex Matrix Filter
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- The matrix `(z, 1)ᵀ (1, -z)`: the trace of its product with a matrix is the value at `z` of the
vector field of this matrix on the half-plane. -/
def fieldMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, -z ^ 2; 1, -z]

/-- The complex matrix of a real one. -/
abbrev complexify : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
  ofRealHom.mapMatrix

/-- The complex matrix of the inverse. -/
theorem complexify_inv_mul (a : SL(2, ℝ)) : complexify a⁻¹.1 * complexify a.1 = 1 :=
  (map_mul _ _ _).symm.trans
    ((congrArg complexify (congrArg Subtype.val (inv_mul_cancel a))).trans (map_one _))

/-- The vector fields under a transformation. -/
theorem fieldMatrix_moebius (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    automorphyFactor a z ^ 2 • fieldMatrix (moebius a z) =
      complexify a.1 * fieldMatrix z * complexify a⁻¹.1 := by
  have h0 := denom_moebius_ne_zero a hz
  have h1 : a⁻¹.1 = !![a 1 1, -a 0 1; -a 1 0, a 0 0] := adjugate_fin_two _
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fieldMatrix, moebius, automorphyFactor, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

variable {Γ : Type*} [Group Γ]

/-- The holomorphic quadratic differentials of the quotient of the half-plane, continued by zero
outside the half-plane. -/
def quadraticDifferentials (ι : Γ →* SL(2, ℝ)) : Submodule ℂ (ℂ → ℂ) where
  carrier := {q | DifferentiableOn ℂ q upperHalfPlaneSet ∧
    (∀ γ, ∀ z ∈ upperHalfPlaneSet, q (moebius (ι γ) z) = automorphyFactor (ι γ) z ^ 4 * q z) ∧
    ∀ z ∉ upperHalfPlaneSet, q z = 0}
  add_mem' := fun {p q} hp hq => ⟨hp.1.add hq.1, fun γ z hz => by
    rw [Pi.add_apply, Pi.add_apply, hp.2.1 γ z hz, hq.2.1 γ z hz, mul_add], fun z hz => by
    rw [Pi.add_apply, hp.2.2 z hz, hq.2.2 z hz, add_zero]⟩
  zero_mem' := ⟨differentiableOn_const 0, by simp, by simp⟩
  smul_mem' := fun a q hq => ⟨hq.1.const_smul a, fun γ z hz => by
    rw [Pi.smul_apply, Pi.smul_apply, hq.2.1 γ z hz, smul_eq_mul, smul_eq_mul, mul_left_comm],
    fun z hz => by rw [Pi.smul_apply, hq.2.2 z hz, smul_zero]⟩

variable {ι : Γ →* SL(2, ℝ)}

/-- The product of a quadratic differential with the vector fields has a primitive. -/
theorem exists_eichlerIntegral (q : quadraticDifferentials ι) :
    ∃ P : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, ∀ z ∈ upperHalfPlaneSet,
      HasDerivAt (fun w => P w i j) (q.1 z * fieldMatrix z i j) z) ∧ P I = 0 := by
  have h : ∀ i j, DifferentiableOn ℂ (fun z => q.1 z * fieldMatrix z i j) upperHalfPlaneSet :=
    fun i j => q.2.1.mul <| by
      fin_cases i <;> fin_cases j <;> simp only [fieldMatrix] <;> simp <;> fun_prop
  choose P hP hI using fun i j => exists_primitive_eq_zero (h i j)
  exact ⟨fun z => of fun i j => P i j z, hP, Matrix.ext hI⟩

/-- The primitive of the product of a quadratic differential with the vector fields that vanishes at
`i`. -/
def eichlerIntegral (q : quadraticDifferentials ι) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  (exists_eichlerIntegral q).choose

variable (q : quadraticDifferentials ι)

/-- Its derivative. -/
theorem hasDerivAt_eichlerIntegral (i j : Fin 2) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (fun w => eichlerIntegral q w i j) (q.1 z * fieldMatrix z i j) z :=
  (exists_eichlerIntegral q).choose_spec.1 i j z hz

/-- Its value at `i`. -/
theorem eichlerIntegral_I : eichlerIntegral q I = 0 :=
  (exists_eichlerIntegral q).choose_spec.2

variable {q} in
/-- The primitive is determined by its derivative and its value at `i`. -/
theorem eichlerIntegral_eq {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hP : ∀ i j, ∀ z ∈ upperHalfPlaneSet,
    HasDerivAt (fun w => P w i j) (q.1 z * fieldMatrix z i j) z) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : P z = eichlerIntegral q z + P I := by
  ext i j
  exact eqOn_of_hasDerivAt (hP i j)
    (fun w hw => (hasDerivAt_eichlerIntegral q i j hw).add_const (P I i j))
    (by simp [eichlerIntegral_I]) hz

/-- The primitive under a transformation of the group. -/
theorem eichlerIntegral_moebius (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    eichlerIntegral q (moebius (ι γ) z) = complexify (ι γ).1 * eichlerIntegral q z *
      complexify (ι γ)⁻¹.1 + eichlerIntegral q (moebius (ι γ) I) := by
  set A := complexify (ι γ).1
  set B := complexify (ι γ)⁻¹.1
  have h1 : B * A = 1 := complexify_inv_mul (ι γ)
  have h2 : ∀ X, A * (B * X * A) * B = X := fun X => by
    have h3 := mul_eq_one_comm.1 h1
    rw [← mul_assoc, ← mul_assoc, h3, one_mul, mul_assoc, h3, mul_one]
  have h3 := eichlerIntegral_eq (q := q) (P := fun z => B * eichlerIntegral q (moebius (ι γ) z) * A)
    (fun i j w hw => ?_) hz
  · rw [← h2 (eichlerIntegral q (moebius (ι γ) z)), h3, mul_add, add_mul, h2]
  have h4 : ∀ k l, HasDerivAt (fun w => eichlerIntegral q (moebius (ι γ) w) k l)
      (q.1 w * (A * fieldMatrix w * B) k l) w := fun k l => by
    refine ((hasDerivAt_eichlerIntegral q k l (moebius_mem (ι γ) hw)).comp w
      (hasDerivAt_moebius (ι γ) hw)).congr_deriv ?_
    have h5 : automorphyFactor (ι γ) w ≠ 0 := automorphyFactor_ne_zero _ hw
    rw [← fieldMatrix_moebius _ hw, q.2.2.1 γ w hw, Matrix.smul_apply, smul_eq_mul]
    change _ * (automorphyFactor (ι γ) w ^ 2)⁻¹ = _
    field_simp
  have h6 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h4 k l).const_mul (B i k)).mul_const (A l j)
  refine (h6.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_deriv ?_
  · simp only [Matrix.mul_apply]
  · have h7 : B * (A * fieldMatrix w * B) * A = fieldMatrix w := by
      rw [mul_assoc A, ← mul_assoc B A, h1, one_mul, mul_assoc (fieldMatrix w), h1, mul_one]
    generalize A * fieldMatrix w * B = N at h7
    rw [← h7]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- The trace of the primitive is zero. -/
theorem trace_eichlerIntegral {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (eichlerIntegral q z).trace = 0 := by
  refine (trace_fin_two _).trans (eqOn_of_hasDerivAt (q := 0) (G := fun _ => 0)
    (F := fun w => eichlerIntegral q w 0 0 + eichlerIntegral q w 1 1) (fun w hw => ?_)
    (fun w _ => hasDerivAt_const w 0) (by simp [eichlerIntegral_I]) hz)
  exact ((hasDerivAt_eichlerIntegral q 0 0 hw).add
    (hasDerivAt_eichlerIntegral q 1 1 hw)).congr_deriv (by simp [fieldMatrix])

/-- The cocycle of the real part of the primitive. -/
def eichlerCocycle (γ : Γ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (eichlerIntegral q (moebius (ι γ) I)).map re

/-- The matrices of the cocycle have trace zero. -/
theorem trace_eichlerCocycle (γ : Γ) : (eichlerCocycle q γ).trace = 0 := by
  have h := congrArg re (trace_eichlerIntegral q
    (moebius_mem (ι γ) (z := I) (by simp [upperHalfPlaneSet])))
  simpa [trace_fin_two, eichlerCocycle] using h

/-- The real part of the primitive under a transformation of the group. -/
theorem map_re_eichlerIntegral (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (eichlerIntegral q (moebius (ι γ) z)).map re =
      (ι γ).1 * (eichlerIntegral q z).map re * (ι γ)⁻¹.1 + eichlerCocycle q γ := by
  rw [eichlerIntegral_moebius q γ hz]
  ext i j
  simp [eichlerCocycle, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The cocycle equation.** -/
theorem eichlerCocycle_mul (γ δ : Γ) : eichlerCocycle q (γ * δ) =
    eichlerCocycle q γ + (ι γ).1 * eichlerCocycle q δ * (ι γ)⁻¹.1 := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  rw [eichlerCocycle, map_mul, moebius_mul _ _ hI, map_re_eichlerIntegral q γ (moebius_mem _ hI),
    add_comm]
  rfl

/-- The cocycle at the unit. -/
theorem eichlerCocycle_one : eichlerCocycle q 1 = 0 := by
  rw [eichlerCocycle, map_one, moebius_one (by simp [upperHalfPlaneSet]), eichlerIntegral_I]
  ext i j
  simp

/-- The vector field of the real part of the primitive. -/
def eichlerField (z : ℂ) : ℂ :=
  (complexify ((eichlerIntegral q z).map re) * fieldMatrix z).trace

/-- The trace of a product is invariant under conjugation. -/
theorem trace_conj_mul_conj {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : B * A = 1)
    (X M : Matrix (Fin 2) (Fin 2) ℂ) : (A * X * B * (A * M * B)).trace = (X * M).trace := by
  rw [mul_assoc (A * X), ← mul_assoc B, ← mul_assoc B, h, one_mul, mul_assoc A, trace_mul_comm A,
    mul_assoc, mul_assoc, h, mul_one]

/-- The vector field of a matrix under a transformation. -/
theorem trace_mul_fieldMatrix_moebius (a : SL(2, ℝ)) (X : Matrix (Fin 2) (Fin 2) ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    (complexify (a.1 * X * a⁻¹.1) * fieldMatrix (moebius a z)).trace =
      deriv (moebius a) z * (complexify X * fieldMatrix z).trace := by
  have h0 := pow_ne_zero 2 (automorphyFactor_ne_zero a hz)
  have h1 : fieldMatrix (moebius a z) = (automorphyFactor a z ^ 2)⁻¹ •
      (complexify a.1 * fieldMatrix z * complexify a⁻¹.1) := by
    rw [← fieldMatrix_moebius a hz, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 : ∀ A B, complexify (A * X * B) = complexify A * complexify X * complexify B :=
    fun A B => by rw [map_mul, map_mul]
  rw [h1, deriv_moebius_eq a hz, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h2]
  exact congrArg _ (trace_conj_mul_conj (complexify_inv_mul a) _ _)

/-- **The vector field under a transformation of the group.** -/
theorem eichlerField_moebius (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    eichlerField q (moebius (ι γ) z) = deriv (moebius (ι γ)) z * eichlerField q z +
      (complexify (eichlerCocycle q γ) * fieldMatrix (moebius (ι γ) z)).trace := by
  have h : ∀ A B M, (complexify (A + B) * M).trace =
      (complexify A * M).trace + (complexify B * M).trace := fun A B M => by
    rw [map_add, add_mul, Matrix.trace_add]
  rw [eichlerField, map_re_eichlerIntegral q γ hz, h, trace_mul_fieldMatrix_moebius _ _ hz,
    eichlerField]

/-- The vector field in coordinates. -/
theorem eichlerField_eq (z : ℂ) : eichlerField q z = (eichlerIntegral q z 0 0).re * z +
    (eichlerIntegral q z 0 1).re - (eichlerIntegral q z 1 0).re * z ^ 2 -
      (eichlerIntegral q z 1 1).re * z := by
  simp [eichlerField, fieldMatrix, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The vector field is smooth. -/
theorem contDiffOn_eichlerField : ContDiffOn ℝ ∞ (eichlerField q) upperHalfPlaneSet := by
  have h1 : ∀ i j, ContDiffOn ℝ ∞ (fun z => ((eichlerIntegral q z i j).re : ℂ))
      upperHalfPlaneSet := fun i j =>
    (ofRealCLM.comp reCLM).contDiff.comp_contDiffOn (DifferentiableOn.contDiffOn (fun z hz =>
      (hasDerivAt_eichlerIntegral q i j hz).differentiableAt.differentiableWithinAt)
        isOpen_upperHalfPlaneSet |>.restrict_scalars ℝ)
  rw [funext (eichlerField_eq q)]
  exact ((((h1 0 0).mul contDiffOn_id).add (h1 0 1)).sub
    ((h1 1 0).mul (contDiffOn_id.pow 2))).sub ((h1 1 1).mul contDiffOn_id)

/-- **The derivative `∂̄` of the vector field** is the conjugate of the quadratic differential,
divided by the hyperbolic density. -/
theorem dzbar_eichlerField {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    dzbar (eichlerField q) z = 2 * (z.im : ℂ) ^ 2 * conj (q.1 z) := by
  have h1 : ∀ i j, HasFDerivAt (fun w => ((eichlerIntegral q w i j).re : ℂ))
      ((ofRealCLM.comp reCLM).comp ((ContinuousLinearMap.toSpanSingleton ℂ
        (q.1 z * fieldMatrix z i j)).restrictScalars ℝ)) z := fun i j =>
    (ofRealCLM.comp reCLM).hasFDerivAt.comp z
      ((hasDerivAt_eichlerIntegral q i j hz).hasFDerivAt.restrictScalars ℝ)
  have h2 : HasFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have h3 := ((((h1 0 0).mul h2).add (h1 0 1)).sub ((h1 1 0).mul (h2.pow 2))).sub ((h1 1 1).mul h2)
  have h4 : (2 : ℂ) * (z.im : ℂ) ^ 2 = -(z - conj z) ^ 2 / 2 := by
    rw [im_eq_sub_conj, div_pow, mul_pow, I_sq]
    ring
  have h5 := dz_eq_of_hasFDerivAt h3 (a := (eichlerIntegral q z 0 0).re -
    2 * z * (eichlerIntegral q z 1 0).re - (eichlerIntegral q z 1 1).re)
    (b := 2 * (z.im : ℂ) ^ 2 * conj (q.1 z)) fun v => ?_
  · rw [funext (eichlerField_eq q)]
    exact h5.2
  rw [h4]
  simp [fieldMatrix, re_eq_add_conj, -mul_re]
  ring

/-- The primitive of a sum. -/
theorem eichlerIntegral_add (p q : quadraticDifferentials ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    eichlerIntegral (p + q) z = eichlerIntegral p z + eichlerIntegral q z := by
  have h := eichlerIntegral_eq (q := p + q)
    (P := fun z => eichlerIntegral p z + eichlerIntegral q z) (fun i j w hw =>
      ((hasDerivAt_eichlerIntegral p i j hw).add (hasDerivAt_eichlerIntegral q i j hw)).congr_deriv
        (add_mul _ _ _).symm) hz
  simpa [eichlerIntegral_I] using h.symm

/-- The primitive of a multiple. -/
theorem eichlerIntegral_smul (a : ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    eichlerIntegral (a • q) z = a • eichlerIntegral q z := by
  have h := eichlerIntegral_eq (q := a • q) (P := fun z => a • eichlerIntegral q z) (fun i j w hw =>
    ((hasDerivAt_eichlerIntegral q i j hw).const_mul a).congr_deriv (mul_assoc _ _ _).symm) hz
  simpa [eichlerIntegral_I] using h.symm

end FurtherNotions.HitchinFormula
