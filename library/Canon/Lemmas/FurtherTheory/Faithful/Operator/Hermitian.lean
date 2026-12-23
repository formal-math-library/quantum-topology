import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Types of real linear forms on a complex space

A real linear form on a complex space is the sum of a complex linear and of a conjugate linear one.
A real bilinear form on the space of coordinates for which the multiplication with `√-1` is an
isometry has a matrix of complex numbers.

## Main definitions

* `FurtherTheory.Faithful.typePart`: the two parts of a form.
* `FurtherTheory.Faithful.hermitianMatrix`: the matrix of a bilinear form.

## Main results

* `FurtherTheory.Faithful.eq_sum_typePart`: a form in coordinates.
* `FurtherTheory.Faithful.det_hermitianMatrix_ne_zero`: the matrix of a nondegenerate form is
  invertible.
-/

open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

section TypePart

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The part of type `(1, 0)` of a real linear form `L`, for `c = -√-1`, or of type `(0, 1)`, for
`c = √-1`. -/
def typePart (c : ℂ) (L : V → ℂ) (v : V) : ℂ :=
  2⁻¹ * (L v + c * L (Complex.I • v))

/-- A form is the sum of its parts. -/
theorem typePart_add_typePart (L : V → ℂ) (v : V) :
    typePart (-Complex.I) L v + typePart Complex.I L v = L v := by
  simp only [typePart]
  ring

/-- A real linear form on the space of coordinates, through its parts on the frame. -/
theorem eq_sum_typePart {κ : Type*} [Fintype κ] [DecidableEq κ] (L : (κ → ℂ) →ₗ[ℝ] ℂ) (v : κ → ℂ) :
    L v = ∑ a, (v a * typePart (-Complex.I) L (Pi.single a 1) +
      conj (v a) * typePart Complex.I L (Pi.single a 1)) := by
  have h : v = ∑ a, ((v a).re • (Pi.single a 1 : κ → ℂ) +
      (v a).im • (Complex.I • (Pi.single a 1 : κ → ℂ))) := by
    funext b
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Complex.real_smul, smul_eq_mul, mul_one, Complex.re_add_im]
  conv_lhs => rw [h, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, typePart, typePart]
  conv_rhs => rw [← Complex.re_add_im (v a)]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((v a).im * L (Complex.I • Pi.single a 1) : ℂ) * Complex.I_mul_I

section Coordinates

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (L : (κ → ℂ) →ₗ[ℝ] ℂ)

/-- The parts of a form in coordinates. -/
theorem typePart_eq_sum (v : κ → ℂ) :
    typePart (-Complex.I) L v = ∑ a, v a * typePart (-Complex.I) L (Pi.single a 1) ∧
      typePart Complex.I L v = ∑ a, conj (v a) * typePart Complex.I L (Pi.single a 1) := by
  have h : ∀ c, typePart c L v = 2⁻¹ * (1 + c * Complex.I) *
      ∑ a, v a * typePart (-Complex.I) L (Pi.single a 1) + 2⁻¹ * (1 - c * Complex.I) *
        ∑ a, conj (v a) * typePart Complex.I L (Pi.single a 1) := fun c => by
    rw [typePart, eq_sum_typePart L v, eq_sum_typePart L (Complex.I • v)]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul, map_mul,
      Complex.conj_I, mul_add]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h, h, Complex.I_mul_I, neg_mul, Complex.I_mul_I]
  constructor <;> ring

variable {L}

/-- A complex linear form in coordinates. -/
theorem eq_sum_of_I_smul (h : ∀ v, L (Complex.I • v) = Complex.I * L v) (v : κ → ℂ) :
    L v = ∑ a, v a * L (Pi.single a 1) := by
  have h1 : ∀ v, typePart (-Complex.I) L v = L v := fun v => by
    rw [typePart, h]
    linear_combination (-2⁻¹ * L v) * Complex.I_mul_I
  simpa only [h1] using (typePart_eq_sum L v).1

/-- A conjugate linear form in coordinates. -/
theorem eq_sum_conj_of_I_smul (h : ∀ v, L (Complex.I • v) = -(Complex.I * L v)) (v : κ → ℂ) :
    L v = ∑ a, conj (v a) * L (Pi.single a 1) := by
  have h1 : ∀ v, typePart Complex.I L v = L v := fun v => by
    rw [typePart, h]
    linear_combination (-2⁻¹ * L v) * Complex.I_mul_I
  simpa only [h1] using (typePart_eq_sum L v).2

end Coordinates

/-- The parts of real forms `L i` that are the coordinates for the vectors `Y i`. -/
theorem sum_typePart_mul_conj {ι κ : Type*} [Fintype ι] [DecidableEq κ] {L : ι → (κ → ℂ) → ℝ}
    {Y : ι → κ → ℂ} (h : ∀ v, ∑ i, L i v • Y i = v) (a b : κ) :
    ∑ i, typePart Complex.I (fun v => (L i v : ℂ)) (Pi.single b 1) * conj (Y i a) =
        (if a = b then 1 else 0) ∧
      ∑ i, typePart (-Complex.I) (fun v => (L i v : ℂ)) (Pi.single b 1) * conj (Y i a) = 0 := by
  have h1 : ∀ v : κ → ℂ, ∑ i, (L i v : ℂ) * conj (Y i a) = conj (v a) := fun v => by
    conv_rhs => rw [← h v]
    simp [Finset.sum_apply]
  have h2 : ∀ c : ℂ, ∑ i, typePart c (fun v => (L i v : ℂ)) (Pi.single b 1) * conj (Y i a) =
      2⁻¹ * (1 - c * Complex.I) * if a = b then 1 else 0 := fun c => by
    have h3 : ∀ i, typePart c (fun v => (L i v : ℂ)) (Pi.single b 1) * conj (Y i a) =
        2⁻¹ * ((L i (Pi.single b 1) : ℂ) * conj (Y i a)) +
          2⁻¹ * c * ((L i (Complex.I • Pi.single b 1) : ℂ) * conj (Y i a)) := fun i => by
      rw [typePart]
      ring
    simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, map_mul, Complex.conj_I]
    split_ifs <;> simp only [map_one, map_zero] <;> ring
  rw [h2, h2, Complex.I_mul_I, neg_mul, Complex.I_mul_I]
  constructor <;> ring

end TypePart

section Hermitian

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The matrix of the part of type `(1, 1)` of a real bilinear form on the space of coordinates. -/
def hermitianMatrix (b : (κ → ℂ) → (κ → ℂ) → ℝ) : Matrix κ κ ℂ := fun a c =>
  typePart Complex.I (fun v => (b (Pi.single a 1) v : ℂ)) (Pi.single c 1)

variable {b : (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ}
  (hJ : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w)

omit [Fintype κ] [DecidableEq κ] in
include hJ in
/-- The multiplication with `√-1` is skew. -/
theorem apply_I_smul (v w : κ → ℂ) : b (Complex.I • v) w = -b v (Complex.I • w) := by
  rw [← hJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_apply]

include hJ in
/-- The part of type `(0, 1)` of the contraction of the form with a vector. -/
theorem sum_mul_hermitianMatrix (u : κ → ℂ) (c : κ) :
    ∑ a, u a * hermitianMatrix (fun v w => b v w) a c =
      typePart Complex.I (fun v => (b u v : ℂ)) (Pi.single c 1) := by
  let L : (κ → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun u => typePart Complex.I (fun v => (b u v : ℂ)) (Pi.single c 1)
      map_add' := fun u u' => by simp only [typePart, map_add, add_apply, Complex.ofReal_add]; ring
      map_smul' := fun r u => by
        simp only [typePart, map_smul, smul_apply, smul_eq_mul, Complex.ofReal_mul,
          RingHom.id_apply, Complex.real_smul]
        ring }
  have hL : ∀ u, L (Complex.I • u) = Complex.I * L u := fun u => by
    change typePart Complex.I (fun v => (b (Complex.I • u) v : ℂ)) (Pi.single c 1) =
      Complex.I * typePart Complex.I (fun v => (b u v : ℂ)) (Pi.single c 1)
    simp only [typePart, hJ, apply_I_smul hJ u, Complex.ofReal_neg]
    linear_combination (-2⁻¹ * (b u (Complex.I • Pi.single c 1) : ℂ)) * Complex.I_mul_I
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (eq_sum_typePart L u).symm
  have h1 : ∀ c', typePart c' L (Pi.single a 1) = 2⁻¹ * (1 + c' * Complex.I) *
      L (Pi.single a 1) := fun c' => by rw [typePart, hL]; ring
  rw [h1, h1, Complex.I_mul_I, neg_mul, Complex.I_mul_I]
  change _ = u a * (2⁻¹ * (1 + - -1) * hermitianMatrix (fun v w => b v w) a c) + _
  ring

variable (ha : ∀ v w, b v w = -b w v)

omit [Fintype κ] in
include hJ ha in
/-- The matrix of a skew form is skew Hermitian. -/
theorem conj_hermitianMatrix (a c : κ) :
    conj (hermitianMatrix (fun v w => b v w) a c) = -hermitianMatrix (fun v w => b v w) c a := by
  have h1 : b (Pi.single c 1) (Complex.I • Pi.single a 1) =
      b (Pi.single a 1) (Complex.I • Pi.single c 1) := by
    rw [ha, apply_I_smul hJ, neg_neg]
  simp only [hermitianMatrix, typePart, map_mul, map_add, map_inv₀, Complex.conj_ofReal,
    Complex.conj_I, h1, ha (Pi.single c 1) (Pi.single a 1), Complex.ofReal_neg, map_ofNat]
  ring

include hJ ha in
/-- The part of type `(1, 0)` of the contraction of the form with a vector. -/
theorem sum_conj_mul_hermitianMatrix (u : κ → ℂ) (c : κ) :
    ∑ a, conj (u a) * hermitianMatrix (fun v w => b v w) c a =
      -typePart (-Complex.I) (fun v => (b u v : ℂ)) (Pi.single c 1) := by
  have h1 : typePart (-Complex.I) (fun v => (b u v : ℂ)) (Pi.single c 1) =
      conj (typePart Complex.I (fun v => (b u v : ℂ)) (Pi.single c 1)) := by
    simp [typePart, Complex.conj_ofNat]
  rw [h1, ← sum_mul_hermitianMatrix hJ, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, conj_hermitianMatrix hJ ha]
  ring

include hJ in
/-- The matrix of a nondegenerate form is invertible. -/
theorem det_hermitianMatrix_ne_zero (hn : ∀ v, (∀ w, b v w = 0) → v = 0) :
    (hermitianMatrix fun v w => b v w).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hu (hn u fun w => ?_)
  have h1 : ∀ c, typePart Complex.I (fun v => (b u v : ℂ)) (Pi.single c 1) = 0 := fun c => by
    rw [← sum_mul_hermitianMatrix hJ]
    exact congrFun hu0 c
  have h2 : ∀ c, typePart (-Complex.I) (fun v => (b u v : ℂ)) (Pi.single c 1) = 0 := fun c => by
    have h3 : typePart (-Complex.I) (fun v => (b u v : ℂ)) (Pi.single c 1) =
        conj (typePart Complex.I (fun v => (b u v : ℂ)) (Pi.single c 1)) := by
      simp [typePart, Complex.conj_ofNat]
    rw [h3, h1, map_zero]
  have h4 := eq_sum_typePart (Complex.ofRealCLM.comp (b u)).toLinearMap w
  refine Complex.ofReal_injective (h4.trans ?_)
  refine Finset.sum_eq_zero fun a _ => ?_
  change w a * typePart (-Complex.I) (fun v => (b u v : ℂ)) (Pi.single a 1) +
    conj (w a) * typePart Complex.I (fun v => (b u v : ℂ)) (Pi.single a 1) = 0
  rw [h1, h2, mul_zero, mul_zero, add_zero]

end Hermitian

end FurtherTheory.Faithful
