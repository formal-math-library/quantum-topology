import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.Matrix

/-!
# Two rotations generate a dense subgroup of `SU(2)`

The one-parameter groups `rotZ t` and `rotX s` of `SU(2)`, the decomposition of every element
of `SU(2)` as `rotZ t₁ * rotX s * rotZ t₂` (Euler angles), and the consequence used for the
tests of the density notions: a submonoid of matrices that contains the rotations by one
radian about the two axes, and their inverses, is dense in `SU(2)`, because `1` and `2π`
generate a dense subgroup of the real line.
-/

open Matrix Complex

namespace JonesRep

noncomputable section

/-- The diagonal matrix with the entries `e^{it}` and `e^{-it}`: a rotation about the third
axis, as an element of `SU(2)`. -/
def rotZ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (t * I), 0; 0, exp (-(t * I))]

/-- The matrix with the entries `cos s` on the diagonal and `i sin s` off it: a rotation
about the first axis, as an element of `SU(2)`. -/
def rotX (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos s : ℂ), I * Real.sin s; I * Real.sin s, (Real.cos s : ℂ)]

/-- The rotations about the third axis form a one-parameter group. -/
theorem rotZ_add (s t : ℝ) : rotZ (s + t) = rotZ s * rotZ t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

/-- The rotations about the first axis form a one-parameter group. -/
theorem rotX_add (s t : ℝ) : rotX (s + t) = rotX s * rotX t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- The rotation by the angle zero about the third axis is the identity. -/
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

/-- The rotation by the angle zero about the first axis is the identity. -/
theorem rotX_zero : rotX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX]

/-- The rotation about the third axis depends continuously on the angle. -/
theorem continuous_rotZ : Continuous rotZ := by
  unfold rotZ
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The rotation about the first axis depends continuously on the angle. -/
theorem continuous_rotX : Continuous rotX := by
  unfold rotX
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The rotation about the third axis has the period `2π` in the angle. -/
theorem rotZ_add_int_mul_two_pi (t : ℝ) (k : ℤ) : rotZ (t + k * (2 * Real.pi)) = rotZ t := by
  have h1 : exp (((t + k * (2 * Real.pi) : ℝ) : ℂ) * I) = exp (t * I) := by
    have : ((t + k * (2 * Real.pi) : ℝ) : ℂ) * I = t * I + k * (2 * Real.pi * I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : exp (-(((t + k * (2 * Real.pi) : ℝ) : ℂ) * I)) = exp (-(t * I)) := by
    rw [Complex.exp_neg, h1, Complex.exp_neg]
  unfold rotZ
  rw [h1, h2]

/-- The rotation about the first axis has the period `2π` in the angle. -/
theorem rotX_add_int_mul_two_pi (s : ℝ) (k : ℤ) : rotX (s + k * (2 * Real.pi)) = rotX s := by
  unfold rotX
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The integers and the multiples of `2π` together generate a dense subgroup of the reals. -/
theorem dense_closure_one_two_pi :
    Dense (AddSubgroup.closure ({1, 2 * Real.pi} : Set ℝ) : Set ℝ) := by
  rw [dense_addSubgroupClosure_pair_iff]
  have h : Irrational (2 * Real.pi) := by
    have := irrational_pi.ratCast_mul (q := 2) (by norm_num)
    simpa using this
  have h' := h.inv
  rwa [one_div]

/-- A family of matrices that is additive and `2π`-periodic in a real parameter, and whose
value at `1` and at `-1` lies in a submonoid, takes all its values in the closure. -/
theorem mem_closure_of_additive_periodic (M : Submonoid (Matrix (Fin 2) (Fin 2) ℂ))
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hf : Continuous f) (h0 : f 0 = 1)
    (hadd : ∀ s t, f (s + t) = f s * f t) (hper : ∀ t (k : ℤ), f (t + k * (2 * Real.pi)) = f t)
    (h1 : f 1 ∈ M) (h1' : f (-1) ∈ M) (t : ℝ) : f t ∈ closure (M : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hint : ∀ k : ℤ, f k ∈ M := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [h0]
    | succ n ih =>
      have : f ((n + 1 : ℤ) : ℝ) = f (n : ℤ) * f 1 := by rw [← hadd]; push_cast; rfl
      rw [this]; exact M.mul_mem ih h1
    | pred n ih =>
      have : f ((-(n : ℤ) - 1 : ℤ) : ℝ) = f ((-(n : ℤ) : ℤ) : ℝ) * f (-1) := by
        rw [← hadd]; push_cast; ring_nf
      rw [this]; exact M.mul_mem ih h1'
  have hD : ∀ x ∈ (AddSubgroup.closure ({1, 2 * Real.pi} : Set ℝ) : Set ℝ), f x ∈ M := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
    have : a • (1 : ℝ) + b • (2 * Real.pi) = (a : ℝ) + b * (2 * Real.pi) := by simp
    rw [this, hper]
    exact hint a
  have := hf.range_subset_closure_image_dense dense_closure_one_two_pi ⟨t, rfl⟩
  refine closure_mono ?_ this
  rintro _ ⟨x, hx, rfl⟩
  exact hD x hx


open scoped ComplexConjugate

/-- The rotations about the third axis lie in `SU(2)`. -/
theorem rotZ_mem_specialUnitaryGroup (t : ℝ) : rotZ t ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]
  · simp [rotZ, Matrix.det_fin_two, ← Complex.exp_add]

/-- The rotations about the first axis lie in `SU(2)`. -/
theorem rotX_mem_specialUnitaryGroup (s : ℝ) : rotX s ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h : Complex.cos (s : ℂ) ^ 2 + Complex.sin (s : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  have hc : (starRingEnd ℂ) (Complex.cos (s : ℂ)) = Complex.cos (s : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hs : (starRingEnd ℂ) (Complex.sin (s : ℂ)) = Complex.sin (s : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, Matrix.mul_apply, Fin.sum_univ_two, hc, hs] <;>
      first
        | ring1
        | linear_combination h - (Complex.sin (s : ℂ)) ^ 2 * Complex.I_sq
  · simp [rotX, Matrix.det_fin_two]
    linear_combination h - (Complex.sin (s : ℂ)) ^ 2 * Complex.I_sq

/-- The four entries of a product of a rotation about the third axis, one about the first and
one about the third. -/
theorem rotZ_mul_rotX_mul_rotZ (t₁ s t₂ : ℝ) :
    rotZ t₁ * rotX s * rotZ t₂ =
      !![Real.cos s * (exp (t₁ * I) * exp (t₂ * I)), I * Real.sin s * (exp (t₁ * I) * exp (-(t₂ * I)));
         I * Real.sin s * (exp (-(t₁ * I)) * exp (t₂ * I)),
           Real.cos s * (exp (-(t₁ * I)) * exp (-(t₂ * I)))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, rotX, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Euler angles.** Each element of `SU(2)` is a product of a rotation about the third axis,
one about the first and one about the third. -/
theorem exists_euler {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ t₁ s t₂ : ℝ, u = rotZ t₁ * rotX s * rotZ t₂ := by
  obtain ⟨hU, hdet⟩ := mem_specialUnitaryGroup_iff.1 hu
  have hmul : u * star u = 1 := mem_unitaryGroup_iff.1 hU
  obtain ⟨a, ha⟩ : ∃ a, a = u 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = u 0 1 := ⟨_, rfl⟩
  have h00 : a * conj a + b * conj b = 1 := by
    have := congrFun (congrFun hmul 0) 0
    rw [ha, hb]
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : u 1 0 * conj a + u 1 1 * conj b = 0 := by
    have := congrFun (congrFun hmul 1) 0
    rw [ha, hb]
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet' : a * u 1 1 - b * u 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hdet; rw [ha, hb]; exact hdet
  have h11 : u 1 1 = conj a := by
    linear_combination (-(u 1 1)) * h00 + (conj a) * hdet' + b * h10
  have h10' : u 1 0 = - conj b := by
    linear_combination (-(u 1 0)) * h00 + a * h10 - (conj b) * hdet'
  have hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h := h00
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  have ha1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hcos : Real.cos (Real.arccos ‖a‖) = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) ha1
  have hsin : Real.sin (Real.arccos ‖a‖) = ‖b‖ := by
    rw [Real.sin_arccos]
    have : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [this, Real.sqrt_sq (norm_nonneg b)]
  have hA : (‖a‖ : ℂ) * exp (arg a * I) = a := Complex.norm_mul_exp_arg_mul_I a
  have hB : (‖b‖ : ℂ) * exp (arg b * I) = b := Complex.norm_mul_exp_arg_mul_I b
  have hA' : (‖a‖ : ℂ) * exp (-(arg a * I)) = conj a := by
    conv_rhs => rw [← hA]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hB' : (‖b‖ : ℂ) * exp (-(arg b * I)) = conj b := by
    conv_rhs => rw [← hB]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hpi : exp (-((Real.pi / 2 : ℝ) * I)) = -I := by
    have := Complex.exp_neg_pi_div_two_mul_I
    simpa [neg_div, neg_mul] using this
  have hpi' : exp ((Real.pi / 2 : ℝ) * I) = I := by
    simp
  refine ⟨(arg a + arg b - Real.pi / 2) / 2, Real.arccos ‖a‖,
    (arg a - arg b + Real.pi / 2) / 2, ?_⟩
  rw [rotZ_mul_rotX_mul_rotZ, hcos, hsin, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  have e1 : (((arg a + arg b - Real.pi / 2) / 2 : ℝ) : ℂ) * I +
      (((arg a - arg b + Real.pi / 2) / 2 : ℝ) : ℂ) * I = arg a * I := by
    push_cast; ring
  have e2 : (((arg a + arg b - Real.pi / 2) / 2 : ℝ) : ℂ) * I +
      -((((arg a - arg b + Real.pi / 2) / 2 : ℝ) : ℂ) * I) =
        arg b * I + -((Real.pi / 2 : ℝ) * I) := by
    push_cast; ring
  have e3 : -((((arg a + arg b - Real.pi / 2) / 2 : ℝ) : ℂ) * I) +
      (((arg a - arg b + Real.pi / 2) / 2 : ℝ) : ℂ) * I =
        -(arg b * I) + (Real.pi / 2 : ℝ) * I := by
    push_cast; ring
  have e4 : -((((arg a + arg b - Real.pi / 2) / 2 : ℝ) : ℂ) * I) +
      -((((arg a - arg b + Real.pi / 2) / 2 : ℝ) : ℂ) * I) = -(arg a * I) := by
    push_cast; ring
  rw [e1, e2, e3, e4, Complex.exp_add, Complex.exp_add, hpi, hpi']
  have x01 : I * (‖b‖ : ℂ) * (exp (arg b * I) * -I) = b := by
    linear_combination (-(I * I)) * hB - b * Complex.I_mul_I
  have x10 : I * (‖b‖ : ℂ) * (exp (-(arg b * I)) * I) = - conj b := by
    linear_combination (I * I) * hB' + (conj b) * Complex.I_mul_I
  rw [hA, hA', x01, x10, ← h11, ← h10', ha, hb]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl


/-- A submonoid of matrices that contains the rotations by one radian about the two axes and
their inverses has every element of `SU(2)` in its closure. -/
theorem mem_closure_of_rotations_mem (M : Submonoid (Matrix (Fin 2) (Fin 2) ℂ))
    (hZ : rotZ 1 ∈ M) (hZ' : rotZ (-1) ∈ M) (hX : rotX 1 ∈ M) (hX' : rotX (-1) ∈ M)
    {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) :
    u ∈ closure (M : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨t₁, s, t₂, rfl⟩ := exists_euler hu
  have hz := mem_closure_of_additive_periodic M rotZ continuous_rotZ rotZ_zero rotZ_add
    rotZ_add_int_mul_two_pi hZ hZ'
  have hx := mem_closure_of_additive_periodic M rotX continuous_rotX rotX_zero rotX_add
    rotX_add_int_mul_two_pi hX hX'
  exact M.topologicalClosure.mul_mem (M.topologicalClosure.mul_mem (hz t₁) (hx s)) (hz t₂)

end

end JonesRep
