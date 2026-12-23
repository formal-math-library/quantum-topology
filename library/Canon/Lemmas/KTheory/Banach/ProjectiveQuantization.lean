/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BergmanKernel
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Quantisation of the projective line with values in a Banach algebra

Let `R` be a complex Banach algebra.  A continuous function `f` on the unit sphere of `ℂ²` with
values in `R` gives the matrix over `R` of the Toeplitz operator `s ↦ P (f s)` on the homogeneous
polynomials of degree `N` with coefficients in `R`, where `P` is the Gaussian projection.  The
assignment is linear, takes constants to constants, commutes with continuous algebra maps and
with the rotations, and for functions that are invariant under the phases it is asymptotically
multiplicative in the norm of operators on the functions on the sphere, along the even degrees.

## Main results

* `KTheory.Bergman.quantize`: the matrix of a function in degree `N`.
* `KTheory.Bergman.toOperator`: the representation of matrices as operators on functions.
* `KTheory.Bergman.norm_toOperator_quantize_le`: the quantisation is bounded.
* `KTheory.Bergman.eventually_norm_toOperator_quantize_mul_sub_le`: it is asymptotically
  multiplicative.
-/

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

namespace KTheory.Bergman

/-- The unit sphere of `ℂ²`. -/
abbrev Sphere : Type := {η : Fin 2 → ℂ // sq η = 1}

/-- The norm of each coordinate is at most the norm of the vector. -/
theorem norm_apply_sq_le (η : Fin 2 → ℂ) (i : Fin 2) : ‖η i‖ ^ 2 ≤ sq η := by
  fin_cases i
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

/-- The unit sphere of `ℂ²` is compact. -/
instance : CompactSpace Sphere := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq continuous_sq continuous_const) ?_)
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℂ)) (r := 1)).subset fun η hη => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have := norm_apply_sq_le η i
  rw [hη] at this
  nlinarith [norm_nonneg (η i)]

/-- A base point of the sphere. -/
def basePoint : Sphere := ⟨![1, 0], by simp [sq]⟩

instance : Nonempty Sphere := ⟨basePoint⟩

/-- The projection to the sphere along the positive rays; the origin goes to a base point. -/
noncomputable def proj (η : Fin 2 → ℂ) : Sphere :=
  if h : η = 0 then basePoint
  else ⟨(Real.sqrt (sq η))⁻¹ • η, by
    have hs : sq η ≠ 0 := (sq_pos h).ne'
    simp only [sq, Pi.smul_apply, norm_smul, mul_pow, ← mul_add]
    change ‖(Real.sqrt (sq η))⁻¹‖ ^ 2 * sq η = 1
    rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (sq_nonneg η), inv_mul_cancel₀ hs]⟩

/-- The value of the projection off the origin. -/
theorem coe_proj {η : Fin 2 → ℂ} (h : η ≠ 0) :
    (proj η : Fin 2 → ℂ) = (Real.sqrt (sq η))⁻¹ • η := by
  simp [proj, h]

/-- The projection is continuous off the origin. -/
theorem continuousOn_proj : ContinuousOn proj {0}ᶜ := by
  have h : ContinuousOn (fun η => (Real.sqrt (sq η))⁻¹ • η) ({0}ᶜ : Set (Fin 2 → ℂ)) :=
    ((continuous_sq.sqrt.continuousOn).inv₀ fun η hη =>
      (Real.sqrt_pos.2 (sq_pos hη)).ne').smul continuousOn_id
  exact (Topology.IsInducing.subtypeVal.continuousOn_iff).2
    (h.congr fun η hη => coe_proj hη)

/-- The size of a monomial. -/
theorem norm_monomial_le (N : ℕ) (k : Fin (N + 1)) (η : Fin 2 → ℂ) :
    ‖monomial N k η‖ ≤ Real.sqrt (sq η) ^ N := by
  have h : ∀ i, ‖η i‖ ≤ Real.sqrt (sq η) := fun i =>
    (Real.le_sqrt (norm_nonneg _) (sq_nonneg η)).2 (norm_apply_sq_le η i)
  calc ‖monomial N k η‖ = ‖η 0‖ ^ (k : ℕ) * ‖η 1‖ ^ (N - k) := by simp [monomial]
    _ ≤ Real.sqrt (sq η) ^ (k : ℕ) * Real.sqrt (sq η) ^ (N - k) := by
        gcongr <;> exact h _
    _ = Real.sqrt (sq η) ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 k.2)]

/-- The values of a monomial on a scaled vector. -/
theorem monomial_smul (N : ℕ) (k : Fin (N + 1)) (c : ℝ) (η : Fin 2 → ℂ) :
    monomial N k (c • η) = (c : ℂ) ^ N * monomial N k η := by
  simp only [monomial, Pi.smul_apply, Complex.real_smul, mul_pow]
  rw [show (c : ℂ) ^ N = (c : ℂ) ^ (k : ℕ) * (c : ℂ) ^ (N - k) by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 k.2)]]
  ring

/-- The kernel sum is the power of the pairing. -/
theorem sum_kernel (N : ℕ) (ξ η : Fin 2 → ℂ) :
    ∑ k, monomialCoeff N k * monomial N k ξ * conj (monomial N k η) =
      pairing η ξ ^ N * ((π ^ 2 * N.factorial : ℝ) : ℂ)⁻¹ := by
  rw [pairing, add_pow, Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun k => _) (N + 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrArg (fun n : ℕ => (n : ℂ))
    (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 k.2))
  push_cast at h
  have h₁ : ((k : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₂ : ((N - (k : ℕ)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₃ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h₄ : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  simp only [monomial, monomialCoeff, map_mul, map_pow, mul_pow]
  push_cast
  field_simp
  linear_combination -(ξ 0 ^ (k : ℕ) * ξ 1 ^ (N - k) * conj (η 0) ^ (k : ℕ) *
    conj (η 1) ^ (N - k)) * h

/-- The monomials are orthogonal, with the given square norms. -/
theorem monomialCoeff_mul_integral (N : ℕ) (k l : Fin (N + 1)) :
    monomialCoeff N k * ∫ η, (gauss η : ℂ) * (monomial N l η * conj (monomial N k η)) =
      if k = l then 1 else 0 := by
  split_ifs with h
  · subst h
    have : ∀ η, (gauss η : ℂ) * (monomial N k η * conj (monomial N k η)) =
        ((gauss η * ((‖η 0‖ ^ 2) ^ (k : ℕ) * (‖η 1‖ ^ 2) ^ (N - k)) : ℝ) : ℂ) := fun η => by
      rw [Complex.mul_conj']
      simp only [monomial, norm_mul, norm_pow]
      push_cast
      ring
    simp only [this]
    rw [integral_complex_ofReal, integral_monomial, monomialCoeff, inv_mul_cancel₀]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  · have h' : (l : ℕ) ≠ (k : ℕ) := fun e => h (Fin.ext e.symm)
    rw [show (fun η => (gauss η : ℂ) * (monomial N l η * conj (monomial N k η))) =
      fun η => (gauss η : ℂ) * (η 0 ^ (l : ℕ) * η 1 ^ (N - l) *
        conj (η 0 ^ (k : ℕ) * η 1 ^ (N - k))) from rfl,
      integral_monomial_eq_zero gauss ?_ _ _ _ _ (Or.inl h'), mul_zero]
    intro z η hz
    simp [gauss, sq, hz]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The integrand of a coefficient. -/
noncomputable def integrand (N : ℕ) (k : Fin (N + 1)) (u : C(Sphere, R)) (η : Fin 2 → ℂ) : R :=
  gauss η • ((conj (monomial N k η) * (Real.sqrt (sq η) ^ N : ℝ)) • u (proj η))

/-- The integrand of a coefficient is integrable. -/
theorem integrable_integrand (N : ℕ) (k : Fin (N + 1)) (u : C(Sphere, R)) :
    Integrable (integrand N k u) := by
  refine integrable_gauss_smul ?_ ‖u‖ N fun η _ => ?_
  · refine ContinuousOn.smul ?_ (u.continuous.comp_continuousOn continuousOn_proj)
    exact ((Complex.continuous_conj.comp (continuous_monomial N k)).mul
      (Complex.continuous_ofReal.comp (continuous_sq.sqrt.pow N))).continuousOn
  · rw [norm_smul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul (u.norm_coe_le_norm _) ?_ (by positivity) (norm_nonneg _)
    calc ‖monomial N k η‖ * Real.sqrt (sq η) ^ N
        ≤ Real.sqrt (sq η) ^ N * Real.sqrt (sq η) ^ N := by
          gcongr; exact norm_monomial_le N k η
      _ = sq η ^ N := by rw [← mul_pow, Real.mul_self_sqrt (sq_nonneg η)]

variable [CompleteSpace R]

/-- The coefficients of the projection of a function on the sphere to the homogeneous
polynomials of degree `N`, the function being extended homogeneously of degree `N` in the norm. -/
noncomputable def coeff (N : ℕ) : C(Sphere, R) →L[ℂ] Fin (N + 1) → R :=
  LinearMap.mkContinuous
    { toFun := fun u k => monomialCoeff N k • ∫ η, integrand N k u η
      map_add' := fun u v => by
        funext k
        have : ∀ η, integrand N k (u + v) η = integrand N k u η + integrand N k v η :=
          fun η => by simp [integrand, smul_add]
        simp only [this, Pi.add_apply,
          integral_add (integrable_integrand N k u) (integrable_integrand N k v), smul_add]
      map_smul' := fun c u => by
        funext k
        have : ∀ η, integrand N k (c • u) η = c • integrand N k u η := fun η => by
          simp [integrand, smul_comm c]
        simp only [this, Pi.smul_apply, RingHom.id_apply, integral_smul, smul_comm c] }
    (∑ k, ‖monomialCoeff N k‖ * (π ^ 2 * (N + 1).factorial)) fun u => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      rw [Finset.sum_mul]
      refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
        ‖monomialCoeff N k‖ * (π ^ 2 * (N + 1).factorial) * ‖u‖)
        (fun j _ => by positivity) (Finset.mem_univ k))
      rw [norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← integral_gauss_sq_pow, ← integral_mul_const]
      refine norm_integral_le_of_norm_le ((integrable_sq_pow_exp one_pos N).congr
        (Filter.Eventually.of_forall fun η => by simp [gauss, mul_comm]) |>.mul_const _) ?_
      refine Filter.Eventually.of_forall fun η => ?_
      rw [integrand, norm_smul, norm_smul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (gauss_pos η).le, Real.norm_of_nonneg (by positivity),
        mul_assoc (gauss η) (sq η ^ N)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (u.norm_coe_le_norm _) (norm_nonneg _)
        (pow_nonneg (sq_nonneg η) N)) (gauss_pos η).le
      calc ‖monomial N k η‖ * Real.sqrt (sq η) ^ N
          ≤ Real.sqrt (sq η) ^ N * Real.sqrt (sq η) ^ N := by
            gcongr; exact norm_monomial_le N k η
        _ = sq η ^ N := by rw [← mul_pow, Real.mul_self_sqrt (sq_nonneg η)]

omit [CompleteSpace R] in
/-- The value of a coefficient. -/
theorem coeff_apply (N : ℕ) (u : C(Sphere, R)) (k : Fin (N + 1)) :
    coeff N u k = monomialCoeff N k • ∫ η, integrand N k u η := rfl

/-- The coefficients commute with continuous linear maps. -/
theorem map_coeff {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (τ : R →L[ℂ] S) (N : ℕ) (u : C(Sphere, R)) (k : Fin (N + 1)) :
    τ (coeff N u k) = coeff N ⟨fun ξ => τ (u ξ), τ.continuous.comp u.continuous⟩ k := by
  rw [coeff_apply, coeff_apply, map_smul, ← τ.integral_comp_comm (integrable_integrand N k u)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp [integrand, map_smul]

/-- The coefficients are linear for the multiplication by constants from the left. -/
theorem coeff_const_mul (N : ℕ) (r : R) (u : C(Sphere, R)) (k : Fin (N + 1)) :
    coeff N (ContinuousMap.const _ r * u) k = r * coeff N u k := by
  exact (map_coeff (ContinuousLinearMap.mul ℂ R r) N u k).symm

/-- The coefficients are linear for the multiplication by constants from the right. -/
theorem coeff_mul_const (N : ℕ) (r : R) (u : C(Sphere, R)) (k : Fin (N + 1)) :
    coeff N (u * ContinuousMap.const _ r) k = coeff N u k * r := by
  exact (map_coeff ((ContinuousLinearMap.mul ℂ R).flip r) N u k).symm

/-- The function on the sphere of a vector of coefficients. -/
noncomputable def eval (N : ℕ) : (Fin (N + 1) → R) →L[ℂ] C(Sphere, R) :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun ξ => ∑ l, monomial N l ξ.1 • a l,
        continuous_finsetSum _ fun l _ =>
          ((continuous_monomial N l).comp continuous_subtype_val).smul continuous_const⟩
      map_add' := fun a b => by ext ξ; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext ξ
        simp [Finset.smul_sum, smul_comm c] }
    (N + 1) fun a => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro ξ
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      refine (norm_sum_le _ _).trans ?_
      have h : ∀ l, ‖monomial N l ξ.1 • a l‖ ≤ 1 * ‖a‖ := fun l => by
        rw [norm_smul]
        refine mul_le_mul ?_ (norm_le_pi_norm a l) (norm_nonneg _) zero_le_one
        simpa [ξ.2] using norm_monomial_le N l ξ.1
      exact (Finset.sum_le_sum fun l _ => h l).trans (le_of_eq (by simp))

omit [CompleteSpace R] in
/-- The values of the function of a vector of coefficients. -/
theorem eval_apply (N : ℕ) (a : Fin (N + 1) → R) (ξ : Sphere) :
    eval N a ξ = ∑ l, monomial N l ξ.1 • a l := rfl

/-- The coefficients of a polynomial are its coefficients. -/
theorem coeff_eval (N : ℕ) (a : Fin (N + 1) → R) : coeff N (eval N a) = a := by
  funext k
  have hint : ∀ l, Integrable fun η =>
      ((gauss η : ℂ) * (monomial N l η * conj (monomial N k η))) • a l := fun l => by
    refine Integrable.smul_const ?_ _
    refine (integrable_gauss_smul (f := fun η => monomial N l η * conj (monomial N k η))
      ?_ 1 N fun η _ => ?_).congr (Filter.Eventually.of_forall fun η => by simp)
    · exact ((continuous_monomial N l).mul
        (Complex.continuous_conj.comp (continuous_monomial N k))).continuousOn
    · rw [norm_mul, Complex.norm_conj, one_mul]
      calc ‖monomial N l η‖ * ‖monomial N k η‖
          ≤ Real.sqrt (sq η) ^ N * Real.sqrt (sq η) ^ N :=
            mul_le_mul (norm_monomial_le N l η) (norm_monomial_le N k η) (norm_nonneg _)
              (by positivity)
        _ = sq η ^ N := by rw [← mul_pow, Real.mul_self_sqrt (sq_nonneg η)]
  have h : integrand N k (eval N a) =ᵐ[volume] fun η =>
      ∑ l, ((gauss η : ℂ) * (monomial N l η * conj (monomial N k η))) • a l := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Fin 2 → ℂ))]
      with η hη
    have hs : (Real.sqrt (sq η) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sq_pos hη)).ne'
    rw [integrand, eval_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coe_proj hη, monomial_smul, smul_smul, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    rw [show (Real.sqrt (sq η) : ℂ)⁻¹ ^ N = ((Real.sqrt (sq η) : ℂ) ^ N)⁻¹ from inv_pow _ _]
    field_simp
  rw [coeff_apply, integral_congr_ae h, integral_finsetSum _ fun l _ => hint l]
  simp only [integral_smul_const, Finset.smul_sum, smul_smul, monomialCoeff_mul_integral,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The matrix of a function in degree `N`. -/
noncomputable def quantize (N : ℕ) (f : C(Sphere, R)) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun k l => coeff N (f * eval N (Pi.single l 1)) k

/-- The action of the matrix of a function on a vector. -/
theorem quantize_mulVec (N : ℕ) (f : C(Sphere, R)) (v : Fin (N + 1) → R) :
    (quantize N f).mulVec v = coeff N (f * eval N v) := by
  funext k
  have hv : eval N v = ∑ l, eval N (Pi.single l 1) * ContinuousMap.const _ (v l) := by
    ext ξ
    simp [eval_apply, Pi.single_apply]
  conv_rhs => rw [hv, Finset.mul_sum, map_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, coeff_mul_const]
  rfl

omit [CompleteSpace R] in
/-- The quantisation is additive. -/
theorem quantize_add (N : ℕ) (f g : C(Sphere, R)) :
    quantize N (f + g) = quantize N f + quantize N g := by
  ext k l
  simp [quantize, add_mul]

omit [CompleteSpace R] in
/-- The quantisation of a difference. -/
theorem quantize_sub (N : ℕ) (f g : C(Sphere, R)) :
    quantize N (f - g) = quantize N f - quantize N g := by
  ext k l
  simp [quantize, sub_mul]

omit [CompleteSpace R] in
/-- The quantisation commutes with complex scalars. -/
theorem quantize_smul (N : ℕ) (c : ℂ) (f : C(Sphere, R)) :
    quantize N (c • f) = c • quantize N f := by
  ext k l
  simp [quantize]

/-- The quantisation of a constant. -/
theorem quantize_const (N : ℕ) (r : R) :
    quantize N (ContinuousMap.const _ r) = Matrix.diagonal fun _ => r := by
  ext k l
  rw [quantize, Matrix.of_apply, coeff_const_mul, coeff_eval, Matrix.diagonal_apply,
    Pi.single_apply]
  split_ifs <;> simp

/-- The quantisation is linear for constants from the left. -/
theorem quantize_const_mul (N : ℕ) (r : R) (f : C(Sphere, R)) :
    quantize N (ContinuousMap.const _ r * f) = Matrix.diagonal (fun _ => r) * quantize N f := by
  ext k l
  simp [quantize, mul_assoc, coeff_const_mul]

/-- The quantisation is linear for constants from the right. -/
theorem quantize_mul_const (N : ℕ) (r : R) (f : C(Sphere, R)) :
    quantize N (f * ContinuousMap.const _ r) = quantize N f * Matrix.diagonal (fun _ => r) := by
  ext k l
  simp only [quantize, Matrix.mul_diagonal, Matrix.of_apply]
  rw [show f * ContinuousMap.const _ r * eval N (Pi.single l 1) =
      f * eval N (Pi.single l 1) * ContinuousMap.const _ r by
    ext ξ
    simp [eval_apply, Pi.single_apply], coeff_mul_const]

/-- The quantisation commutes with continuous algebra maps. -/
theorem map_quantize {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (τ : R →ₐ[ℂ] S) (hτ : Continuous τ) (N : ℕ) (f : C(Sphere, R)) :
    (quantize N f).map τ = quantize N ⟨fun ξ => τ (f ξ), hτ.comp f.continuous⟩ := by
  ext k l
  simp only [Matrix.map_apply, quantize, Matrix.of_apply]
  refine (map_coeff ⟨τ.toLinearMap, hτ⟩ N _ k).trans (congrFun (congrArg _ ?_) k)
  ext ξ
  simp [eval_apply, Pi.single_apply]
  rfl

/-- The rotation of the second coordinate. -/
def rotate (z : Circle) : C(Sphere, Sphere) where
  toFun ξ := ⟨![ξ.1 0, z * ξ.1 1], by
    have := ξ.2
    simp only [sq, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Circle.norm_coe, one_mul]
    exact this⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
    have h : ∀ j : Fin 2, Continuous fun ξ : Sphere => ξ.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    fin_cases i
    · exact h 0
    · exact continuous_const.mul (h 1)) _

omit [CompleteSpace R] in
/-- The quantisation of a rotated function. -/
theorem quantize_rotate (N : ℕ) (z : Circle) (f : C(Sphere, R)) (k l : Fin (N + 1)) :
    quantize N (f.comp (rotate z)) k l =
      ((z : ℂ) ^ (l : ℕ) * conj (z : ℂ) ^ (k : ℕ)) • quantize N f k l := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (z : ℂ)]
  have hM : ∀ η, M.mulVec η = ![η 0, z * η 1] := fun η => by
    funext i; fin_cases i <;> simp [M, Matrix.mulVec_diagonal]
  have hsq : ∀ η, sq (M.mulVec η) = sq η := fun η => by
    simp [hM, sq, Circle.norm_coe]
  have hproj : ∀ η, η ≠ 0 → proj (M.mulVec η) = rotate z (proj η) := fun η hη => by
    have hne : M.mulVec η ≠ 0 := fun h0 => (sq_pos hη).ne' (by rw [← hsq, h0]; simp [sq])
    apply Subtype.ext
    rw [coe_proj hne, hsq, hM]
    funext i
    fin_cases i
    · simp [rotate, coe_proj hη, Complex.real_smul]
    · simp [rotate, coe_proj hη, Complex.real_smul]
      ring
  have key : ∀ η, η ≠ 0 →
      integrand N k (f.comp (rotate z) * eval N (Pi.single l 1)) η =
        ((z : ℂ) ^ (l : ℕ) * conj (z : ℂ) ^ (k : ℕ)) •
          integrand N k (f * eval N (Pi.single l 1)) (M.mulVec η) := fun η hη => by
    simp only [integrand, gauss, hsq, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
      eval_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, mul_smul_comm, mul_one, hproj η hη, smul_smul]
    rw [smul_comm ((z : ℂ) ^ (l : ℕ) * conj (z : ℂ) ^ (k : ℕ)) (rexp (-sq η)), smul_smul]
    congr 2
    have hz : (z : ℂ) * conj (z : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
    have hk : (conj (z : ℂ)) ^ N = conj (z : ℂ) ^ (k : ℕ) * conj (z : ℂ) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 k.2)]
    have hl : (z : ℂ) ^ N = (z : ℂ) ^ (l : ℕ) * (z : ℂ) ^ (N - l) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 l.2)]
    have hN : (z : ℂ) ^ N * conj (z : ℂ) ^ N = 1 := by rw [← mul_pow, hz, one_pow]
    simp only [monomial, hM, rotate, ContinuousMap.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, map_mul, map_pow]
    rw [hk, hl] at hN
    linear_combination -((conj (η 0) ^ (k : ℕ) * conj (η 1) ^ (N - k)) *
      ((Real.sqrt (sq η) ^ N : ℝ) : ℂ) *
      ((proj η).1 0 ^ (l : ℕ) * (proj η).1 1 ^ (N - l))) * hN
  simp only [quantize, Matrix.of_apply, coeff_apply]
  rw [smul_comm, integral_congr_ae (g := fun η => ((z : ℂ) ^ (l : ℕ) * conj (z : ℂ) ^ (k : ℕ)) •
      integrand N k (f * eval N (Pi.single l 1)) (M.mulVec η)) ?_, integral_smul,
    integral_comp_mulVec M (by simp [M, Fin.prod_univ_two, Circle.norm_coe])]
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Fin 2 → ℂ))]
    with η hη using key η hη

/-- A matrix as an operator on the functions on the sphere, through the projection to the
polynomials. -/
noncomputable def toOperator (N : ℕ) (a : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    C(Sphere, R) →L[ℂ] C(Sphere, R) :=
  (eval N).comp (ContinuousLinearMap.comp
    (⟨{ toFun := fun v => a.mulVec v
        map_add' := fun v w => a.mulVec_add v w
        map_smul' := fun (c : ℂ) v => a.mulVec_smul c v },
      Continuous.matrix_mulVec continuous_const continuous_id⟩ :
      (Fin (N + 1) → R) →L[ℂ] Fin (N + 1) → R) (coeff N))

omit [CompleteSpace R] in
/-- The values of the operator of a matrix. -/
theorem toOperator_apply (N : ℕ) (a : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (s : C(Sphere, R)) : toOperator N a s = eval N (a.mulVec (coeff N s)) := rfl

/-- The operator of a product is the composite. -/
theorem toOperator_mul (N : ℕ) (a b : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    toOperator N (a * b) = (toOperator N a).comp (toOperator N b) := by
  refine ContinuousLinearMap.ext fun s => ?_
  simp [toOperator_apply, coeff_eval, Matrix.mulVec_mulVec]

omit [CompleteSpace R] in
/-- The operator of a sum. -/
theorem toOperator_add (N : ℕ) (a b : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    toOperator N (a + b) = toOperator N a + toOperator N b := by
  refine ContinuousLinearMap.ext fun s => ?_
  simp [toOperator_apply, Matrix.add_mulVec]

omit [CompleteSpace R] in
/-- The operator of a difference. -/
theorem toOperator_sub (N : ℕ) (a b : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    toOperator N (a - b) = toOperator N a - toOperator N b := by
  refine ContinuousLinearMap.ext fun s => ?_
  simp [toOperator_apply, Matrix.sub_mulVec]

/-- The entries of a matrix are bounded by its operator. -/
theorem norm_entry_le (N : ℕ) (a : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (k l : Fin (N + 1)) :
    ‖a k l‖ ≤ ‖(coeff N : C(Sphere, R) →L[ℂ] _)‖ *
      ‖eval N (Pi.single l (1 : R))‖ * ‖toOperator N a‖ := by
  have h : a k l = coeff N (toOperator N a (eval N (Pi.single l (1 : R)))) k := by
    rw [toOperator_apply, coeff_eval, coeff_eval]
    simp [Matrix.mulVec_single]
  rw [h, mul_assoc]
  refine (norm_le_pi_norm _ k).trans
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  rw [mul_comm]
  exact ContinuousLinearMap.le_opNorm _ _

omit [CompleteSpace R] in
/-- The value at a point of the projection of a function, by the kernel. -/
theorem eval_coeff_apply (N : ℕ) (u : C(Sphere, R)) (ξ : Sphere) :
    eval N (coeff N u) ξ = ∫ η, gauss η •
      ((pairing η ξ.1 ^ N * ((π ^ 2 * N.factorial : ℝ) : ℂ)⁻¹ *
        (Real.sqrt (sq η) ^ N : ℝ)) • u (proj η)) := by
  simp only [eval_apply, coeff_apply, smul_smul, ← integral_smul]
  rw [← integral_finsetSum (f := fun k η => (monomial N k ξ.1 * monomialCoeff N k) •
    integrand N k u η) _ fun k _ =>
      (integrable_integrand N k u).smul (monomial N k ξ.1 * monomialCoeff N k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [integrand, smul_comm _ (gauss η), ← Finset.smul_sum, smul_smul, ← Finset.sum_smul]
  rw [← sum_kernel, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

omit [CompleteSpace R] in
/-- The integral of the kernel in even degree, as a bound on the value at a point. -/
theorem norm_eval_coeff_apply_le (M : ℕ) (u : C(Sphere, R)) (ξ : Sphere) (c d : ℝ)
    (h : ∀ η, η ≠ 0 → (‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M * ‖u (proj η)‖ ≤
      c * ((‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M) + d * sq η ^ (2 * M)) (hc : 0 ≤ c) :
    ‖eval (2 * M) (coeff (2 * M) u) ξ‖ ≤ c * 2 + d * (2 * M + 1) := by
  have hK : (0 : ℝ) < π ^ 2 * (2 * M).factorial := by positivity
  have hi1 : Integrable fun η : Fin 2 → ℂ =>
      gauss η * ((‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M) := by
    refine (integrable_gauss_smul (E := ℝ)
      (f := fun η => (‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M) ?_ (4 ^ M) (2 * M)
      fun η _ => ?_).congr (Filter.Eventually.of_forall fun η => by simp)
    · exact ((((Continuous.norm (by unfold pairing; fun_prop)).pow 2).pow M).mul
        (continuous_sq.pow M)).continuousOn
    · have h1 : ∀ i, ‖ξ.1 i‖ ≤ 1 := fun i => by
        have := norm_apply_sq_le ξ.1 i
        rw [ξ.2] at this
        nlinarith [norm_nonneg (ξ.1 i)]
      have h2 : ‖pairing η ξ.1‖ ≤ ‖η 0‖ + ‖η 1‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_mul, Complex.norm_conj] <;>
          exact mul_le_of_le_one_right (norm_nonneg _) (h1 _)
      have h3 : ‖pairing η ξ.1‖ ^ 2 ≤ 4 * sq η := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 2
        simp only [sq]
        nlinarith [sq_abs (‖η 0‖ - ‖η 1‖), sq_nonneg η, norm_nonneg (η 0), norm_nonneg (η 1),
          pow_two_nonneg (‖η 0‖ - ‖η 1‖)]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (sq_nonneg η) M)),
        two_mul M, pow_add, ← mul_assoc, ← mul_pow 4 (sq η)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 M)
        (pow_nonneg (sq_nonneg η) M)
  have hi2 : Integrable fun η : Fin 2 → ℂ => gauss η * sq η ^ (2 * M) :=
    (integrable_sq_pow_exp one_pos (2 * M)).congr
      (Filter.Eventually.of_forall fun η => by simp [gauss, mul_comm])
  rw [eval_coeff_apply]
  refine (norm_integral_le_of_norm_le
    (((hi1.const_mul c).add (hi2.const_mul d)).mul_const
      (π ^ 2 * (2 * M).factorial)⁻¹) ?_).trans ?_
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Fin 2 → ℂ))]
      with η hη
    rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      norm_pow, Real.norm_of_nonneg hK.le, Real.norm_of_nonneg (gauss_pos η).le,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt (sq η) ^ (2 * M))]
    have hs : Real.sqrt (sq η) ^ (2 * M) = sq η ^ M := by
      rw [pow_mul, Real.sq_sqrt (sq_nonneg η)]
    simp only [Pi.add_apply]
    rw [hs, pow_mul]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h η hη) (gauss_pos η).le)
      (inv_nonneg.2 hK.le)
    rw [pow_mul] at this
    linear_combination this
  · rw [integral_mul_const, integral_add' (hi1.const_mul c) (hi2.const_mul d),
      integral_const_mul, integral_const_mul, integral_gauss_sq_pow, ← div_eq_mul_inv,
      div_le_iff₀ hK, Nat.factorial_succ]
    push_cast
    have := mul_le_mul_of_nonneg_left (integral_kernel_le M ξ.2) hc
    linear_combination this

omit [CompleteSpace R] in
/-- The projection is bounded in even degree. -/
theorem norm_eval_coeff_le (M : ℕ) (u : C(Sphere, R)) :
    ‖eval (2 * M) (coeff (2 * M) u)‖ ≤ 2 * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun ξ => ?_
  refine (norm_eval_coeff_apply_le M u ξ ‖u‖ 0 (fun η _ => ?_) (norm_nonneg u)).trans
    (le_of_eq (by ring))
  rw [zero_mul, add_zero, mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _)
    (mul_nonneg (by positivity) (pow_nonneg (sq_nonneg η) M))

/-- The operator of a quantised function is bounded in even degree. -/
theorem norm_toOperator_quantize_le (M : ℕ) (f : C(Sphere, R)) :
    ‖toOperator (2 * M) (quantize (2 * M) f)‖ ≤ 4 * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s => ?_
  rw [toOperator_apply, quantize_mulVec]
  refine (norm_eval_coeff_le M _).trans ?_
  calc 2 * ‖f * eval (2 * M) (coeff (2 * M) s)‖ ≤ 2 * (‖f‖ * (2 * ‖s‖)) := by
        gcongr
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_eval_coeff_le M s) (norm_nonneg f))
    _ = 4 * ‖f‖ * ‖s‖ := by ring

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
/-- A function that is invariant under the phases is close at points with pairing close to
one. -/
theorem exists_pairing_modulus {g : C(Sphere, R)}
    (hg : ∀ (ξ ξ' : Sphere) (c : ℂ), ξ'.1 = c • ξ.1 → g ξ' = g ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ξ ξ' : Sphere,
      1 - δ < ‖pairing ξ'.1 ξ.1‖ ^ 2 → ‖g ξ' - g ξ‖ ≤ ε := by
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  refine ⟨min 1 (d ^ 2 / 4), by positivity, min_le_left _ _, fun ξ ξ' h => ?_⟩
  set p := pairing ξ'.1 ξ.1
  have hpos : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h
      nlinarith [min_le_left (1 : ℝ) (d ^ 2 / 4)]
  set c : ℂ := p / ‖p‖
  have hc : ‖c‖ = 1 := by simp [c, hpos.ne']
  let η : Sphere := ⟨c • ξ'.1, by
    have := ξ'.2
    simpa [sq, norm_smul, hc] using this⟩
  rw [← hg ξ' η c rfl, ← dist_eq_norm]
  refine (hd' ?_).le
  have hcc : conj c * p = (‖p‖ : ℂ) := by
    have hne : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    simp only [c, map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_assoc, div_self hne, mul_one]
  have hexp : sq (η.1 - ξ.1) = 2 - 2 * ‖p‖ := by
    apply Complex.ofReal_injective
    have h1 : ((sq η.1 : ℝ) : ℂ) = 1 := by rw [η.2, Complex.ofReal_one]
    have h2 : ((sq ξ.1 : ℝ) : ℂ) = 1 := by rw [ξ.2, Complex.ofReal_one]
    have h3 := congrArg conj hcc
    simp only [p, pairing, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal] at hcc h3
    simp only [sq, η, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    push_cast [← Complex.mul_conj'] at h1 h2 ⊢
    simp only [map_sub, map_mul] at h1 h2 ⊢
    simp only [p, pairing]
    linear_combination h1 + h2 - hcc - h3
  have hp1 : ‖p‖ ≤ 1 := by linarith [sq_nonneg (η.1 - ξ.1)]
  have hsmall : sq (η.1 - ξ.1) < d ^ 2 := by
    rw [hexp]
    nlinarith [min_le_right (1 : ℝ) (d ^ 2 / 4)]
  rw [Subtype.dist_eq, dist_pi_lt_iff hd]
  intro i
  rw [dist_eq_norm]
  have := (norm_apply_sq_le (η.1 - ξ.1) i).trans_lt hsmall
  exact lt_of_pow_lt_pow_left₀ 2 hd.le this

/-- For functions invariant under the phases the quantisation is asymptotically multiplicative,
in the norm of operators, along the even degrees. -/
theorem eventually_norm_toOperator_quantize_mul_sub_le (f g : C(Sphere, R))
    (hg : ∀ (ξ ξ' : Sphere) (c : ℂ), ξ'.1 = c • ξ.1 → g ξ' = g ξ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ‖toOperator (2 * M) (quantize (2 * M) f * quantize (2 * M) g) -
      toOperator (2 * M) (quantize (2 * M) (f * g))‖ ≤ ε := by
  obtain ⟨δ, hδ, hδ1, hmod⟩ := exists_pairing_modulus hg
    (ε := ε / (16 * (‖f‖ + 1))) (by positivity)
  have hlim : Tendsto (fun M : ℕ => 2 * ‖g‖ * (1 - δ) ^ M * (2 * (M : ℝ) + 1)) atTop (𝓝 0) := by
    have hr : |1 - δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    have h1 := tendsto_self_mul_const_pow_of_abs_lt_one hr
    have h2 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
    have := ((h1.const_mul 2).add h2).const_mul (2 * ‖g‖)
    simp only [mul_zero, add_zero] at this
    exact this.congr fun M => by ring
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε / (8 * (‖f‖ + 1)) by positivity))]
    with M hM
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun s => ?_
  set u := eval (2 * M) (coeff (2 * M) s)
  have hu : eval (2 * M) (coeff (2 * M) u) = u := by rw [coeff_eval]
  rw [sub_apply, toOperator_mul, ContinuousLinearMap.comp_apply,
    toOperator_apply _ (quantize (2 * M) g), quantize_mulVec, toOperator_apply, quantize_mulVec,
    coeff_eval, toOperator_apply, quantize_mulVec, ← map_sub, ← map_sub, mul_assoc, ← mul_sub]
  refine (norm_eval_coeff_le M _).trans ?_
  have key : ‖eval (2 * M) (coeff (2 * M) (g * u)) - g * u‖ ≤
      ε / (4 * (‖f‖ + 1)) * ‖u‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun ξ => ?_
    have hrw : (eval (2 * M) (coeff (2 * M) (g * u)) - g * u) ξ =
        eval (2 * M) (coeff (2 * M) ((g - ContinuousMap.const _ (g ξ)) * u)) ξ := by
      conv_rhs => rw [sub_mul, map_sub, map_sub, ContinuousMap.sub_apply, eval_apply _
        (coeff (2 * M) (ContinuousMap.const _ (g ξ) * u))]
      simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, coeff_const_mul,
        ← mul_smul_comm, ← Finset.mul_sum]
      rw [← eval_apply, hu]
    rw [hrw]
    refine (norm_eval_coeff_apply_le M _ ξ (ε / (16 * (‖f‖ + 1)) * ‖u‖)
      (2 * ‖g‖ * (1 - δ) ^ M * ‖u‖) (fun η hη => ?_) (by positivity)).trans ?_
    · have hu' : ‖((g - ContinuousMap.const Sphere (g ξ)) * u : C(Sphere, R)) (proj η)‖ ≤
          ‖g (proj η) - g ξ‖ * ‖u‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _))
      have hK : 0 ≤ (‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M :=
        mul_nonneg (by positivity) (pow_nonneg (sq_nonneg η) M)
      refine (mul_le_mul_of_nonneg_left hu' hK).trans ?_
      by_cases hp : (1 - δ) * sq η < ‖pairing η ξ.1‖ ^ 2
      · refine le_add_of_le_of_nonneg ?_ ?_
        · rw [mul_comm _ ((‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M)]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hmod ξ (proj η) ?_) (norm_nonneg _)) hK
          have hpair : pairing (proj η).1 ξ.1 =
              ((Real.sqrt (sq η))⁻¹ : ℝ) * pairing η ξ.1 := by
            simp [coe_proj hη, pairing, Complex.real_smul]
            ring
          rw [hpair, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (sq_nonneg η), inv_mul_eq_div, lt_div_iff₀ (sq_pos hη)]
          exact hp
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (pow_nonneg (by linarith) M)) (norm_nonneg _)) (pow_nonneg (sq_nonneg η) _)
      · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) hK) ?_
        have h1 : (‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M ≤ (1 - δ) ^ M * sq η ^ (2 * M) := by
          rw [two_mul, pow_add, ← mul_assoc, ← mul_pow (1 - δ)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (not_lt.1 hp) M) (pow_nonneg (sq_nonneg η) M)
        have h2 : ‖g (proj η) - g ξ‖ ≤ 2 * ‖g‖ :=
          (norm_sub_le _ _).trans (by
            linarith [g.norm_coe_le_norm (proj η), g.norm_coe_le_norm ξ])
        calc (‖pairing η ξ.1‖ ^ 2) ^ M * sq η ^ M * (‖g (proj η) - g ξ‖ * ‖u‖)
            ≤ (1 - δ) ^ M * sq η ^ (2 * M) * (2 * ‖g‖ * ‖u‖) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity)
                (mul_nonneg (pow_nonneg (by linarith) M) (pow_nonneg (sq_nonneg η) _))
          _ = 2 * ‖g‖ * (1 - δ) ^ M * ‖u‖ * sq η ^ (2 * M) := by ring
    · have h1 := mul_le_mul_of_nonneg_right hM.le (norm_nonneg u)
      have h2 : ε / (16 * (‖f‖ + 1)) * 2 + ε / (8 * (‖f‖ + 1)) = ε / (4 * (‖f‖ + 1)) := by
        field_simp
        ring
      linear_combination h1 + ‖u‖ * h2
  have hsu : ‖u‖ ≤ 2 * ‖s‖ := norm_eval_coeff_le M s
  calc 2 * ‖f * (eval (2 * M) (coeff (2 * M) (g * u)) - g * u)‖
      ≤ 2 * (‖f‖ * (ε / (4 * (‖f‖ + 1)) * (2 * ‖s‖))) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
          (key.trans (mul_le_mul_of_nonneg_left hsu (by positivity))) (norm_nonneg f))
    _ ≤ ε * ‖s‖ := by
        have : ‖f‖ / (‖f‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        calc 2 * (‖f‖ * (ε / (4 * (‖f‖ + 1)) * (2 * ‖s‖)))
            = ε * ‖s‖ * (‖f‖ / (‖f‖ + 1)) := by field_simp; ring
          _ ≤ ε * ‖s‖ := mul_le_of_le_one_right (by positivity) this

end KTheory.Bergman
