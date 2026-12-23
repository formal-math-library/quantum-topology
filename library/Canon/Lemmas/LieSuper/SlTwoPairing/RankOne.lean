/-
The weight system of `sl_2` on pairings of products of wheels with a matrix of rank one and a
diagonal one.
-/
import Canon.Lemmas.LieSuper.SlTwoPairing.Evaluation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Pairings with a matrix of rank one

Let a series of diagrams have as polynomials the product over the colours `c` of radial series
`F c`. The series of `sinh √z / √z` is an eigenfunction of the Laplacian, so a diagonal entry
`d_c` at a colour with this series only multiplies the pairing by `exp (-d_c ℏ / 4)`. For a
matrix `G w wᵀ` the product collapses to the series `∏ F c (w_c² z)` at one colour.

## Main definitions and results

* `Jacobi.radialMoments`: the moments `∑ g_n (2n+1)!/n! (-G/4)^n ℏ^n`.
* `Jacobi.slWeightSeries_two_pairingSeries_rankOne`: the evaluation.
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial GaussianParts

variable {p : ℕ}

/-- The moments of a radial series for the Gaussian of the coupling `G`. -/
def radialMoments (G : ℂ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff n F * ((2 * n + 1).factorial / n.factorial) * (-G / 4) ^ n

/-- Partial derivatives of polynomials commute. -/
theorem pderiv_pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℂ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f n hf =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, hf, Pi.single_apply]
    split_ifs <;> simp <;> ring

/-- Two operators of matrices commute. -/
theorem commute_quadraticOperator {σ : Type*} [Fintype σ] (A B : σ → σ → ℂ) :
    Commute (quadraticOperator A) (quadraticOperator B) := by
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  refine (Commute.smul_left ?_ _).smul_right _
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  rw [pderiv_pderiv_comm y u, pderiv_pderiv_comm x u, pderiv_pderiv_comm y v,
    pderiv_pderiv_comm x v]

/-- The operator of a sum of matrices. -/
theorem quadraticOperator_scalarExtension_add (A B : Matrix (Colour p) (Colour p) ℂ) :
    quadraticOperator (scalarExtension ℂ p (A + B)) =
      quadraticOperator (scalarExtension ℂ p A) + quadraticOperator (scalarExtension ℂ p B) := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.add_apply, quadraticOperator_scalarExtension, Matrix.add_apply, add_smul,
    sum_add_distrib]

/-- A product of radial series is homogeneous in every degree. -/
theorem isHomogeneous_coeff_prod_radialSeries (F : Colour p → PowerSeries ℂ)
    (T : Finset (Colour p)) (e : ℕ) :
    (PowerSeries.coeff e (∏ c ∈ T, radialSeries c (F c))).IsHomogeneous e := by
  classical
  induction T using Finset.induction generalizing e with
  | empty =>
    rw [prod_empty, PowerSeries.coeff_one]
    split_ifs with h
    · exact h ▸ isHomogeneous_one (Colour p × Fin 3) ℂ
    · exact isHomogeneous_zero _ _ _
  | insert c T hc ih =>
    rw [prod_insert hc, PowerSeries.coeff_mul]
    refine IsHomogeneous.sum _ _ _ fun i hi => ?_
    rw [← mem_antidiagonal.1 hi]
    refine IsHomogeneous.mul ?_ (ih _)
    rw [coeff_radialSeries]
    split_ifs with h
    · obtain ⟨m, hm⟩ := h
      rw [hm, Nat.mul_div_cancel_left m two_pos, neg_pow, mul_comm ((-1) ^ m)
        (colourNormSq c ^ m), mul_assoc, ← map_one C, ← map_neg, ← map_pow, ← map_mul, mul_comm]
      exact (isHomogeneous_colourNormSq_pow c m).C_mul _
    · exact isHomogeneous_zero _ _ _

/-- A product of radial series does not involve the other colours. -/
theorem pderiv_coeff_prod_radialSeries (F : Colour p → PowerSeries ℂ) (T : Finset (Colour p))
    {x : Colour p} (hx : x ∉ T) (a : Fin 3) (e : ℕ) :
    pderiv (x, a) (PowerSeries.coeff e (∏ c ∈ T, radialSeries c (F c))) = 0 := by
  classical
  induction T using Finset.induction generalizing e with
  | empty =>
    rw [prod_empty, PowerSeries.coeff_one]
    split_ifs <;> simp
  | insert c T hc ih =>
    rw [prod_insert hc, PowerSeries.coeff_mul, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [pderiv_mul, ih (fun h => hx (mem_insert_of_mem h)), mul_zero, add_zero, coeff_radialSeries]
    have hxc : x ≠ c := fun h => hx (h ▸ mem_insert_self c T)
    split_ifs
    · rw [neg_pow, pderiv_mul, pderiv_mul, pderiv_colourNormSq_pow, if_neg hxc, pderiv_C,
        show ((-1 : MvPolynomial (Colour p × Fin 3) ℂ) ^ (i.1 / 2)) = C ((-1) ^ (i.1 / 2)) by
          rw [map_pow, map_neg, map_one], pderiv_C]
      simp
    · simp

/-- The Laplacian at a colour turns the series of `sinh √z / √z` into its negative, two degrees
lower. -/
theorem sum_pderiv_pderiv_coeff_radialSeries_sinhSqrtSeries (c : Colour p) (e : ℕ) :
    ∑ a, pderiv (c, a) (pderiv (c, a)
        (PowerSeries.coeff (e + 2) (radialSeries c sinhSqrtSeries))) =
      -PowerSeries.coeff e (radialSeries c sinhSqrtSeries) := by
  classical
  have hQ : ∀ f : MvPolynomial (Colour p × Fin 3) ℂ, ∑ a, pderiv (c, a) (pderiv (c, a) f) =
      quadraticOperator (scalarExtension ℂ p (Matrix.single c c 1)) f := fun f => by
    rw [quadraticOperator_scalarExtension, sum_eq_single c (fun x _ hx => ?_) (by simp),
      sum_eq_single c (fun y _ hy => ?_) (by simp), Matrix.single_apply_same, one_smul]
    · simp [Matrix.single, Ne.symm hy]
    · exact sum_eq_zero fun y _ => by simp [Matrix.single, Ne.symm hx]
  rw [hQ, coeff_radialSeries, coeff_radialSeries]
  rcases Nat.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [if_pos (by omega), if_pos (by omega), show e / 2 = m by omega,
      show (e + 2) / 2 = m + 1 by omega]
    simp only [sinhSqrtSeries, PowerSeries.coeff_mk]
    rw [neg_pow, neg_pow (colourNormSq c) m,
      show ((-1 : MvPolynomial (Colour p × Fin 3) ℂ) ^ (m + 1)) = C ((-1) ^ (m + 1)) by
        rw [map_pow, map_neg, map_one],
      mul_right_comm, ← map_mul, ← smul_eq_C_mul, map_smul, quadraticOperator_colourNormSq_pow,
      Matrix.single_apply_same, one_mul, smul_smul, smul_eq_C_mul,
      show ((-1 : MvPolynomial (Colour p × Fin 3) ℂ) ^ m) = C ((-1) ^ m) by
        rw [map_pow, map_neg, map_one],
      mul_right_comm (C _) _ (C _), ← map_mul, ← neg_mul, ← map_neg]
    congr 2
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by ring, Nat.factorial_succ (2 * m + 1 + 1),
      Nat.factorial_succ (2 * m + 1), pow_succ]
    have h := Nat.cast_ne_zero (R := ℂ).2 (2 * m + 1).factorial_ne_zero
    have h2 : (2 * (m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (2 * m + 1).succ_ne_zero
    have h3 : (2 * (m : ℂ) + 1 + 1 + 1) ≠ 0 := by exact_mod_cast (2 * m + 1 + 1).succ_ne_zero
    push_cast
    field_simp
    ring
  · rw [if_neg (by omega), if_neg (by omega), map_zero, neg_zero]

variable {F : Colour p → PowerSeries ℂ} {T : Finset (Colour p)}
  {N : Matrix (Colour p) (Colour p) ℂ}

/-- The operator of a matrix diagonal on `T`, on a product of radial series over `T`. -/
theorem quadraticOperator_coeff_prod_radialSeries
    (hoff : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → N x y = 0)
    (hdiag : ∀ c ∈ T, N c c ≠ 0 → F c = sinhSqrtSeries) (e : ℕ) :
    quadraticOperator (scalarExtension ℂ p N)
        (PowerSeries.coeff (e + 2) (∏ c ∈ T, radialSeries c (F c))) =
      C (-∑ c ∈ T, N c c) * PowerSeries.coeff e (∏ c ∈ T, radialSeries c (F c)) := by
  classical
  set S := ∏ c ∈ T, radialSeries c (F c) with hS
  rw [quadraticOperator_scalarExtension, ← sum_subset T.subset_univ, ← sum_neg_distrib,
    map_sum, sum_mul]
  swap
  · refine fun x _ hx => sum_eq_zero fun y _ => ?_
    rw [sum_eq_zero fun a _ => ?_, smul_zero]
    rw [pderiv_pderiv_comm, pderiv_coeff_prod_radialSeries F T hx, map_zero]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_eq_single c (fun y _ hy => ?_) (by simp)]
  swap
  · by_cases hyT : y ∈ T
    · rw [hoff c hc y hyT (Ne.symm hy), zero_smul]
    · rw [sum_eq_zero fun a _ => ?_, smul_zero]
      rw [pderiv_coeff_prod_radialSeries F T hyT, map_zero]
  by_cases hN : N c c = 0
  · simp [hN]
  set rest := ∏ b ∈ T.erase c, radialSeries b (F b) with hrest
  have hR : ∀ a d, pderiv (c, a) (PowerSeries.coeff d rest) = 0 :=
    pderiv_coeff_prod_radialSeries F (T.erase c) (by simp)
  have hterm : ∀ (a : Fin 3) (f : MvPolynomial (Colour p × Fin 3) ℂ) (d : ℕ),
      pderiv (c, a) (pderiv (c, a) (f * PowerSeries.coeff d rest)) =
        pderiv (c, a) (pderiv (c, a) f) * PowerSeries.coeff d rest := fun a f d => by
    rw [pderiv_mul, hR, mul_zero, add_zero, pderiv_mul, hR, mul_zero, add_zero]
  rw [hS, ← mul_prod_erase T _ hc, hdiag c hc hN, ← hrest, smul_eq_C_mul, map_neg, neg_mul,
    ← mul_neg]
  congr 1
  simp only [PowerSeries.coeff_mul, map_sum, hterm]
  rw [sum_comm, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ, ← sum_neg_distrib]
  simp only [← sum_mul, sum_pderiv_pderiv_coeff_radialSeries_sinhSqrtSeries, neg_mul]
  have h0 : ∀ a, pderiv (c, a) (pderiv (c, a)
      (PowerSeries.coeff 0 (radialSeries c sinhSqrtSeries))) = 0 := fun a => by
    rw [coeff_radialSeries]
    simp
  have h1 : ∀ a, pderiv (c, a) (pderiv (c, a)
      (PowerSeries.coeff (0 + 1) (radialSeries c sinhSqrtSeries))) = 0 := fun a => by
    rw [coeff_radialSeries]
    simp
  simp only [h0, h1, sum_const_zero, zero_mul, zero_add]

/-- The substitution of the multiples `w c y` of one vector `y` for the vectors of the colours. -/
def collapse (w : Colour p → ℂ) :
    MvPolynomial (Colour p × Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Colour 1 × Fin 3) ℂ :=
  aeval fun x => C (w x.1) * X (0, x.2)

/-- A derivative after the substitution. -/
theorem pderiv_collapse (w : Colour p → ℂ) (a : Fin 3) (f : MvPolynomial (Colour p × Fin 3) ℂ) :
    pderiv (0, a) (collapse w f) = collapse w (∑ x, w x • pderiv (x, a) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [collapse]
  | add f g hf hg => simp only [map_add, hf, hg, smul_add, sum_add_distrib]
  | mul_X f n hf =>
    obtain ⟨x, b⟩ := n
    have hX : collapse w (X (x, b)) = C (w x) * X (0, b) := aeval_X _ _
    have hs : ∑ y, w y • pderiv (y, a) (X (x, b) : MvPolynomial (Colour p × Fin 3) ℂ) =
        C (w x) * if b = a then 1 else 0 := by
      rw [sum_eq_single x (fun y _ hy => ?_) (by simp), pderiv_X, smul_eq_C_mul]
      · simp [Pi.single_apply]
      · rw [pderiv_X_of_ne (by simp [Ne.symm hy]), smul_zero]
    rw [map_mul, pderiv_mul, hf, hX, pderiv_C_mul, pderiv_X]
    have hf' : ∑ y, w y • (f * pderiv (y, a) (X (x, b))) = f * ∑ y, w y • pderiv (y, a) (X (x, b)) :=
      by rw [mul_sum]; simp only [mul_smul_comm]
    simp only [pderiv_mul, smul_add, sum_add_distrib, hf', hs]
    simp only [← smul_mul_assoc, ← sum_mul, map_add, map_mul, hX]
    by_cases h : b = a <;> simp [collapse, h]

/-- The substitution intertwines the operator of a matrix of rank one with the Laplacian. -/
theorem collapse_quadraticOperator (G : ℂ) (w : Colour p → ℂ)
    (f : MvPolynomial (Colour p × Fin 3) ℂ) :
    collapse w (quadraticOperator (scalarExtension ℂ p (G • Matrix.vecMulVec w w)) f) =
      quadraticOperator (scalarExtension ℂ 1 (Matrix.of fun _ _ => G)) (collapse w f) := by
  rw [quadraticOperator_scalarExtension, quadraticOperator_scalarExtension]
  simp only [Fin.sum_univ_one, Matrix.of_apply, pderiv_collapse, ← map_sum, ← map_smul]
  refine congrArg _ ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, map_sum,
    Derivation.map_smul, smul_sum, smul_smul]
  conv_rhs => rw [sum_comm]; enter [2, y]; rw [sum_comm]

/-- The substitution keeps the constant term. -/
theorem constantCoeff_collapse (w : Colour p → ℂ) (f : MvPolynomial (Colour p × Fin 3) ℂ) :
    constantCoeff (collapse w f) = constantCoeff f := by
  have h : (constantCoeff : MvPolynomial (Colour 1 × Fin 3) ℂ →+* ℂ).comp
      (collapse w).toRingHom = constantCoeff :=
    MvPolynomial.ringHom_ext (fun c => by simp [collapse]) fun x => by simp [collapse]
  exact DFunLike.congr_fun h f

/-- The substitution turns a radial series into one at the vector `y`, rescaled. -/
theorem map_collapse_radialSeries (w : Colour p → ℂ) (c : Colour p) (H : PowerSeries ℂ) :
    PowerSeries.map (collapse w).toRingHom (radialSeries c H) =
      radialSeries (0 : Colour 1) (PowerSeries.rescale (w c ^ 2) H) := by
  ext1 e
  rw [PowerSeries.coeff_map, coeff_radialSeries, coeff_radialSeries, PowerSeries.coeff_rescale]
  have hn : collapse w (colourNormSq c) = C (w c ^ 2) * colourNormSq (0 : Colour 1) := by
    simp only [collapse, colourNormSq, map_sum, map_pow, aeval_X, mul_sum, mul_pow]
  have hC : ∀ z : ℂ, collapse w (C z) = C z := fun z => aeval_C _ _
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  split_ifs
  · rw [map_mul, map_pow, map_neg, hn, hC, neg_pow, neg_pow (colourNormSq (0 : Colour 1)),
      mul_pow, map_mul]
    simp only [map_pow]
    ring
  · exact map_zero _

/-- The moments of a matrix `G w wᵀ` on a product of radial series. -/
theorem constantCoeff_quadraticOperator_pow_rankOne (G : ℂ) (w : Colour p → ℂ) (n : ℕ) :
    constantCoeff ((quadraticOperator (scalarExtension ℂ p (G • Matrix.vecMulVec w w)) ^ n)
        (PowerSeries.coeff (2 * n) (∏ c ∈ T, radialSeries c (F c)))) =
      4 ^ n * n.factorial *
        PowerSeries.coeff n (radialMoments G (∏ c ∈ T, PowerSeries.rescale (w c ^ 2) (F c))) := by
  have hcomm : ∀ (j : ℕ) f, collapse w
      ((quadraticOperator (scalarExtension ℂ p (G • Matrix.vecMulVec w w)) ^ j) f) =
      (quadraticOperator (scalarExtension ℂ 1 (Matrix.of fun _ _ => G)) ^ j) (collapse w f) := by
    intro j f
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        collapse_quadraticOperator, ih]
  have hmap : collapse w (PowerSeries.coeff (2 * n) (∏ c ∈ T, radialSeries c (F c))) =
      PowerSeries.coeff (2 * n) (radialSeries (0 : Colour 1)
        (∏ c ∈ T, PowerSeries.rescale (w c ^ 2) (F c))) := by
    refine (PowerSeries.coeff_map (collapse w).toRingHom (2 * n) _).symm.trans ?_
    refine congrArg (PowerSeries.coeff (2 * n)) ?_
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun c _ => map_collapse_radialSeries w c (F c)
  rw [← constantCoeff_collapse w, hcomm, hmap, coeff_radialSeries, if_pos (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n two_pos, neg_pow, mul_right_comm, ← map_one C, ← map_neg, ← map_pow,
    ← map_mul, ← smul_eq_C_mul, map_smul, quadraticOperator_pow_colourNormSq_pow,
    MvPolynomial.constantCoeff_smul, constantCoeff_C, smul_eq_mul, radialMoments,
    PowerSeries.coeff_mk, Matrix.of_apply, neg_div, neg_pow (G / 4), div_pow]
  have h := Nat.cast_ne_zero (R := ℂ).2 n.factorial_ne_zero
  field_simp

/-- **The weight system of `sl_2` on a pairing with a matrix of rank one and a diagonal one.** -/
theorem slWeightSeries_two_pairingSeries_rankOne
    {P : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))} (hP : IsStrutFreeSeries P)
    (hS : slTwoPolynomialSeries P = ∏ c ∈ T, radialSeries c (F c)) (G : ℂ) (w : Colour p → ℂ)
    (hoff : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → N x y = 0)
    (hdiag : ∀ c ∈ T, N c c ≠ 0 → F c = sinhSqrtSeries) :
    slWeightSeries ℂ 2 (pairingSeries (G • Matrix.vecMulVec w w + N) P) =
      PowerSeries.rescale (-(∑ c ∈ T, N c c) / 4) (PowerSeries.exp ℂ) *
        radialMoments G (∏ c ∈ T, PowerSeries.rescale (w c ^ 2) (F c)) := by
  ext n
  set S := ∏ c ∈ T, radialSeries c (F c) with hSdef
  have hcomp : ∀ d, so3Polynomial ℂ p (GradedCompletion.component _ d P) =
      C ((-2 : ℂ)⁻¹ ^ d) * PowerSeries.coeff d S := fun d => by
    rw [← hS, coeff_slTwoPolynomialSeries, ← mul_assoc, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0), one_pow, map_one, one_mul]
  have hhom : ∀ d, (PowerSeries.coeff d S).IsHomogeneous d :=
    isHomogeneous_coeff_prod_radialSeries F T
  set D := ∑ c ∈ T, N c c with hD
  set QN := quadraticOperator (scalarExtension ℂ p N) with hQN
  set QG := quadraticOperator (scalarExtension ℂ p (G • Matrix.vecMulVec w w)) with hQG
  have hpow : ∀ j i : ℕ, (QN ^ j) (PowerSeries.coeff (2 * i + 2 * j) S) =
      C ((-D) ^ j) * PowerSeries.coeff (2 * i) S := by
    intro j i
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply, show 2 * i + 2 * (j + 1) = (2 * i + 2 * j) + 2 by ring,
        hQN, quadraticOperator_coeff_prod_radialSeries hoff hdiag, ← smul_eq_C_mul, map_smul,
        ← hQN, ih, smul_eq_C_mul, ← mul_assoc, ← map_mul, ← pow_succ']
  rw [coeff_slWeightSeries_two_pairingSeries _ P hP n, sum_eq_single (2 * n)]
  · rw [hcomp, ← smul_eq_C_mul, map_smul, map_smul, show 2 * (2 * n) - 2 * n = 2 * n by omega,
      homogeneousComponent_of_mem (hhom _), if_pos rfl, wickPairing_of_isHomogeneous _ (hhom _),
      quadraticOperator_scalarExtension_add, ← hQN, ← hQG,
      (commute_quadraticOperator _ _ : Commute QG QN).add_pow, LinearMap.sum_apply, map_sum,
      smul_eq_mul, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← sum_range_reflect (fun i => (PowerSeries.coeff i) _ * (PowerSeries.coeff (n - i)) _)]
    simp only [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hin]
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, map_nsmul,
      map_nsmul, show 2 * n = 2 * i + 2 * (n - i) by omega, hpow, ← smul_eq_C_mul, map_smul,
      MvPolynomial.constantCoeff_smul, constantCoeff_quadraticOperator_pow_rankOne,
      show 2 * i + 2 * (n - i) = 2 * n by omega, nsmul_eq_mul, smul_eq_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, neg_div, neg_pow (D / 4), neg_pow D,
      div_pow, Nat.cast_choose ℂ hin]
    simp only [map_div₀, map_one, map_natCast]
    rw [show (4 : ℂ) ^ (n - i) = ((4 : ℂ) ^ n) / 4 ^ i from
      eq_div_of_mul_eq (pow_ne_zero _ (by norm_num)) (by rw [← pow_add, Nat.sub_add_cancel hin]),
      show (-2 : ℂ)⁻¹ ^ (2 * n) = (4 : ℂ)⁻¹ ^ n by rw [pow_mul]; norm_num]
    have h := Nat.cast_ne_zero (R := ℂ).2 n.factorial_ne_zero
    have h' := Nat.cast_ne_zero (R := ℂ).2 i.factorial_ne_zero
    have e2 : (-2 : ℂ) ^ n * (-(1 / 2)) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [inv_pow]
    field_simp
    rw [e2, one_mul]
  · intro d hd hne
    rw [hcomp, ← smul_eq_C_mul, map_smul, map_smul, homogeneousComponent_of_mem (hhom d), if_neg,
      map_zero, smul_zero]
    rw [mem_Icc] at hd
    omega
  · intro h
    exact (h (mem_Icc.2 ⟨by omega, by omega⟩)).elim

end Jacobi

end
