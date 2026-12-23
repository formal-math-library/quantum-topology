/-
The weight system of `sl_2` on pairings of radial series.
-/
import Canon.Aarhus.LensPairing
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.LieSuper.SlTwoPairing.Radial
import Canon.Lemmas.LieSuper.SlTwoPairing.StrutFree
import Canon.Lemmas.LieSuper.SlWeightSeriesMul

/-!
# Gaussian moments of radial series

For a series of diagrams at one colour whose polynomials are radial with series `G = ∑ g_m z ^ m`,
the weight system of `sl_2` takes its pairing through struts weighted by a matrix `A` to
`∑ g_m (2 m + 1)! / m! (-A_cc / 4) ^ m ℏ ^ m`.

* `Jacobi.slWeightSeries_two_pairingSeries_radial`
* `Jacobi.slWeightSeries_two_thetaExp`: `exp (a θ)` goes to `exp (12 a ℏ)`.
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial GaussianParts

variable {p : ℕ}

/-- The derivative of a power of the squared length. -/
theorem pderiv_colourNormSq_pow (c x : Colour p) (a : Fin 3) (m : ℕ) :
    pderiv (x, a) (colourNormSq c ^ m) =
      if x = c then C (2 * m : ℂ) * X (c, a) * colourNormSq c ^ (m - 1) else 0 := by
  have h : pderiv (x, a) (colourNormSq c) = if x = c then 2 * X (c, a) else 0 := by
    rw [colourNormSq, map_sum]
    by_cases hx : x = c
    · subst hx
      rw [if_pos rfl, sum_eq_single a (fun b _ hb => ?_) (by simp), pderiv_pow, pderiv_X_self]
      · simp
      · rw [pderiv_pow, pderiv_X_of_ne (by simpa using hb), mul_zero]
    · rw [if_neg hx]
      refine sum_eq_zero fun b _ => ?_
      rw [pderiv_pow, pderiv_X_of_ne (by simp [Ne.symm hx]), mul_zero]
  rw [pderiv_pow, h]
  split_ifs
  · simp only [map_mul, map_ofNat, map_natCast]
    ring
  · rw [mul_zero]

/-- The operator of a matrix, summed first over the coordinates. -/
theorem quadraticOperator_scalarExtension (A : Matrix (Colour p) (Colour p) ℂ)
    (f : MvPolynomial (Colour p × Fin 3) ℂ) :
    quadraticOperator (scalarExtension ℂ p A) f =
      ∑ x, ∑ y, A x y • ∑ a, pderiv (x, a) (pderiv (y, a) f) := by
  simp only [quadraticOperator, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, Fintype.sum_prod_type, scalarExtension, smul_sum, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- The operator of a matrix on a power of the squared length. -/
theorem quadraticOperator_colourNormSq_pow (A : Matrix (Colour p) (Colour p) ℂ) (c : Colour p)
    (m : ℕ) :
    quadraticOperator (scalarExtension ℂ p A) (colourNormSq c ^ (m + 1)) =
      (A c c * (2 * (m + 1) * (2 * m + 3))) • colourNormSq c ^ m := by
  rw [quadraticOperator_scalarExtension, sum_eq_single c, sum_eq_single c]
  · rw [mul_smul]
    congr 1
    simp only [pderiv_colourNormSq_pow, if_true, pderiv_mul, pderiv_C, zero_mul, zero_add,
      pderiv_X_self, mul_one, Nat.add_sub_cancel]
    rcases m with _ | m
    · simp only [Fin.sum_univ_three, smul_eq_C_mul, map_mul, map_ofNat,
        Nat.cast_zero, Nat.cast_one, map_zero, zero_add, mul_zero, zero_mul, add_zero, mul_one,
        pow_zero]
      ring
    · simp only [Nat.add_sub_cancel, Fin.sum_univ_three, smul_eq_C_mul, map_mul, map_add,
        map_ofNat, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      rw [pow_succ, colourNormSq, Fin.sum_univ_three]
      ring
  · intro y _ hy
    rw [sum_eq_zero fun a _ => ?_, smul_zero]
    rw [pderiv_colourNormSq_pow, if_neg hy, map_zero]
  · simp
  · intro x _ hx
    refine sum_eq_zero fun y _ => ?_
    rw [sum_eq_zero fun a _ => ?_, smul_zero]
    rw [pderiv_colourNormSq_pow]
    split_ifs
    · rw [pderiv_mul, pderiv_mul, pderiv_C, pderiv_X_of_ne (by simp [Ne.symm hx]),
        pderiv_colourNormSq_pow, if_neg hx]
      simp
    · exact map_zero _
  · simp

/-- The Gaussian moment of a power of the squared length. -/
theorem quadraticOperator_pow_colourNormSq_pow (A : Matrix (Colour p) (Colour p) ℂ) (c : Colour p)
    (m : ℕ) :
    (quadraticOperator (scalarExtension ℂ p A) ^ m) (colourNormSq c ^ m) =
      C (A c c ^ m * (2 * m + 1).factorial) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (quadraticOperator (scalarExtension ℂ p A)) m, Module.End.mul_apply,
      quadraticOperator_colourNormSq_pow, map_smul, ih, smul_eq_C_mul, ← map_mul]
    congr 1
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by ring, Nat.factorial_succ (2 * m + 1 + 1),
      Nat.factorial_succ (2 * m + 1)]
    push_cast
    ring

/-- The squared length is homogeneous of degree two. -/
theorem isHomogeneous_colourNormSq_pow (c : Colour p) (m : ℕ) :
    (colourNormSq c ^ m).IsHomogeneous (2 * m) :=
  (IsHomogeneous.sum _ _ _ fun a _ => (isHomogeneous_X ℂ (c, a)).pow 2).pow m

/-- On homogeneous polynomials the Wick pairing is a constant term. -/
theorem wickPairing_of_isHomogeneous {σ : Type*} [Fintype σ] (B : σ → σ → ℂ) {m : ℕ}
    {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous (2 * m)) :
    wickPairing B f =
      ((-2 : ℂ)⁻¹ ^ m / m.factorial) * constantCoeff ((quadraticOperator B ^ m) f) := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i, s i = 2 * m := by
    have := hf (mem_support_iff.1 hs)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have hb : monomial s (1 : ℂ) = basisMonomials σ ℂ s := by simp
  have hw : wickPairing B (monomial s 1) = ((-2 : ℂ)⁻¹ ^ m / m.factorial) *
      constantCoeff ((quadraticOperator B ^ m) (monomial s 1)) := by
    conv_lhs => rw [wickPairing, hb, Module.Basis.constr_basis, hdeg,
      Nat.mul_div_cancel_left m two_pos]
  rw [show monomial s (f.coeff s) = f.coeff s • monomial s 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul, hw, smul_eq_mul,
    MvPolynomial.constantCoeff_smul, smul_eq_mul]
  ring

/-- **The weight system of `sl_2` on the pairing of a radial series.** -/
theorem slWeightSeries_two_pairingSeries_radial (A : Matrix (Colour p) (Colour p) ℂ) (c : Colour p)
    {P : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))} (hP : IsStrutFreeSeries P)
    {G : PowerSeries ℂ} (hG : slTwoPolynomialSeries P = radialSeries c G) (n : ℕ) :
    PowerSeries.coeff n (slWeightSeries ℂ 2 (pairingSeries A P)) =
      PowerSeries.coeff n G * ((2 * n + 1).factorial / n.factorial) * (-(A c c) / 4) ^ n := by
  have hcomp : ∀ d, so3Polynomial ℂ p (GradedCompletion.component _ d P) =
      if 2 ∣ d then C ((-(1 / 4) : ℂ) ^ (d / 2) * PowerSeries.coeff (d / 2) G) *
        colourNormSq c ^ (d / 2) else 0 := fun d => by
    have h := congrArg (PowerSeries.coeff d) hG
    rw [coeff_slTwoPolynomialSeries, coeff_radialSeries] at h
    have h0 : C ((-2 : ℂ) ^ d) ≠ (0 : MvPolynomial (Colour p × Fin 3) ℂ) := by simp
    refine mul_left_cancel₀ h0 (h.trans ?_)
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      have e : (-2 : ℂ) ^ (2 * m) * ((-(1 / 4)) ^ m * PowerSeries.coeff m G) =
          (-1) ^ m * PowerSeries.coeff m G := by
        rw [← mul_assoc, pow_mul, ← mul_pow]
        norm_num
      rw [Nat.mul_div_cancel_left m two_pos, ← mul_assoc, ← map_mul, e, map_mul, map_pow, map_neg,
        map_one, neg_pow (colourNormSq c)]
      ring
    · rw [mul_zero]
  rw [coeff_slWeightSeries_two_pairingSeries A P hP n, sum_eq_single (2 * n)]
  · rw [hcomp, if_pos (dvd_mul_right 2 n), Nat.mul_div_cancel_left n two_pos,
      show 2 * (2 * n) - 2 * n = 2 * n by omega, homogeneousComponent_of_mem
        ((isHomogeneous_colourNormSq_pow c n).C_mul _), if_pos rfl, ← smul_eq_C_mul, map_smul,
      wickPairing_of_isHomogeneous _ (isHomogeneous_colourNormSq_pow c n),
      quadraticOperator_pow_colourNormSq_pow, constantCoeff_C, smul_eq_mul]
    rw [show (-(1 / 4) : ℂ) = (-2)⁻¹ * 2⁻¹ by norm_num, mul_pow,
        show (-(A c c) / 4 : ℂ) = (-2 * (-2)⁻¹) * ((-2)⁻¹ * 2⁻¹) * A c c by norm_num; ring,
        mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  · intro d hd hne
    rw [hcomp]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left m two_pos, ← smul_eq_C_mul, map_smul,
        homogeneousComponent_of_mem (isHomogeneous_colourNormSq_pow c m), if_neg, smul_zero,
        map_zero]
      rw [mem_Icc] at hd
      omega
    · simp
  · intro h
    exact (h (mem_Icc.2 ⟨by omega, by omega⟩)).elim

/-- The weight system of the cross product on the theta graph. -/
theorem epsilonWeight_theta : Space.epsilonWeight ℂ Empty.elim (Diagram.theta.cls ℂ) = -6 := by
  rw [Space.epsilonWeight_cls, stateSum_epsilonInt_theta]
  norm_num

/-- The weight system of `sl_2` takes `exp (a θ)` to `exp (12 a ℏ)`. -/
theorem slWeightSeries_two_thetaExp (a : ℂ) :
    slWeightSeries ℂ 2 (Aarhus.thetaExp a) = PowerSeries.rescale (12 * a) (PowerSeries.exp ℂ) := by
  rw [Aarhus.thetaExp]
  set x := GradedCompletion.ofHomogeneous (Space.degreePart ℂ) 1 ⟨a • Diagram.theta.cls ℂ,
    Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart ℂ Diagram.theta)⟩ with hx
  have hW : slWeightSeries ℂ 2 x = PowerSeries.C (12 * a) * PowerSeries.X := by
    ext d
    rw [coeff_slWeightSeries_two, hx, GradedCompletion.component_ofHomogeneous,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs with h
    · subst h
      rw [map_smul, epsilonWeight_theta, smul_eq_mul]
      ring
    all_goals simp
  let W : Space.Completed ℂ →* PowerSeries ℂ :=
    ⟨⟨slWeightSeries ℂ 2, slWeightSeries_map_one two_ne_zero⟩, slWeightSeries_mul two_ne_zero⟩
  ext d
  have hterm : ∀ n, (-2 : ℂ) ^ d * Space.epsilonWeight ℂ Empty.elim
      (GradedCompletion.component (Space.degreePart ℂ) d (x ^ n)) =
        if d = n then (12 * a) ^ n else 0 := fun n => by
    rw [← coeff_slWeightSeries_two, show slWeightSeries ℂ 2 (x ^ n) = slWeightSeries ℂ 2 x ^ n from
      map_pow W x n, hW, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [coeff_slWeightSeries_two, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    GradedCompletion.component_exp, map_sum, mul_sum]
  simp only [map_smul, smul_eq_mul, mul_left_comm ((-2 : ℂ) ^ d), hterm, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.self_mem_range_succ d)]
  simp [mul_comm]

end Jacobi

end
