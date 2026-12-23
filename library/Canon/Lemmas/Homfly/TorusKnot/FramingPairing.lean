/-
The framing operator against the Hall hallPairing, and gluing along a leg.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.Homfly.TorusKnot.FramingOperator
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.Homfly.TorusKnot.VarsigmaBasic
import Canon.Lemmas.SymmetricFunction.MacdonaldPairing

/-!
# The framing operator and the Hall hallPairing

In power sums the Hall hallPairing makes monomials orthogonal, of square `z_μ`.  The Schur functions
are orthonormal, so the framing operators are self-adjoint.  The involution `p_k ↦ (-1)^(k-1) p_k`
exchanges the vertex operators of `a` and of `-a`, so it exchanges the framings `f` and `-f`.
Hence two legs with equal framings, paired with the substitution `p_k ↦ -z^k p_k` in one of them,
lose their framings.  Against `exp (∑ e_k p_k / k)` the hallPairing is the evaluation at `e`.

## Main results

* `Homfly.TorusKnot.hallPairing_framing_left`: the framing operators are self-adjoint.
* `Homfly.TorusKnot.omegaMap_framing`: the involution changes the sign of the framing.
* `Homfly.TorusKnot.hallPairing_framing_signedScale`: equal framings of a signed hallPairing cancel.
* `Homfly.TorusKnot.hallPairing_cauchyPart`: evaluation by the hallPairing.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction

namespace Homfly.TorusKnot

/-- The signs of a shifted power sum. -/
theorem signed_shift_identity {R : Type*} [CommRing R] (u d x : R) (j : ℕ) :
    (-1) ^ j * u + d * x ^ (j + 1) = (-1) ^ j * (u + -d * (-x) ^ (j + 1)) := by
  have h : (-1 : R) ^ j * (-1) ^ (j + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨j, by omega⟩
  rw [neg_pow x]
  linear_combination (d * x ^ (j + 1)) * h

section Ring

variable {L : Type*} [CommRing L]

/-- The Hall hallPairing in power sums: monomials are orthogonal, of square `z_μ`. -/
def hallPairing : MvPolynomial ℕ L →ₗ[L] MvPolynomial ℕ L →ₗ[L] L :=
  (basisMonomials ℕ L).constr L fun μ =>
    (cycleTypeCentralizer μ : L) • MvPolynomial.lcoeff L μ

/-- The hallPairing with a monomial on the left. -/
theorem hallPairing_monomial (μ : ℕ →₀ ℕ) (c : L) (H : MvPolynomial ℕ L) :
    hallPairing (monomial μ c) H = c * ((cycleTypeCentralizer μ : L) * coeff μ H) := by
  have h : monomial μ c = c • basisMonomials ℕ L μ := by simp [smul_monomial]
  rw [h, map_smul, LinearMap.smul_apply, hallPairing, Module.Basis.constr_basis]
  simp [lcoeff]

/-- The hallPairing as a sum over a set of monomials that contains the support. -/
theorem hallPairing_eq_sum (G H : MvPolynomial ℕ L) {s : Finset (ℕ →₀ ℕ)} (hs : G.support ⊆ s) :
    hallPairing G H = ∑ μ ∈ s, coeff μ G * ((cycleTypeCentralizer μ : L) * coeff μ H) := by
  conv_lhs => rw [G.as_sum, map_sum, LinearMap.sum_apply]
  simp only [hallPairing_monomial]
  exact Finset.sum_subset hs fun μ _ hμ => by rw [notMem_support_iff.1 hμ, zero_mul]

/-- The involution `p_k ↦ (-1)^(k-1) p_k`. -/
def omegaMap : MvPolynomial ℕ L →ₐ[L] MvPolynomial ℕ L :=
  aeval fun j => C ((-1 : L) ^ j) * X j

/-- The substitution `p_k ↦ z^k p_k`. -/
def scaleMap (z : L) : MvPolynomial ℕ L →ₐ[L] MvPolynomial ℕ L :=
  aeval fun j => C (z ^ (j + 1)) * X j

/-- The substitution `p_k ↦ -z^k p_k`. -/
def signedScale (z : L) : MvPolynomial ℕ L →ₐ[L] MvPolynomial ℕ L :=
  aeval fun j => -(C (z ^ (j + 1)) * X j)

/-- The signed substitution is the involution followed by a scaling. -/
theorem signedScale_eq (z : L) (G : MvPolynomial ℕ L) :
    signedScale z G = scaleMap (-z) (omegaMap G) := by
  refine DFunLike.congr_fun (?_ : signedScale z = (scaleMap (-z)).comp omegaMap) G
  refine algHom_ext fun j => ?_
  simp only [signedScale, omegaMap, scaleMap, AlgHom.comp_apply, aeval_X]
  rw [map_mul, algHom_C, aeval_X, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C.map_mul]
  have h : ((-1 : L) ^ j * (-z) ^ (j + 1)) = -(z ^ (j + 1)) := by
    rw [neg_pow z (j + 1), ← mul_assoc, ← pow_add, show j + (j + 1) = 2 * j + 1 by omega,
      pow_succ, pow_mul, neg_one_sq, one_pow]
    ring
  rw [h, map_neg, neg_mul]

/-- The involution squares to the identity. -/
theorem omegaMap_omegaMap (G : MvPolynomial ℕ L) : omegaMap (omegaMap G) = G := by
  refine DFunLike.congr_fun (?_ : (omegaMap (L := L)).comp omegaMap = AlgHom.id L _) G
  refine algHom_ext fun j => ?_
  simp only [omegaMap, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
  rw [map_mul, algHom_C, aeval_X, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C.map_mul,
    ← mul_pow]
  simp

/-- The scaling on a monomial. -/
theorem scaleMap_monomial (z : L) (μ : ℕ →₀ ℕ) (c : L) :
    scaleMap z (monomial μ c) = monomial μ (z ^ Finsupp.weight partWeight μ * c) := by
  rw [scaleMap, aeval_monomial, MvPolynomial.algebraMap_eq]
  simp only [mul_pow, ← C.map_pow, ← pow_mul, Finsupp.prod_mul, ← map_finsuppProd]
  rw [← mul_assoc, ← C.map_mul]
  have hw : (μ.prod fun j k => z ^ ((j + 1) * k)) = z ^ Finsupp.weight partWeight μ := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by simp [partWeight, mul_comm])
  rw [hw, monomial_eq, mul_comm c]

/-- The scaling on a coefficient. -/
theorem coeff_scaleMap (z : L) (μ : ℕ →₀ ℕ) (G : MvPolynomial ℕ L) :
    coeff μ (scaleMap z G) = z ^ Finsupp.weight partWeight μ * coeff μ G := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial ν c =>
    rw [scaleMap_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

/-- The scaling is self-adjoint. -/
theorem hallPairing_scaleMap (z : L) (G H : MvPolynomial ℕ L) :
    hallPairing (scaleMap z G) H = hallPairing G (scaleMap z H) := by
  induction G using MvPolynomial.induction_on' with
  | monomial ν c =>
    rw [scaleMap_monomial, hallPairing_monomial, hallPairing_monomial, coeff_scaleMap]
    ring
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

variable [Algebra ℚ L]

/-- The Schur functions in power sums over `L`. -/
def schurPower (V : YoungDiagram) : MvPolynomial ℕ L :=
  specializePowerSum (fun k => (X (k - 1) : MvPolynomial ℕ L)) (schur ℚ V)

/-- They are the expansions with rational coefficients. -/
theorem schurPower_eq_map (V : YoungDiagram) :
    schurPower (L := L) V = MvPolynomial.map (algebraMap ℚ L) (powerSumExpansion V) := by
  rw [powerSumExpansion, schurPower,
    ringHom_specializePowerSum (MvPolynomial.map (algebraMap ℚ L))]
  simp

/-- The Schur functions are orthonormal. -/
theorem hallPairing_schurPower (A B : YoungDiagram) [Decidable (A = B)] :
    hallPairing (schurPower (L := L) A) (schurPower B) = if A = B then 1 else 0 := by
  rw [hallPairing_eq_sum _ _ (s := (powerSumExpansion A).support)
    (by rw [schurPower_eq_map]; exact support_map_subset _ _)]
  have h := congrArg (algebraMap ℚ L) (sum_coeff_mul_coeff_mul_centralizer A B)
  simp only [map_sum, map_mul, map_natCast] at h
  refine (Finset.sum_congr rfl fun μ _ => ?_).trans (h.trans (by split_ifs <;> simp))
  rw [schurPower_eq_map, schurPower_eq_map, coeff_map, coeff_map]
  ring

/-- The Schur functions in power sums span. -/
theorem span_range_schurPower :
    Submodule.span L (Set.range (schurPower (L := L))) = ⊤ := by
  have hb : schurPower (L := L) = fun V =>
      ((schurBasis L).map (completeToPowerSum L).toLinearEquiv) V := funext fun V => by
    rw [Module.Basis.map_apply, schurBasis_apply, AlgEquiv.toLinearEquiv_apply,
      completeToPowerSum_schur, schurPower]
  rw [hb]
  exact ((schurBasis L).map (completeToPowerSum L).toLinearEquiv).span_eq

/-- Equal values on the Schur functions give equal linear maps. -/
theorem ext_schurPower {M : Type*} [AddCommMonoid M] [Module L M]
    {φ ψ : MvPolynomial ℕ L →ₗ[L] M} (h : ∀ V, φ (schurPower V) = ψ (schurPower V)) : φ = ψ :=
  LinearMap.ext_on span_range_schurPower (by rintro _ ⟨V, rfl⟩; exact h V)

/-- The degree part of `exp (∑ e_k p_k / k)`. -/
def cauchyPart (e : ℕ → L) (s : Finset (ℕ →₀ ℕ)) : MvPolynomial ℕ L :=
  ∑ μ ∈ s, monomial μ (((cycleTypeCentralizer μ : ℚ)⁻¹) • μ.prod fun j k => e (j + 1) ^ k)

/-- Against the exponential the hallPairing is the evaluation. -/
theorem hallPairing_cauchyPart (e : ℕ → L) (G : MvPolynomial ℕ L) {s : Finset (ℕ →₀ ℕ)}
    (hs : G.support ⊆ s) : hallPairing G (cauchyPart e s) = eval (fun j => e (j + 1)) G := by
  classical
  rw [hallPairing_eq_sum G _ hs, eval_eq, Finset.sum_subset hs fun μ _ hμ => by
    rw [notMem_support_iff.1 hμ, zero_mul]]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [cauchyPart, coeff_sum, Finset.sum_eq_single μ (fun ν _ hν => by simp [coeff_monomial, hν])
    (fun h => absurd hμ h), coeff_monomial, if_pos rfl]
  congr 1
  have hz : (cycleTypeCentralizer μ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'
  rw [show (cycleTypeCentralizer μ : L) = algebraMap ℚ L (cycleTypeCentralizer μ : ℚ) from
    (map_natCast (algebraMap ℚ L) _).symm, ← Algebra.smul_def, smul_smul,
    mul_inv_cancel₀ hz, one_smul]
  rfl

end Ring

section Framing

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The framing operator on the Schur functions. -/
theorem framing_schurPower (f : F) (V : YoungDiagram) :
    framing f (schurPower V) = expPow ((V.kappa : F) * f / 2) • schurPower V :=
  framing_schur f V

/-- The framing operators form a group. -/
theorem framing_framing (f g : F) (G : MvPolynomial ℕ (LaurentSeries F)) :
    framing f (framing g G) = framing (f + g) G := by
  refine DFunLike.congr_fun
    (ext_schurPower (φ := (framing f).comp (framing g)) (ψ := framing (f + g)) fun V => ?_) G
  rw [LinearMap.comp_apply, framing_schurPower, map_smul, framing_schurPower, framing_schurPower,
    smul_smul, ← expPow_add]
  congr 2
  ring

/-- The zero framing is the identity. -/
theorem framing_zero (G : MvPolynomial ℕ (LaurentSeries F)) : framing (0 : F) G = G := by
  refine DFunLike.congr_fun
    (ext_schurPower (φ := framing (0 : F)) (ψ := LinearMap.id) fun V => ?_) G
  rw [framing_schurPower, mul_zero, zero_div, expPow_zero, one_smul, LinearMap.id_apply]

/-- **The framing operators are self-adjoint.** -/
theorem hallPairing_framing_left (f : F) (G H : MvPolynomial ℕ (LaurentSeries F)) :
    hallPairing (framing f G) H = hallPairing G (framing f H) := by
  classical
  have h : hallPairing.comp (framing f) = (hallPairing (L := LaurentSeries F)).compl₂ (framing f) := by
    refine ext_schurPower fun A => ext_schurPower fun B => ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, framing_schurPower, map_smul,
      LinearMap.smul_apply, hallPairing_schurPower, smul_eq_mul]
    split_ifs with hAB
    · rw [hAB]
    · simp
  exact LinearMap.congr_fun (LinearMap.congr_fun h G) H

/-- The involution on the coefficient of a vertex. -/
theorem omegaMap_vertexCoeff (a : F) (n : ℕ) :
    omegaMap (vertexCoeff a n) = C ((-1) ^ n) * vertexCoeff (-a) n := by
  rw [vertexCoeff, vertexCoeff]
  refine (ringHom_completeOfPowerSum (omegaMap (L := LaurentSeries F)).toRingHom _ n).trans ?_
  rw [C.map_pow, ← completeOfPowerSum_scale]
  refine completeOfPowerSum_congr (fun k hk => ?_) n
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, omegaMap, map_mul, algHom_C,
    MvPolynomial.algebraMap_eq, aeval_X, Nat.add_sub_cancel, mul_neg, varsigma_neg]
  simp only [map_neg, map_pow, map_one, pow_succ]
  ring

/-- The involution on the shift. -/
theorem omegaMap_shift (a : F) (G : MvPolynomial ℕ (LaurentSeries F)) (k : ℕ) :
    omegaMap ((shift a G).coeff k) =
      C ((-1) ^ k) * (shift (-a) (omegaMap G)).coeff k := by
  have h : (Polynomial.mapRingHom (omegaMap (L := LaurentSeries F)).toRingHom).comp (shift a) =
      ((Polynomial.compRingHom (-Polynomial.X)).comp (shift (-a))).comp
        (omegaMap (L := LaurentSeries F)).toRingHom := by
    refine ringHom_ext (fun r => ?_) fun j => ?_
    · simp [shift, omegaMap]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, omegaMap, aeval_X,
        map_mul, shift, eval₂Hom_X', mul_neg, varsigma_neg, Polynomial.coe_mapRingHom,
        Polynomial.coe_compRingHom, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.C_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, aeval_X, aeval_C,
        MvPolynomial.algebraMap_eq, map_neg, map_pow, map_mul, map_one]
      rw [Polynomial.neg_comp, Polynomial.C_comp]
      exact signed_shift_identity _ _ _ _
  have h1 := congrArg (fun p => Polynomial.coeff p k) (RingHom.congr_fun h G)
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.coe_compRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  rw [h1]
  conv_lhs => rw [show (-Polynomial.X : Polynomial (MvPolynomial ℕ (LaurentSeries F))) =
    Polynomial.C (-1) * Polynomial.X by simp only [map_neg, map_one]; ring,
    Polynomial.comp_C_mul_X_coeff]
  rw [mul_comm, C.map_pow, map_neg, map_one]

/-- The involution exchanges the vertex operators of `a` and of `-a`. -/
theorem omegaMap_vertexOp (a : F) (m : ℤ) (G : MvPolynomial ℕ (LaurentSeries F)) :
    omegaMap (vertexOp a m G) =
      C ((-1 : LaurentSeries F) ^ m) * vertexOp (-a) m (omegaMap G) := by
  set P := shift a G with hP
  set P' := shift (-a) (omegaMap G) with hP'
  set N := max P.natDegree P'.natDegree + 1 with hN
  show omegaMap (P.sum fun j c => vertexCoeffInt a (m + j) * c) =
    C ((-1 : LaurentSeries F) ^ m) * P'.sum fun j c => vertexCoeffInt (-a) (m + j) * c
  rw [Polynomial.sum_over_range' P (fun _ => mul_zero _) N (by omega),
    Polynomial.sum_over_range' P' (fun _ => mul_zero _) N (by omega), map_sum, mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hP, omegaMap_shift, ← hP', vertexCoeffInt, vertexCoeffInt]
  split_ifs with hmj
  · rw [omegaMap_vertexCoeff]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m + j = n := ⟨(m + j).toNat, (Int.toNat_of_nonneg hmj).symm⟩
    rw [hn, Int.toNat_natCast, show m = (n : ℤ) + -(j : ℤ) by omega,
      zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      inv_neg_one, map_mul]
    ring
  · simp

/-- **The involution changes the sign of the framing.** -/
theorem omegaMap_framing (f : F) (G : MvPolynomial ℕ (LaurentSeries F)) :
    omegaMap (framing f G) = framing (-f) (omegaMap G) := by
  have hC : ∀ (g : F) (c : LaurentSeries F) (H : MvPolynomial ℕ (LaurentSeries F)),
      framing g (C c * H) = C c * framing g H := fun g c H => by
    rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  rcases eq_or_ne f 0 with rfl | hf
  · rw [neg_zero, framing_zero, framing_zero]
  induction G using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : MvPolynomial ℕ (LaurentSeries F)) = C c * 1 from (mul_one _).symm, hC,
      framing_one, map_mul, map_one, mul_one, algHom_C, MvPolynomial.algebraMap_eq,
      show (C c : MvPolynomial ℕ (LaurentSeries F)) = C c * 1 from (mul_one _).symm, hC,
      framing_one]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hm : 0 < j + 1 := j.succ_pos
    have hfm : f * ((j + 1 : ℕ) : F) ≠ 0 := mul_ne_zero hf (Nat.cast_ne_zero.2 hm.ne')
    refine mul_left_cancel₀ (a := C (varsigma (f * ((j + 1 : ℕ) : F)))) ?_ ?_
    · exact fun h0 => varsigma_ne_zero hfm (C_injective _ _ (h0.trans C_0.symm))
    have h1 := congrArg omegaMap (varsigma_mul_framing_X_mul f hm p)
    rw [omegaMap_vertexOp, hp, Nat.add_sub_cancel, map_mul, algHom_C, MvPolynomial.algebraMap_eq,
      zpow_natCast] at h1
    rw [mul_comm p (X j), h1, map_mul omegaMap (X j) p,
      show omegaMap (X j : MvPolynomial ℕ (LaurentSeries F)) = C ((-1) ^ j) * X j from
        aeval_X _ _, mul_assoc, hC]
    have h2 := varsigma_mul_framing_X_mul (-f) hm (omegaMap p)
    rw [neg_mul, varsigma_neg, Nat.add_sub_cancel, map_neg] at h2
    rw [← h2, pow_succ, map_mul, map_neg, map_one]
    ring

/-- The framing commutes with the scaling. -/
theorem scaleMap_framing (z : LaurentSeries F) (f : F) (G : MvPolynomial ℕ (LaurentSeries F)) :
    scaleMap z (framing f G) = framing f (scaleMap z G) := by
  have hV : ∀ V, scaleMap z (schurPower (L := LaurentSeries F) V) = z ^ V.card • schurPower V := by
    intro V
    refine MvPolynomial.ext _ _ fun μ => ?_
    rw [coeff_scaleMap, coeff_smul, smul_eq_mul, schurPower_eq_map, coeff_map]
    by_cases h : (powerSumExpansion V).coeff μ = 0
    · simp [h]
    · rw [weight_eq_card_of_coeff_ne_zero h]
  refine DFunLike.congr_fun (ext_schurPower (φ := (scaleMap z).toLinearMap.comp (framing f))
    (ψ := (framing f).comp (scaleMap z).toLinearMap) fun V => ?_) G
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, framing_schurPower, hV, map_smul]
  rw [smul_comm]

/-- **Equal framings of a signed hallPairing cancel.** -/
theorem hallPairing_framing_signedScale (z : LaurentSeries F) (g : F)
    (G H : MvPolynomial ℕ (LaurentSeries F)) :
    hallPairing (framing g G) (signedScale z (framing g H)) = hallPairing G (signedScale z H) := by
  rw [hallPairing_framing_left, signedScale_eq, omegaMap_framing, scaleMap_framing, framing_framing,
    add_neg_cancel, framing_zero, ← signedScale_eq]

end Framing

end Homfly.TorusKnot
