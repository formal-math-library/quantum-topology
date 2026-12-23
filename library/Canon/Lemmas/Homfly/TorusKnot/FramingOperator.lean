/-
The framing operator and its relation with the vertex operators.
-/
import Canon.Combinatorics.Young.Kappa
import Canon.Lemmas.Homfly.TorusKnot.AlternantVertex

/-!
# The framing operator

`framing f` multiplies the expansion of the Schur function of `V` in power sums by
`q^(f κ_V / 2)`.  In `N` variables and against the alternant it multiplies a monomial by a power
of `q` that is quadratic in the exponents; with the form of the vertex operators there, this
carries multiplication by power sums to vertex operators.

## Main definitions

* `Homfly.TorusKnot.completeToPowerSum`: the symmetric functions in complete functions and in
  power sums.
* `Homfly.TorusKnot.framing`: the framing operator.

## Main results

* `Homfly.TorusKnot.framing_schur`: the values on the Schur functions.
* `Homfly.TorusKnot.varsigma_mul_framing_X_mul`: multiplication by a power sum becomes a vertex
  operator.
* `Homfly.TorusKnot.varsigma_mul_framing_vertexOp_one`: the framing of a vertex operator at `1`.
-/

noncomputable section

open Finset TopologicalVertex

namespace Homfly.TorusKnot

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The expansion of the complete functions in power sums, as an isomorphism. -/
def completeToPowerSum (L : Type*) [CommRing L] [Algebra ℚ L] :
    MvPolynomial ℕ L ≃ₐ[L] MvPolynomial ℕ L :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun m =>
      SymmetricFunction.completeOfPowerSum (fun k => MvPolynomial.X (k - 1)) (m + 1))
    (MvPolynomial.aeval fun j =>
      MvPolynomial.map (algebraMap ℚ L) (SymmetricFunction.powerSum ℚ (j + 1)))
    (MvPolynomial.algHom_ext fun j => by
      have h : ∀ P : MvPolynomial ℕ ℚ,
          MvPolynomial.aeval (fun m => SymmetricFunction.completeOfPowerSum
            (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ L)) (m + 1))
            (MvPolynomial.map (algebraMap ℚ L) P) =
          SymmetricFunction.specializePowerSum
            (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ L)) P := fun P => by
        rw [MvPolynomial.aeval_map_algebraMap]
        rfl
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, h,
        SymmetricFunction.specializePowerSum_apply_powerSum]
      simp)
    (MvPolynomial.algHom_ext fun m => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
      refine (SymmetricFunction.ringHom_completeOfPowerSum (K := MvPolynomial ℕ L)
        (L := MvPolynomial ℕ L) (MvPolynomial.aeval fun j =>
        MvPolynomial.map (algebraMap ℚ L) (SymmetricFunction.powerSum ℚ (j + 1))).toRingHom
        _ _).trans ?_
      rw [SymmetricFunction.completeOfPowerSum_congr
        (p' := fun k => MvPolynomial.map (algebraMap ℚ L) (SymmetricFunction.powerSum ℚ k))
        fun k hk => by simp [Nat.sub_add_cancel hk],
        ← SymmetricFunction.ringHom_completeOfPowerSum,
        SymmetricFunction.completeOfPowerSum_powerSum, SymmetricFunction.complete,
        if_neg (by omega), if_neg (by omega)]
      simp)

/-- The expansion of a Schur function in power sums. -/
theorem completeToPowerSum_schur (L : Type*) [CommRing L] [Algebra ℚ L] (V : YoungDiagram) :
    completeToPowerSum L (SymmetricFunction.schur L V) =
      SymmetricFunction.specializePowerSum
        (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ L)) (SymmetricFunction.schur ℚ V) := by
  set h : ℕ → MvPolynomial ℕ L :=
    SymmetricFunction.completeOfPowerSum fun k => MvPolynomial.X (k - 1) with hh
  have h0 : h 0 = 1 := by rw [hh, SymmetricFunction.completeOfPowerSum]
  exact (JacobiTrudi.map_schur (completeToPowerSum L).toAlgHom.toRingHom h0
    (fun m => by simp [completeToPowerSum, hh]) V le_rfl).trans
    (JacobiTrudi.map_schur (SymmetricFunction.specializePowerSum fun k =>
      (MvPolynomial.X (k - 1) : MvPolynomial ℕ L)).toRingHom h0
      (fun m => by simp [SymmetricFunction.specializePowerSum, hh]) V le_rfl).symm

/-- The framing operator `s_V ↦ q^(f κ_V / 2) s_V` on the symmetric functions in power sums. -/
def framing (f : F) :
    MvPolynomial ℕ (LaurentSeries F) →ₗ[LaurentSeries F] MvPolynomial ℕ (LaurentSeries F) :=
  (completeToPowerSum (LaurentSeries F)).toLinearMap.comp
    (((SymmetricFunction.schurBasis (LaurentSeries F)).constr (LaurentSeries F) fun V =>
        expPow ((V.kappa : F) * f / 2) • SymmetricFunction.schur (LaurentSeries F) V).comp
      (completeToPowerSum (LaurentSeries F)).symm.toLinearMap)

/-- The values of the framing operator on the Schur functions. -/
theorem framing_schur (f : F) (V : YoungDiagram) :
    framing f (SymmetricFunction.specializePowerSum
        (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries F)))
        (SymmetricFunction.schur ℚ V)) =
      expPow ((V.kappa : F) * f / 2) • SymmetricFunction.specializePowerSum
        (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries F)))
        (SymmetricFunction.schur ℚ V) := by
  rw [← completeToPowerSum_schur, framing, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply,
    show SymmetricFunction.schur (LaurentSeries F) V = SymmetricFunction.schurBasis _ V from
      (SymmetricFunction.schurBasis_apply _ V).symm,
    Module.Basis.constr_basis, map_smul, SymmetricFunction.schurBasis_apply]

/-- The framing operator fixes `1`. -/
theorem framing_one {F : Type*} [Field F] [Algebra ℚ F] (f : F) :
    framing f (1 : MvPolynomial ℕ (LaurentSeries F)) = 1 := by
  have hc : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra hne
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
  have h : SymmetricFunction.schur ℚ (⊥ : YoungDiagram) = 1 := by
    have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) := ⟨fun i => by have := i.isLt; omega⟩
    exact Matrix.det_isEmpty
  have h1 := framing_schur f ⊥
  rw [h, map_one, show (⊥ : YoungDiagram).kappa = 0 by simp [YoungDiagram.kappa, hc]] at h1
  simpa using h1

section Variables

variable {N : ℕ}

/-- The substitution of `N` variables in the expansion of the complete functions. -/
theorem powerSumVariables_completeToPowerSum {L : Type*} [CommRing L] [Algebra ℚ L]
    (H : MvPolynomial ℕ L) :
    powerSumVariables L N (completeToPowerSum L H) = toVariables L N H := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [toVariables, completeToPowerSum, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, toVariables, MvPolynomial.eval₂Hom_X',
      SymmetricFunction.completeHom_eq_completeOfPowerSum]
    simp only [completeToPowerSum, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
    congr 1
    refine (SymmetricFunction.ringHom_completeOfPowerSum (powerSumVariables L N).toRingHom _ _).trans
      (SymmetricFunction.completeOfPowerSum_congr (fun k hk => ?_) _)
    simp [powerSumVariables, Nat.sub_add_cancel hk]

/-- A Schur function in `N` variables against the alternant. -/
theorem toVariables_schur_mul_alternant {L : Type*} [CommRing L] (V : YoungDiagram) :
    toVariables L N (SymmetricFunction.schur L V) * alternantPoly L (fun _ => 0) =
      if V.colLen 0 ≤ N then alternantPoly L fun i : Fin N => V.rowLen i else 0 := by
  split_ifs with h
  · rw [toVariables_schur V h, schurPoly_mul_alternantPoly]
  · rw [JacobiTrudi.map_schur_completeHom_eq_zero (toVariables L N) _
      (fun m => MvPolynomial.eval₂Hom_X' _ _ m) V (not_le.1 h), zero_mul]

/-- Symmetric functions are determined by their substitutions of all numbers of variables. -/
theorem eq_of_powerSumVariables_mul_alternant {L : Type*} [CommRing L] [Algebra ℚ L]
    {G G' : MvPolynomial ℕ L} (h : ∀ N : ℕ,
      powerSumVariables L N G * alternantPoly L (fun _ : Fin N => 0) =
        powerSumVariables L N G' * alternantPoly L (fun _ : Fin N => 0)) : G = G' := by
  obtain ⟨H, rfl⟩ := (completeToPowerSum L).surjective G
  obtain ⟨H', rfl⟩ := (completeToPowerSum L).surjective G'
  congr 1
  refine (SymmetricFunction.schurBasis L).repr.injective (Finsupp.ext fun V => ?_)
  have hc : ∀ P : MvPolynomial ℕ L, ((SymmetricFunction.schurBasis L).repr P).sum
      (fun ν r => r • SymmetricFunction.schur L ν) = P := fun P => by
    simpa [Finsupp.linearCombination_apply] using
      (SymmetricFunction.schurBasis L).linearCombination_repr P
  have h1 := h (V.colLen 0)
  rw [powerSumVariables_completeToPowerSum, powerSumVariables_completeToPowerSum, ← hc H, ← hc H']
    at h1
  rw [← coeff_toVariables_sum_mul_alternantPoly _ V le_rfl, h1,
    coeff_toVariables_sum_mul_alternantPoly _ V le_rfl]

/-- The exponent of `q` at the exponents `e` in the operator in `N` variables, up to `f / 2`. -/
def frameExponent (e : Fin N → ℕ) : F :=
  ∑ i, (((e i : F) ^ 2 - (2 * (N : F) - 1) * (e i : F)) -
    (((betaSeq (fun _ : Fin N => 0) i : ℕ) : F) ^ 2 -
      (2 * (N : F) - 1) * ((betaSeq (fun _ : Fin N => 0) i : ℕ) : F)))

/-- The framing operator in `N` variables against the alternant: a monomial is multiplied by a
power of `q` that is quadratic in its exponents. -/
def frameVariables (f : F) :
    MvPolynomial (Fin N) (LaurentSeries F) →ₗ[LaurentSeries F]
      MvPolynomial (Fin N) (LaurentSeries F) :=
  (MvPolynomial.basisMonomials (Fin N) (LaurentSeries F)).constr (LaurentSeries F) fun e =>
    MvPolynomial.monomial e (halfPow (frameExponent (⇑e) * f))

/-- The value on a monomial. -/
theorem frameVariables_monomial (f : F) (e : Fin N →₀ ℕ) (c : LaurentSeries F) :
    frameVariables f (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e (halfPow (frameExponent (⇑e) * f) * c) := by
  rw [show MvPolynomial.monomial e c = c • MvPolynomial.basisMonomials (Fin N) (LaurentSeries F) e
      by simp [MvPolynomial.smul_monomial],
    map_smul, frameVariables, Module.Basis.constr_basis, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_comm]

omit [Algebra ℚ F] in
/-- The exponent at the exponents of an alternant is `κ`. -/
theorem frameExponent_betaSeq (V : YoungDiagram) (hV : V.colLen 0 ≤ N) :
    (frameExponent (betaSeq fun i : Fin N => V.rowLen i) : F) = (V.kappa : F) := by
  rw [YoungDiagram.kappa, sum_subset (range_mono hV) fun i _ hi => by
      rw [JacobiTrudi.rowLen_eq_zero_of_colLen_le V (by simpa using hi), Nat.cast_zero, zero_mul],
    ← Fin.sum_univ_eq_sum_range fun i => (V.rowLen i : ℤ) * ((V.rowLen i : ℤ) - 2 * i - 1),
    Int.cast_sum, frameExponent]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  simp only [betaSeq, zero_add, Nat.cast_add, Nat.cast_sub (show (i : ℕ) ≤ N - 1 by omega),
    Nat.cast_sub (show 1 ≤ N by omega)]
  push_cast
  ring

/-- An alternant is an eigenvector. -/
theorem frameVariables_alternant (f : F) (b : Fin N → ℕ) :
    frameVariables f (alternantPoly (LaurentSeries F) b) =
      halfPow (frameExponent (betaSeq b) * f) • alternantPoly (LaurentSeries F) b := by
  rw [alternantPoly_eq_sum, map_sum, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.C_mul_monomial, frameVariables_monomial, MvPolynomial.smul_monomial,
    smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm]
  congr 3
  simp only [frameExponent, Function.comp_apply, sum_sub_distrib]
  rw [Equiv.sum_comp σ fun i => ((betaSeq b i : ℕ) : F) ^ 2,
    Equiv.sum_comp σ fun i => (2 * (N : F) - 1) * (betaSeq b i : F)]

/-- The framing operator in `N` variables. -/
theorem powerSumVariables_framing_mul_alternant (f : F) (G : MvPolynomial ℕ (LaurentSeries F)) :
    powerSumVariables (LaurentSeries F) N (framing f G) * alternantPoly _ (fun _ => 0) =
      frameVariables f
        (powerSumVariables (LaurentSeries F) N G * alternantPoly _ fun _ => 0) := by
  obtain ⟨H, rfl⟩ := (completeToPowerSum (LaurentSeries F)).surjective G
  have key : ((LinearMap.mulRight (LaurentSeries F)
        (alternantPoly (LaurentSeries F) fun _ : Fin N => 0)).comp
      ((powerSumVariables (LaurentSeries F) N).toLinearMap.comp ((framing f).comp
        (completeToPowerSum (LaurentSeries F)).toLinearMap))) =
      (frameVariables f).comp ((LinearMap.mulRight (LaurentSeries F)
        (alternantPoly (LaurentSeries F) fun _ : Fin N => 0)).comp
        ((powerSumVariables (LaurentSeries F) N).toLinearMap.comp
          (completeToPowerSum (LaurentSeries F)).toLinearMap)) := by
    refine (SymmetricFunction.schurBasis (LaurentSeries F)).ext fun V => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.toLinearMap_apply, SymmetricFunction.schurBasis_apply]
    rw [completeToPowerSum_schur, framing_schur, map_smul, ← completeToPowerSum_schur,
      smul_mul_assoc, powerSumVariables_completeToPowerSum, toVariables_schur_mul_alternant]
    split_ifs with h
    · rw [frameVariables_alternant, frameExponent_betaSeq V h, halfPow]
      congr 2
      rw [Algebra.smul_def, map_inv₀, map_ofNat]
      ring
    · rw [map_zero, smul_zero]
  exact LinearMap.congr_fun key H

/-- The quadratic exponents turn a power of a variable into a substitution. -/
theorem frameVariables_X_pow_mul (f : F) (i : Fin N) (m : ℕ)
    (H : MvPolynomial (Fin N) (LaurentSeries F)) :
    frameVariables f (MvPolynomial.X i ^ m * H) =
      MvPolynomial.C (halfPow (((m : F) + 1 - 2 * (N : F)) * (f * (m : F)))) *
        (MvPolynomial.X i ^ m * scaleVariable i (halfPow (f * (m : F)) ^ 2) (frameVariables f H)) := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial e c =>
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, frameVariables_monomial,
      frameVariables_monomial, scaleVariable_monomial, MvPolynomial.monomial_mul, one_mul,
      MvPolynomial.C_mul_monomial, ← pow_mul, halfPow_pow, ← mul_assoc, ← mul_assoc,
      ← halfPow_add, ← halfPow_add]
    congr 3
    have hsum : (frameExponent (⇑(Finsupp.single i m + e)) : F) = frameExponent (⇑e) +
        ((m : F) ^ 2 + 2 * (m : F) * (e i : F) - (2 * (N : F) - 1) * (m : F)) := by
      rw [frameExponent, frameExponent, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
        Fintype.sum_eq_single i fun j hj => by simp [hj]]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    rw [hsum]
    push_cast
    ring

/-- The operators on monomials commute. -/
theorem frameVariables_scaleVariable (f : F) (i : Fin N) (t : LaurentSeries F)
    (H : MvPolynomial (Fin N) (LaurentSeries F)) :
    frameVariables f (scaleVariable i t H) = scaleVariable i t (frameVariables f H) := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c =>
    simp only [scaleVariable_monomial, frameVariables_monomial]
    rw [mul_left_comm]

omit [Algebra ℚ F] in
/-- Two substitutions of one variable compose. -/
theorem scaleVariable_scaleVariable (i : Fin N) (t u : LaurentSeries F)
    (H : MvPolynomial (Fin N) (LaurentSeries F)) :
    scaleVariable i t (scaleVariable i u H) = scaleVariable i (t * u) H := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c => simp only [scaleVariable_monomial, mul_pow, mul_assoc]

end Variables

/-- Multiplication by a power sum becomes a vertex operator under the framing. -/
theorem varsigma_mul_framing_X_mul (f : F) {m : ℕ} (hm : 0 < m)
    (G : MvPolynomial ℕ (LaurentSeries F)) :
    MvPolynomial.C (varsigma (f * (m : F))) * framing f (MvPolynomial.X (m - 1) * G) =
      vertexOp (f * (m : F)) (m : ℤ) (framing f G) := by
  refine eq_of_powerSumVariables_mul_alternant fun N => ?_
  rw [map_mul, powerSumVariables_vertexOp_mul_alternant _ hm, mul_assoc,
    powerSumVariables_framing_mul_alternant, powerSumVariables_framing_mul_alternant,
    map_mul (powerSumVariables (LaurentSeries F) N) (MvPolynomial.X (m - 1)),
    show powerSumVariables (LaurentSeries F) N (MvPolynomial.X (m - 1)) =
      ∑ i, MvPolynomial.X i ^ m by simp [powerSumVariables, Nat.sub_add_cancel hm],
    MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, mul_assoc, sum_mul, map_sum, map_mul,
    mul_assoc, mul_sum (a := MvPolynomial.C (halfPow _))]
  exact congrArg _ (sum_congr rfl fun i _ => frameVariables_X_pow_mul f i m _)

/-- The framing of a vertex operator at `1`. -/
theorem varsigma_mul_framing_vertexOp_one (f b : F) {m : ℕ} (hm : 0 < m) :
    MvPolynomial.C (varsigma (b + f * (m : F))) * framing f (vertexOp b (m : ℤ) 1) =
      MvPolynomial.C (varsigma b) * vertexOp (b + f * (m : F)) (m : ℤ) 1 := by
  refine eq_of_powerSumVariables_mul_alternant fun N => ?_
  have hκ : frameExponent (betaSeq fun _ : Fin N => 0) = (0 : F) := by simp [frameExponent]
  rw [map_mul, map_mul, mul_assoc, mul_assoc, powerSumVariables_framing_mul_alternant,
    powerSumVariables_vertexOp_mul_alternant _ hm, powerSumVariables_vertexOp_mul_alternant _ hm,
    MvPolynomial.algHom_C, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_one, one_mul]
  rw [← MvPolynomial.smul_eq_C_mul _ (varsigma b * _), map_smul, map_sum,
    MvPolynomial.smul_eq_C_mul]
  simp only [frameVariables_X_pow_mul, frameVariables_scaleVariable, frameVariables_alternant, hκ,
    zero_mul, halfPow_zero, one_smul, scaleVariable_scaleVariable]
  simp only [mul_sum, map_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_pow, ← halfPow_add, add_comm (f * (m : F)) b,
    show ((m : F) + 1 - 2 * (N : F)) * (b + f * (m : F)) =
      ((m : F) + 1 - 2 * (N : F)) * b + ((m : F) + 1 - 2 * (N : F)) * (f * (m : F)) by ring,
    halfPow_add, halfPow_add]
  simp only [map_mul]
  ring

end Homfly.TorusKnot
