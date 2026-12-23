/-
The exchange of the two characters of the torus.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.MacdonaldOperator
import Canon.Lemmas.FurtherTheory.EllipticHall.ModifiedBasis

/-!
# The fixed points under the exchange of the axes

The modified Macdonald functions are eigenfunctions of an operator that is symmetric in `q` and `t`,
and their eigenvalues separate the diagrams, so the function of a diagram for `(q, t)` is that of
the transposed diagram for `(t, q)`.

## Main definitions

* `FurtherTheory.symmetricOperator q t`: the operator in the coordinates of the power sums.

## Main results

* `FurtherTheory.symmetricOperator_modifiedMacdonald`: the eigenvalues.
* `FurtherTheory.isModifiedMacdonald_transpose`: the exchange of `q` and `t`.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial SkeinStructure SkeinStructure.Macdonald SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The substitution `p_n ↦ p_n - (1 - q^(-n)) (1 - t^(-n)) w^n`. -/
def symmetricTranslation (q t : K) : MvPolynomial ℕ K →ₐ[K] Polynomial (MvPolynomial ℕ K) :=
  aeval fun m => Polynomial.C (X m) -
    Polynomial.monomial (m + 1) (C ((1 - q⁻¹ ^ (m + 1)) * (1 - t⁻¹ ^ (m + 1))))

/-- The operator `f ↦ ∑ h_k [w^k] f(p_n - (1 - q^(-n)) (1 - t^(-n)) w^n)` in the coordinates of the
power sums. -/
def symmetricOperator (q t : K) : MvPolynomial ℕ K →ₗ[K] MvPolynomial ℕ K :=
  (Polynomial.lsum fun k => LinearMap.mulLeft K
    (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ K)) k)) ∘ₗ
      (symmetricTranslation q t).toLinearMap

/-- The operator is symmetric in `q` and `t`. -/
theorem symmetricOperator_comm (q t : K) : symmetricOperator q t = symmetricOperator t q := by
  simp only [symmetricOperator, symmetricTranslation, mul_comm (1 - q⁻¹ ^ _)]

/-- Rescaling the power sums takes the Macdonald operator into the symmetric one. -/
theorem scaling_stableOperator (ht : ∀ k : ℕ, 0 < k → 1 - t⁻¹ ^ k ≠ 0) (g : MvPolynomial ℕ K) :
    aeval (fun m => C ((1 - t⁻¹ ^ (m + 1))⁻¹) * (X m : MvPolynomial ℕ K))
        (stableOperator q⁻¹ t g) =
      symmetricOperator q t
        (aeval (fun m => C ((1 - t⁻¹ ^ (m + 1))⁻¹) * (X m : MvPolynomial ℕ K)) g) := by
  set S : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
    aeval fun m => C ((1 - t⁻¹ ^ (m + 1))⁻¹) * (X m : MvPolynomial ℕ K) with hS
  have hSC : ∀ c, S (C c) = C c := fun c => S.commutes c
  have hSX : ∀ m, S (X m) = C ((1 - t⁻¹ ^ (m + 1))⁻¹) * X m := fun m => aeval_X _ _
  have hτ : ∀ g, Polynomial.map (S : MvPolynomial ℕ K →+* _) (translation q⁻¹ g) =
      symmetricTranslation q t (S g) := fun g => by
    have h : (Polynomial.mapAlgHom S).comp (translation q⁻¹) = (symmetricTranslation q t).comp S :=
      MvPolynomial.algHom_ext fun m => by
        have h1 := ht (m + 1) m.succ_pos
        have h2 : symmetricTranslation q t (C ((1 - t⁻¹ ^ (m + 1))⁻¹)) =
          Polynomial.C (C ((1 - t⁻¹ ^ (m + 1))⁻¹)) := (symmetricTranslation q t).commutes _
        have h3 : q⁻¹ ^ (m + 1) - 1 =
            -((1 - t⁻¹ ^ (m + 1))⁻¹ * ((1 - q⁻¹ ^ (m + 1)) * (1 - t⁻¹ ^ (m + 1)))) := by
          rw [mul_comm (1 - q⁻¹ ^ _), inv_mul_cancel_left₀ h1, neg_sub]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hSX, map_mul, h2, symmetricTranslation, aeval_X,
          mul_sub, ← map_mul Polynomial.C, Polynomial.C_mul_monomial, ← map_mul C, translation,
          aeval_X, h3]
        simp only [Polynomial.coe_mapAlgHom, Polynomial.map_add, Polynomial.map_C,
          Polynomial.map_monomial, RingHom.coe_coe, hSX, hSC]
        rw [map_neg, map_neg, ← sub_eq_add_neg]
    exact AlgHom.congr_fun h g
  have ha : ∀ k, S (multiplier t k) =
      completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ K)) k := fun k => by
    rw [multiplier, ← AlgHom.coe_toRingHom, ringHom_completeOfPowerSum]
    refine completeOfPowerSum_congr (fun j hj => ?_) k
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [AlgHom.coe_toRingHom, map_mul, hSC, Nat.add_sub_cancel, hSX, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (ht _ hj), map_one, one_mul]
  set M := max (translation q⁻¹ g).natDegree (symmetricTranslation q t (S g)).natDegree + 1
  rw [stableOperator_eq_sum q⁻¹ t g (M := M) (by omega), map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (Polynomial.sum_over_range' (symmetricTranslation q t (S g)) (fun _ => mul_zero _) M
      (by omega)).symm
  rw [map_mul, ha, ← hτ, Polynomial.coeff_map]
  rfl

/-- The modified Macdonald functions are eigenfunctions of the symmetric operator. -/
theorem symmetricOperator_modifiedMacdonald (hqt : AlgebraicIndependent ℚ ![q, t])
    {μ : YoungDiagram} {H : MvPolynomial ℕ K} (h : IsModifiedMacdonald q t μ H) :
    symmetricOperator q t (powerSumCoords K H) = (1 - (1 - q⁻¹) * (1 - t⁻¹) *
      ∑ b ∈ μ.cells, q⁻¹ ^ b.2 * t⁻¹ ^ b.1) • powerSumCoords K H := by
  obtain ⟨P, hP, rfl⟩ := h
  have e := stableOperator_macdonald (algebraicIndependent_inv_right hqt) hP
  rw [inv_inv] at e
  rw [map_smul, map_smul, powerSumCoords_powerSumScaling,
    ← scaling_stableOperator (one_sub_inv_pow_ne_zero hqt), e, map_smul, smul_comm]

/-- The boxes of a diagram are determined by the sum of their weights. -/
theorem eq_of_sum_weights_eq (hqt : AlgebraicIndependent ℚ ![q, t]) {μ ν : YoungDiagram}
    (h : ∑ b ∈ μ.cells, q⁻¹ ^ b.2 * t⁻¹ ^ b.1 = ∑ b ∈ ν.cells, q⁻¹ ^ b.2 * t⁻¹ ^ b.1) : μ = ν := by
  classical
  have hli := (linearIndependent_zpow_mul_zpow hqt).comp
    (fun b : ℕ × ℕ => (-(b.2 : ℤ), -(b.1 : ℤ))) fun b b' e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext (by simpa using e2) (by simpa using e1)
  have hsum := linearIndependent_iff'.1 hli (μ.cells ∪ ν.cells)
    (fun b => (if b ∈ μ.cells then 1 else 0) - if b ∈ ν.cells then 1 else 0) (by
      simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
      simpa [sub_eq_zero] using h)
  refine YoungDiagram.ext (Finset.ext fun b => ?_)
  by_cases hb : b ∈ μ.cells ∪ ν.cells
  · have e := hsum b hb
    split_ifs at e <;> simp_all
  · simp_all

/-- The boxes of the transposed diagram. -/
theorem cells_transpose (μ : YoungDiagram) :
    μ.transpose.cells = μ.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding :=
  rfl

omit [CharZero K] in
/-- Algebraic independence does not depend on the order. -/
theorem algebraicIndependent_swap [Algebra ℚ K] (h : AlgebraicIndependent ℚ ![q, t]) :
    AlgebraicIndependent ℚ ![t, q] := by
  convert h.comp _ (Equiv.swap (0 : Fin 2) 1).injective using 1
  funext i
  fin_cases i <;> rfl

omit [CharZero K] in
/-- The sum over the fixed points does not depend on the order of the axes. -/
theorem exteriorEulerSeries_transpose (q t : K) (c : YoungDiagram →₀ K) :
    HilbertScheme.exteriorEulerSeries t q (c.mapDomain YoungDiagram.transpose) =
      HilbertScheme.exteriorEulerSeries q t c := by
  rw [HilbertScheme.exteriorEulerSeries, HilbertScheme.exteriorEulerSeries,
    Finsupp.linearCombination_mapDomain]
  congr 2
  funext μ
  rw [Function.comp_apply, cells_transpose, Finset.prod_map]
  exact Finset.prod_congr rfl fun b _ => by simp [mul_comm]

/-- **The exchange of the axes**: the modified Macdonald function of a diagram for `(q, t)` is that
of the transposed diagram for `(t, q)`. -/
theorem isModifiedMacdonald_transpose (hqt : AlgebraicIndependent ℚ ![q, t]) {μ : YoungDiagram}
    {H : MvPolynomial ℕ K} (h : IsModifiedMacdonald q t μ H) :
    IsModifiedMacdonald t q μ.transpose H := by
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  have hqt' := algebraicIndependent_swap hqt
  obtain ⟨B', hB'⟩ := exists_modifiedBasis hqt'
  rw [hB', (hB μ H).1 h]
  set x := B' μ.transpose with hx
  -- the eigenvalues
  set w : YoungDiagram → K := fun ν =>
    1 - (1 - q⁻¹) * (1 - t⁻¹) * ∑ b ∈ ν.cells, q⁻¹ ^ b.2 * t⁻¹ ^ b.1 with hw
  set T : Module.End K (MvPolynomial ℕ K) :=
    (powerSumCoords K).symm.toLinearMap ∘ₗ symmetricOperator q t ∘ₗ (powerSumCoords K).toLinearMap
  have hTB : ∀ ν, T (B ν) = w ν • B ν := fun ν => by
    show (powerSumCoords K).symm (symmetricOperator q t (powerSumCoords K (B ν))) = _
    rw [symmetricOperator_modifiedMacdonald hqt ((hB ν _).2 rfl), map_smul,
      AlgEquiv.symm_apply_apply]
  have hTx : T x = w μ • x := by
    show (powerSumCoords K).symm (symmetricOperator q t (powerSumCoords K x)) = _
    rw [symmetricOperator_comm, symmetricOperator_modifiedMacdonald hqt' ((hB' _ _).2 hx),
      map_smul, AlgEquiv.symm_apply_apply]
    simp only [hw, cells_transpose, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, mul_comm (t⁻¹ ^ _), mul_comm (1 - t⁻¹)]
  have hcoord : ∀ ν, B.coord ν ∘ₗ T = w ν • B.coord ν := fun ν => B.ext fun κ => by
    rw [LinearMap.comp_apply, hTB, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      B.repr_self]
    rcases eq_or_ne κ ν with rfl | hne
    · rfl
    · rw [Finsupp.single_eq_of_ne hne.symm, smul_zero, smul_zero]
  have h1 : (1 - q⁻¹) * (1 - t⁻¹) ≠ 0 := by
    simpa using mul_ne_zero (one_sub_inv_pow_ne_zero hqt' 1 one_pos)
      (one_sub_inv_pow_ne_zero hqt 1 one_pos)
  have hrepr : B.repr x = Finsupp.single μ (B.repr x μ) := Finsupp.ext fun ν => by
    rcases eq_or_ne ν μ with rfl | hne
    · rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hne]
    have e := LinearMap.congr_fun (hcoord ν) x
    rw [LinearMap.comp_apply, hTx, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, smul_eq_mul] at e
    by_contra h0
    refine hne (eq_of_sum_weights_eq hqt (mul_left_cancel₀ h1 ?_))
    exact (sub_right_injective (mul_right_cancel₀ h0 e)).symm
  have hxB : x = B.repr x μ • B μ := by
    conv_lhs => rw [← B.linearCombination_repr x, hrepr, Finsupp.linearCombination_single]
  -- the factor is one
  obtain ⟨σ, hσ⟩ := exists_localisation K
  have e1 := (hσ q t hqt).2 (Finsupp.single μ 1) B fun ν _ => (hB ν _).2 rfl
  have e2 := (hσ t q hqt').2 (Finsupp.single μ.transpose 1) B' fun ν _ => (hB' ν _).2 rfl
  rw [Finsupp.sum_single_index (by simp), one_smul] at e1 e2
  rw [← Finsupp.mapDomain_single, exteriorEulerSeries_transpose, ← e1, ← hx, hxB, map_smul] at e2
  have h0 : (σ (B μ)).coeff 0 = 1 := by
    simp [e1, HilbertScheme.exteriorEulerSeries, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_prod]
  have hc := congrArg (Polynomial.coeff · 0) e2
  simp only [Polynomial.coeff_smul, h0, smul_eq_mul, mul_one] at hc
  rw [hxB, hc, one_smul]

end FurtherTheory

end
