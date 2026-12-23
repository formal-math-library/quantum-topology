/-
Two gauge fixings for quantum mechanics between two positions.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HarmonicSeries
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.Contractions
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.PhaseFactor

/-!
# Two gauge fixings between two positions

The expectation values are polynomials in the values `∫ v` at the times of the vertices.  Their
derivatives by these values are exact, and so is the difference of the states.

## Main results

* `FurtherTheorems.BVBFVGluing.pderiv_inl_endVertices`: the derivatives.
* `FurtherTheorems.BVBFVGluing.exists_positionState_eq_sub`: the states of two gauge fixings.
-/

open MeasureTheory MvPolynomial

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

section Exact

variable {σ : Type} (x y z : σ)

/-- The polynomial `(i/ħ) (x - y) g + ∂g/∂z`: the derivative by `z` of the product of `g` and
`exp ((i/ħ) z (x - y))`, without the exponential. -/
def exactMap : MvPolynomial σ (LaurentPolynomial ℂ) →ₗ[LaurentPolynomial ℂ]
    MvPolynomial σ (LaurentPolynomial ℂ) :=
  hbarMonomial Complex.I (-1) • LinearMap.mulLeft (LaurentPolynomial ℂ) (X x - X y) +
    (pderiv z).toLinearMap

theorem exactMap_apply (g : MvPolynomial σ (LaurentPolynomial ℂ)) :
    exactMap x y z g = hbarMonomial Complex.I (-1) • ((X x - X y) * g) + pderiv z g :=
  rfl

theorem exactMap_X_mul {t : σ} (h : t ≠ z) (g : MvPolynomial σ (LaurentPolynomial ℂ)) :
    exactMap x y z (X t * g) = X t * exactMap x y z g := by
  rw [exactMap_apply, exactMap_apply, pderiv_mul, pderiv_X_of_ne h, zero_mul, zero_add, mul_add,
    mul_smul_comm, mul_left_comm]

variable {k : ℕ} (w w' : (Fin k →₀ ℕ) → ℂ)

theorem weightMap_exactMap (g : MvPolynomial (Fin k ⊕ σ) (LaurentPolynomial ℂ)) :
    weightMap w (exactMap (Sum.inr x) (Sum.inr y) (Sum.inr z) g) =
      exactMap x y z (weightMap w g) := by
  rw [exactMap_apply, exactMap_apply, map_add, map_smul, weightMap_pderiv, sub_mul, map_sub,
    weightMap_X_mul, weightMap_X_mul, ← sub_mul]

/-- The weights are additive. -/
theorem weightMap_sub (f : MvPolynomial (Fin k ⊕ σ) (LaurentPolynomial ℂ)) :
    weightMap w f - weightMap w' f = weightMap (w - w') f := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [weightMap_monomial, weightMap_monomial, weightMap_monomial, ← map_sub, ← mul_sub]
    simp [hbarMonomial]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg, add_sub_add_comm]

end Exact

variable {κ : Type} [Fintype κ] {k : ℕ}

section Values

variable (f : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ))

/-- The derivative of an expectation value by the variable of a time. -/
theorem pderiv_inl_aeval (l : Fin k) : pderiv (Sum.inl l) (aeval fieldValue f) =
    aeval fieldValue (pderiv (Sum.inl l) f) + ∑ i, (X (Sum.inr (1, i)) - X (Sum.inr (0, i))) *
      aeval fieldValue (pderiv (Sum.inr (l, Sum.inl i)) f) := by
  classical
  rw [pderiv_aeval, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single l (fun l' _ h => by simp [fieldValue, Pi.single_apply, h]) (by simp)]
    simp [fieldValue]
  · rw [Finset.sum_eq_single l (fun l' _ h => ?_) (by simp), Fintype.sum_sum_type]
    · simp [fieldValue, pderiv_mul, Pi.single_apply, mul_comm]
    · rw [Fintype.sum_sum_type]
      simp [fieldValue, pderiv_mul, Pi.single_apply, h]

/-- The derivative of an expectation value by `z⁺`. -/
theorem pderiv_two_aeval (i : κ) : pderiv (Sum.inr (2, i)) (aeval fieldValue f) =
    ∑ m, aeval fieldValue (pderiv (Sum.inr (m, Sum.inr i)) f) := by
  classical
  rw [pderiv_aeval, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_zero fun l _ => by simp [fieldValue, Pi.single_apply], zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun j _ => by
    simp [fieldValue, pderiv_mul, Pi.single_apply], zero_add]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [fieldValue, Pi.single_apply, h]) (by simp)]
  simp [fieldValue]

end Values

/-- The contractions at one time in an expectation value. -/
theorem aeval_vertexContraction (l : Fin k)
    (W : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)) :
    aeval fieldValue (vertexContraction l W) = ∑ i, hbarMonomial Complex.I 1 •
      pderiv (Sum.inr (2, i)) (aeval fieldValue (pderiv (Sum.inr (l, Sum.inl i)) W)) := by
  simp only [vertexContraction, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_two_aeval, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [pderiv_comm]

/-- **The expectation values depend on the gauge fixing through exact terms.** -/
theorem pderiv_inl_endVertices (H : MvPolynomial (κ ⊕ κ) ℂ) (l : Fin k) :
    ∃ G : κ → MvPolynomial (Fin k ⊕ Fin 3 × κ) (LaurentPolynomial ℂ),
      pderiv (Sum.inl l) (endVertices H k) =
        ∑ i, exactMap (Sum.inr (1, i)) (Sum.inr (0, i)) (Sum.inr (2, i)) (G i) := by
  classical
  set F : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ) :=
    ∏ l, rename (fun x => Sum.inr (l, x)) (H.map LaurentPolynomial.C) with hF
  have hF0 : pderiv (Sum.inl l) F = 0 := by
    refine pderiv_eq_zero_of_notMem_vars fun h => ?_
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 (vars_prod _ h)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
    exact Sum.inr_ne_inl hx
  set W := contracted F
  have hW : endVertices H k = aeval fieldValue W := rfl
  let A : κ → MvPolynomial (Fin k ⊕ Fin 3 × κ) (LaurentPolynomial ℂ) := fun i =>
    aeval fieldValue (pderiv (Sum.inr (l, Sum.inl i)) W)
  refine ⟨fun i => -(hbarMonomial Complex.I 1 • A i), ?_⟩
  have hI : hbarMonomial Complex.I (-1) * hbarMonomial Complex.I 1 = -1 := by
    rw [hbarMonomial_mul, Complex.I_mul_I]
    simp [hbarMonomial]
  have hA : ∀ i, exactMap (Sum.inr (1, i)) (Sum.inr (0, i)) (Sum.inr (2, i))
      (-(hbarMonomial Complex.I 1 • A i)) = (X (Sum.inr (1, i)) - X (Sum.inr (0, i))) * A i -
        hbarMonomial Complex.I 1 • pderiv (Sum.inr (2, i)) (A i) := fun i => by
    rw [map_neg, map_smul, exactMap_apply, smul_add, smul_smul, mul_comm (hbarMonomial _ 1), hI,
      neg_smul, one_smul, neg_add, neg_neg]
    exact (sub_eq_add_neg _ _).symm
  rw [hW, pderiv_inl_aeval, pderiv_inl_contracted F l hF0, map_neg, aeval_vertexContraction,
    Finset.sum_congr rfl fun i _ => hA i, Finset.sum_sub_distrib, neg_add_eq_sub]

/-- **The integrals over the times differ by exact terms.** -/
theorem exists_timeIntegral_sub (H : MvPolynomial (κ ⊕ κ) ℂ) (v v' : ℝ → ℝ) (t₁ t₂ : ℝ) (k : ℕ) :
    ∃ g : κ → MvPolynomial (Fin 3 × κ) (LaurentPolynomial ℂ),
      timeIntegral v' t₁ t₂ k (endVertices H k) - timeIntegral v t₁ t₂ k (endVertices H k) =
        ∑ i, exactMap (1, i) (0, i) (2, i) (g i) := by
  choose G hG using fun l : Fin k => pderiv_inl_endVertices H l
  let w : (ℝ → ℝ) → (Fin k →₀ ℕ) → ℂ := fun v a =>
    ((∫ s in {s : Fin k → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂},
      ∏ l, (∫ u in t₁..s l, v u) ^ a l : ℝ) : ℂ)
  have h0 : (w v' - w v) 0 = 0 := by simp [w]
  have hw : ∀ v, timeIntegral v t₁ t₂ k (endVertices H k) = weightMap (w v) (endVertices H k) :=
    fun _ => rfl
  have e : ∑ l, X (Sum.inl l) * pderiv (Sum.inl l) (endVertices H k) = ∑ i,
      exactMap (Sum.inr (1, i)) (Sum.inr (0, i)) (Sum.inr (2, i)) (∑ l, X (Sum.inl l) * G l i) := by
    rw [Finset.sum_congr rfl fun l _ => by rw [hG l, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => (exactMap_X_mul _ _ _ Sum.inl_ne_inr _).symm
  refine ⟨fun i => weightMap (fun a => (w v' - w v) a / (a.degree : ℂ))
    (∑ l, X (Sum.inl l) * G l i), ?_⟩
  rw [hw, hw, weightMap_sub, weightMap_eq_of_zero _ h0, e, map_sum]
  exact Finset.sum_congr rfl fun i _ => weightMap_exactMap _ _ _ _ _

/-- The derivative of the phase by `z⁺`. -/
theorem pderiv_positionPhase (i : κ) :
    MvPowerSeries.pderiv _ (2, i) (positionPhase κ) = positionPhase κ *
      (hbarMonomial Complex.I (-1) • (MvPowerSeries.X (1, i) - MvPowerSeries.X (0, i))) := by
  classical
  rw [positionPhase, ComplementaryLemmas.pderiv_subst (by simp)]
  have hexp : PowerSeries.derivative (LaurentPolynomial ℂ) (PowerSeries.exp (LaurentPolynomial ℂ)) =
      PowerSeries.exp (LaurentPolynomial ℂ) := PowerSeries.derivative_exp _
  rw [hexp]
  congr 1
  rw [Derivation.map_smul, map_sum, Finset.sum_eq_single i]
  · rw [Derivation.leibniz, map_sub]
    simp [MvPowerSeries.pderiv_X, Pi.single_apply]
  · intro j _ h
    rw [Derivation.leibniz, map_sub]
    simp [MvPowerSeries.pderiv_X, Pi.single_apply, h]
  · simp

theorem toMvPowerSeries_sub {σ : Type} (f g : MvPolynomial σ (LaurentPolynomial ℂ)) :
    toMvPowerSeries (f - g) = toMvPowerSeries f - toMvPowerSeries g :=
  map_sub (coeToMvPowerSeries.ringHom (σ := σ) (R := LaurentPolynomial ℂ)) f g

theorem toMvPowerSeries_sum {σ ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ (LaurentPolynomial ℂ)) :
    toMvPowerSeries (∑ i ∈ s, f i) = ∑ i ∈ s, toMvPowerSeries (f i) :=
  map_sum (coeToMvPowerSeries.ringHom (σ := σ) (R := LaurentPolynomial ℂ)) f s

/-- The phase times an exact term is a derivative. -/
theorem pderiv_positionPhase_mul (i : κ) (g : MvPolynomial (Fin 3 × κ) (LaurentPolynomial ℂ)) :
    MvPowerSeries.pderiv _ (2, i) (positionPhase κ * toMvPowerSeries g) =
      positionPhase κ * toMvPowerSeries (exactMap (1, i) (0, i) (2, i) g) := by
  rw [Derivation.leibniz, pderiv_positionPhase, smul_eq_mul, smul_eq_mul, exactMap_apply,
    MvPolynomial.coe_add, MvPolynomial.coe_smul, MvPolynomial.coe_mul, toMvPowerSeries_sub,
    MvPolynomial.coe_X, MvPolynomial.coe_X, MvPowerSeries.pderiv_coe, mul_add, add_comm,
    mul_left_comm, ← smul_mul_assoc, mul_comm (toMvPowerSeries g)]

/-- A scalar times a polynomial, times the phase. -/
theorem coeff_positionPhase_mul_smul (a : Fin 3 × κ →₀ ℕ) (r : LaurentPolynomial ℂ)
    (f : MvPolynomial (Fin 3 × κ) (LaurentPolynomial ℂ)) :
    MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries (r • f)) =
      r * MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries f) := by
  rw [MvPolynomial.coe_smul, mul_smul_comm, map_smul, smul_eq_mul]

/-- The coefficients of the two states. -/
theorem exists_coeff_eq_sub (H : MvPolynomial (κ ⊕ κ) ℂ) (v v' : ℝ → ℝ) (t₁ t₂ : ℝ) (k : ℕ) :
    ∃ g : κ → MvPolynomial (Fin 3 × κ) (LaurentPolynomial ℂ), ∀ a,
      MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries (hbarMonomial (Complex.I ^ k) (-k) •
          timeIntegral v' t₁ t₂ k (endVertices H k))) =
        MvPowerSeries.coeff a (positionPhase κ *
          toMvPowerSeries (hbarMonomial (Complex.I ^ k) (-k) •
            timeIntegral v t₁ t₂ k (endVertices H k))) - hbarMonomial 1 2 *
            ∑ i, MvPowerSeries.coeff a (MvPowerSeries.pderiv _ (2, i)
              (positionPhase κ * toMvPowerSeries (g i))) := by
  obtain ⟨g, hg⟩ := exists_timeIntegral_sub H v v' t₁ t₂ k
  generalize timeIntegral v' t₁ t₂ k (endVertices H k) = A' at hg ⊢
  generalize timeIntegral v t₁ t₂ k (endVertices H k) = A at hg ⊢
  set c := -hbarMonomial (Complex.I ^ k) (-k - 2)
  have hc : hbarMonomial 1 2 * c = -hbarMonomial (Complex.I ^ k) (-k) := by
    rw [mul_neg, hbarMonomial_mul, one_mul, add_sub_cancel]
  refine ⟨fun i => c • g i, fun a => ?_⟩
  have h1 : ∑ i, MvPowerSeries.coeff a (MvPowerSeries.pderiv _ (2, i)
      (positionPhase κ * toMvPowerSeries (c • g i))) =
        c * MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries (A' - A)) := by
    rw [hg, toMvPowerSeries_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pderiv_positionPhase_mul, map_smul, coeff_positionPhase_mul_smul]
  rw [h1, ← mul_assoc, hc, coeff_positionPhase_mul_smul, coeff_positionPhase_mul_smul,
    toMvPowerSeries_sub, mul_sub, map_sub]
  ring

/-- A derivative and the coefficient of a power of the vertex variable. -/
theorem coeff_coeff_pderiv {σ : Type} (x : σ) (φ : MvPowerSeries σ StateRing)
    (ψ : MvPowerSeries σ (LaurentPolynomial ℂ)) (k : ℕ)
    (h : ∀ a, PowerSeries.coeff k (MvPowerSeries.coeff a φ) = MvPowerSeries.coeff a ψ)
    (a : σ →₀ ℕ) : PowerSeries.coeff k (MvPowerSeries.coeff a (MvPowerSeries.pderiv _ x φ)) =
      MvPowerSeries.coeff a (MvPowerSeries.pderiv _ x ψ) := by
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, ← h,
    show ((a x : ℕ) : StateRing) + 1 = PowerSeries.C ((a x : LaurentPolynomial ℂ) + 1) by simp,
    PowerSeries.coeff_mul_C]

/-- **Another gauge fixing changes the state by a coboundary.** -/
theorem exists_positionState_eq_sub (H : MvPolynomial (κ ⊕ κ) ℂ) (v v' : ℝ → ℝ) (t₁ t₂ : ℝ) :
    ∃ φ : κ → MvPowerSeries (Fin 3 × κ) StateRing, (∀ i, IsPositionFunction (φ i)) ∧
      positionState H v' t₁ t₂ = positionState H v t₁ t₂ -
        PowerSeries.C (hbarMonomial 1 2) • ∑ i, MvPowerSeries.pderiv _ (2, i) (φ i) := by
  choose g hg using fun k => exists_coeff_eq_sub H v v' t₁ t₂ k
  let φ : κ → MvPowerSeries (Fin 3 × κ) StateRing := fun i a => PowerSeries.mk fun k =>
    MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries (g k i))
  have hφ : ∀ i k a, PowerSeries.coeff k (MvPowerSeries.coeff a (φ i)) =
      MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries (g k i)) := fun i k a => by
    rw [MvPowerSeries.coeff_apply, PowerSeries.coeff_mk]
  refine ⟨φ, fun i k => ⟨_, hφ i k⟩, MvPowerSeries.ext fun a => PowerSeries.ext fun k => ?_⟩
  have hs : ∀ v, PowerSeries.coeff k (MvPowerSeries.coeff a (positionState H v t₁ t₂)) =
      MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries (hbarMonomial (Complex.I ^ k) (-k) •
        timeIntegral v t₁ t₂ k (endVertices H k))) := fun v => by
    rw [MvPowerSeries.coeff_apply, positionState, PowerSeries.coeff_mk]
  rw [map_sub, map_sub, hs, hs, hg k a, map_smul, smul_eq_mul, PowerSeries.coeff_C_mul, map_sum,
    map_sum]
  exact congrArg (fun s => _ - hbarMonomial 1 2 * s) (Finset.sum_congr rfl fun i _ =>
    (coeff_coeff_pderiv _ _ _ k (hφ i k) a).symm)

end FurtherTheorems.BVBFVGluing
