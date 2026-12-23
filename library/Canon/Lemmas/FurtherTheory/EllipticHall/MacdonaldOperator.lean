/-
The Macdonald functions are eigenfunctions of the Macdonald operator.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.RepresentationExists

/-!
# The Macdonald operator for algebraically independent parameters

Over a field with square roots of the parameters the Macdonald functions are eigenfunctions of the
stable Macdonald operator.  The operator is defined over the smaller field, so the same holds for
all algebraically independent parameters.

## Main results

* `FurtherTheory.stableOperator_macdonald`: the eigenvalue of a Macdonald function.
-/

noncomputable section

namespace FurtherTheory

open DAHA.TypeA MvPolynomial SkeinStructure SkeinStructure.Macdonald SymmetricFunction

open SkeinStructure.Deformation (projection)

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]

/-- The expansion in power sums over a larger field. -/
theorem map_powerSumCoords (f : MvPolynomial ℕ K) :
    MvPolynomial.map (algebraMap K L) (powerSumCoords K f) =
      powerSumCoords L (MvPolynomial.map (algebraMap K L) f) := by
  have h : (MvPolynomial.map (σ := ℕ) (algebraMap K L)).comp
      (powerSumCoords K : MvPolynomial ℕ K →+* MvPolynomial ℕ K) =
      (powerSumCoords L : MvPolynomial ℕ L →+* MvPolynomial ℕ L).comp
        (MvPolynomial.map (algebraMap K L)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun m => ?_
    · have h1 := (powerSumCoords K).commutes c
      have h2 := (powerSumCoords L).commutes (algebraMap K L c)
      simp only [MvPolynomial.algebraMap_eq] at h1 h2
      simp [h1, h2]
    · have h1 : powerSumCoords K (X m) = rationalMap (powerSumEquiv (X m)) := by
        simp [powerSumCoords]
      have h2 : powerSumCoords L (X m) = rationalMap (powerSumEquiv (X m)) := by
        simp [powerSumCoords]
      simp only [RingHom.comp_apply, RingHom.coe_coe, map_X, h1, h2, rationalMap, map_map]
      exact congrArg (fun g => MvPolynomial.map g _) (Subsingleton.elim _ _)
  exact RingHom.congr_fun h f

omit [CharZero K] [CharZero L] in
/-- The translation over a larger field. -/
theorem map_translation (q : K) (g : MvPolynomial ℕ K) :
    Polynomial.map (MvPolynomial.map (algebraMap K L)) (translation q g) =
      translation (algebraMap K L q) (MvPolynomial.map (algebraMap K L) g) := by
  have h : (Polynomial.mapRingHom (MvPolynomial.map (σ := ℕ) (algebraMap K L))).comp
      (translation q : MvPolynomial ℕ K →+* _) =
      (translation (algebraMap K L q) : MvPolynomial ℕ L →+* _).comp
        (MvPolynomial.map (algebraMap K L)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun m => ?_
    · simp
    · simp [translation]
  exact RingHom.congr_fun h g

/-- The Macdonald operator over a larger field. -/
theorem map_stableOperator (q t : K) (g : MvPolynomial ℕ K) :
    MvPolynomial.map (algebraMap K L) (stableOperator q t g) =
      stableOperator (algebraMap K L q) (algebraMap K L t)
        (MvPolynomial.map (algebraMap K L) g) := by
  set M := max (translation q g).natDegree
    (translation (algebraMap K L q) (MvPolynomial.map (algebraMap K L) g)).natDegree + 1
  rw [stableOperator_eq_sum q t g (M := M) (by omega),
    stableOperator_eq_sum _ _ _ (M := M) (by omega), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← map_translation, Polynomial.coeff_map, multiplier, multiplier,
    ringHom_completeOfPowerSum]
  simp

/-- The eigenvalue of the stable operator as a sum over the boxes. -/
theorem stableEigenvalue_eq (q v : Kˣ) (μ : YoungDiagram) :
    stableEigenvalue q v μ.card μ = 1 - (1 - (q : K)⁻¹) * (1 - (v : K) ^ 2) *
      ∑ b ∈ μ.cells, (q : K)⁻¹ ^ b.2 * ((v : K) ^ 2) ^ b.1 := by
  have hlen : μ.colLen 0 ≤ μ.card + 1 := by
    rw [YoungDiagram.colLen_eq_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  have h1 : exponentEigenvalue (n := μ.card) q v (fun j => -(μ.rowLen j : ℤ)) =
      ∑ i ∈ Finset.range (μ.card + 1), (q : K)⁻¹ ^ μ.rowLen i * ((v : K) ^ 2) ^ i := by
    rw [exponentEigenvalue, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zpow_neg, zpow_natCast, zpow_mul, zpow_natCast]
    simp
  rw [stableEigenvalue, h1, YoungDiagram.sum_cells _ hlen]
  have h2 := geom_sum_mul_neg ((v : K) ^ 2) (μ.card + 1)
  have h3 : ∀ i, (q : K)⁻¹ ^ μ.rowLen i =
      1 - (1 - (q : K)⁻¹) * ∑ j ∈ Finset.range (μ.rowLen i), (q : K)⁻¹ ^ j := fun i => by
    rw [mul_comm, geom_sum_mul_neg]
    ring
  simp only [h3, sub_mul, one_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_assoc,
    ← Finset.mul_sum]
  linear_combination h2

/-- Over a field with square roots of the parameters the Macdonald functions are eigenfunctions. -/
theorem stableOperator_macdonald_of_independent {r v : Kˣ}
    (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram} {P : MvPolynomial ℕ K}
    (hP : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ P) :
    stableOperator ((r : K) ^ 2)⁻¹ ((v : K) ^ 2)⁻¹ (powerSumCoords K P) =
      stableEigenvalue (r ^ 2) v μ.card μ • powerSumCoords K P := by
  obtain ⟨F, hFd, hF, he⟩ := exists_macdonaldLift hgen μ
  have hlen : μ.colLen 0 ≤ μ.card + 1 := by
    rw [YoungDiagram.colLen_eq_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  obtain rfl : P = F := sub_eq_zero.1 <| eq_zero_of_projection_eq_zero_of_degree
    ((weightedHomogeneousSubmodule K partWeight μ.card).sub_mem
      (isWeightedHomogeneous_of_isMacdonaldFunction hP) hFd) (Nat.le_succ _) <| by
    rw [map_sub, sub_eq_zero]
    exact (isMacdonaldPolynomial_projection hgen hP hlen).unique hgen (hF _ hlen).1
  exact he

/-- **The Macdonald functions are eigenfunctions** of the Macdonald operator, for all algebraically
independent parameters. -/
theorem stableOperator_macdonald {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t])
    {μ : YoungDiagram} {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t μ P) :
    stableOperator q⁻¹ t⁻¹ (powerSumCoords K P) = (1 - (1 - q⁻¹) * (1 - t) *
      ∑ b ∈ μ.cells, q⁻¹ ^ b.2 * t ^ b.1) • powerSumCoords K P := by
  obtain ⟨f, r, v, hfr, hfv, hr, hv⟩ := exists_sqrt hqt
  have hP' := isMacdonaldFunction_map (L := AlgebraicClosure K) hqt hP
  rw [← hr, ← hv] at hP'
  have h := stableOperator_macdonald_of_independent
    (Macdonald.independentParameters_of_ringHom f hfr hfv) hP'
  refine MvPolynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective ?_
  rw [map_stableOperator, map_powerSumCoords, smul_eq_C_mul, map_mul, map_C, map_powerSumCoords,
    map_inv₀, map_inv₀, ← hr, ← hv, h, stableEigenvalue_eq, smul_eq_C_mul]
  congr 2
  simp [hr, hv]

end FurtherTheory

end
