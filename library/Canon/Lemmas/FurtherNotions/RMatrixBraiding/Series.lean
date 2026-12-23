import Canon.Lemmas.QuantumGroup.BraidSum
import Canon.Lemmas.QuantumGroup.LegRMatrix
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Intertwining
import Canon.Lemmas.QuantumGroup.RestrictedQuasiR

/-!
# The series of the R-matrix of quantum `sl₂`

Let `v` be a unit of a field that is not a root of unity. The R-matrix of quantum `sl₂` at the
parameter `v` is its Cartan part times the series
`∑ v ^ (n (n - 1) / 2) (v - v⁻¹) ^ n / [n]_v! E ^ n ⊗ F ^ n`. This file forms the series for the
generators `E_i`, `F_i` of a quantum group acting through two commuting actions, the legs, and
proves that with the Cartan part it carries the coproduct of `E_i`, `F_i` and `K_μ` to the opposite
coproduct, when a power of `E_i` on the first leg is zero.

## Main definitions

* `FurtherNotions.RMatrixBraiding.legSeries ψ₁ ψ₂ i N`: the first `N` terms of the series on two legs.

## Main results

* `FurtherNotions.RMatrixBraiding.mul_legSeries_mul_E`,
  `FurtherNotions.RMatrixBraiding.mul_legSeries_mul_F`,
  `FurtherNotions.RMatrixBraiding.mul_legSeries_mul_K`: the R-matrix and the two coproducts.
-/

open scoped TensorProduct

open Crystal QuantumGroup

namespace FurtherNotions.RMatrixBraiding

variable {k : Type*} [Field k] {v : kˣ}

/-- The coefficient `v ^ (n (n - 1) / 2) (v - v⁻¹) ^ n / [n]_v!` of `E ^ n ⊗ F ^ n`. -/
theorem thetaCoeff_eq (v : kˣ) (n : ℕ) :
    thetaCoeff v n =
      (v : k) ^ (n * (n - 1) / 2) * ((v : k) - (v⁻¹ : kˣ)) ^ n / qFactorial v n := by
  rw [thetaCoeff, Nat.choose_two_right, Units.val_pow_eq_pow_val, div_eq_mul_inv]

/-- The recursion for the coefficients. -/
theorem thetaCoeff_succ_mul (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    thetaCoeff v (n + 1) * (((v : k) - (v⁻¹ : kˣ))⁻¹ * qInt v ((n : ℤ) + 1)) =
      (v : k) ^ n * thetaCoeff v n := by
  have h : (v : k) - (v⁻¹ : kˣ) ≠ 0 := fun h => hv 2 two_ne_zero (by
    rw [pow_two]
    nth_rewrite 2 [Units.ext (sub_eq_zero.1 h)]
    exact mul_inv_cancel v)
  rw [mul_left_comm, thetaCoeff_succ (Uq.zpow_ne_one_of_pow_ne_one hv), zpow_natCast,
    Units.val_pow_eq_pow_val]
  field_simp

variable {T : Type*} [Ring T] [Algebra k T]

/-- Let `a` commute with the generators `E`, `F`, `K` of a quantum `sl₂` and let `a ^ N` kill the
commutator of `E` and `F ^ N`. The sum of the elements `c_n a ^ n F ^ n` over `n < N`, where the
coefficients satisfy the recursion of the R-matrix, carries `a K + E` to `a K⁻¹ + E`. -/
theorem sum_smul_mul_add {d : k} {a E F K K' : T} (h : Sl2RMatrix.Rel v d E F K K')
    (hE : Commute a E) (hF : Commute a F) (hK' : Commute a K') {c : ℕ → k}
    (hc : ∀ m : ℕ, c (m + 1) * (d * qInt v ((m : ℤ) + 1)) = (v : k) ^ m * c m) {N : ℕ}
    (hN : a ^ N * (E * F ^ N - F ^ N * E) = 0) :
    (∑ m ∈ Finset.range N, c m • (a ^ m * F ^ m)) * (a * K + E) =
      (a * K' + E) * ∑ m ∈ Finset.range N, c m • (a ^ m * F ^ m) := by
  let X : ℕ → T := fun m => c m • (a ^ m * (E * F ^ m - F ^ m * E))
  have hX : ∀ m, X (m + 1) = c m • (a ^ (m + 1) * (F ^ m * K - K' * F ^ m)) := by
    intro m
    have h1 : (v : k) ^ m * ((v⁻¹ : kˣ) : k) ^ m = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    simp only [X]
    rw [h.E_mul_F_pow_succ m, h.Kinv_mul_F_pow, mul_smul_comm, smul_smul, hc, mul_sub, mul_sub,
      mul_smul_comm, mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    linear_combination (norm := module) (c m * h1) • (a ^ (m + 1) * (F ^ m * K))
  rw [← sub_eq_zero, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ m, c m • (a ^ m * F ^ m) * (a * K + E) - (a * K' + E) * c m • (a ^ m * F ^ m) =
      X (m + 1) - X m := by
    intro m
    have h1 : F ^ m * a = a * F ^ m := (hF.pow_right m).eq.symm
    have h2 : E * a ^ m = a ^ m * E := (hE.pow_left m).eq.symm
    have h3 : a * (K' * a ^ m) = a ^ (m + 1) * K' := by
      rw [(hK'.pow_left m).eq.symm, ← mul_assoc, ← pow_succ']
    rw [hX, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub]
    congr 1
    calc a ^ m * F ^ m * (a * K + E) - (a * K' + E) * (a ^ m * F ^ m)
        = a ^ m * (F ^ m * a) * K + a ^ m * F ^ m * E - a * (K' * a ^ m) * F ^ m -
            E * a ^ m * F ^ m := by noncomm_ring
      _ = _ := by
          rw [h1, h2, h3, pow_succ]
          noncomm_ring
  rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_range_sub]
  simp [X, hN]

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- The first `N` terms of the series
`∑ q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! E_i ^ n ⊗ F_i ^ n` of an index `i`, where
the first factor acts through `ψ₁` and the second one through `ψ₂`. -/
noncomputable def legSeries (ψ₁ ψ₂ : Uq k q R →ₐ[k] T) (i : I) (N : ℕ) : T :=
  ∑ n ∈ Finset.range N, thetaCoeff (q ^ C.d i) n • (ψ₁ (Uq.E k q R i) ^ n * ψ₂ (Uq.F k q R i) ^ n)

section legs

variable {ψ₁ ψ₂ : Uq k q R →ₐ[k] T} (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {D : T} (hD : Uq.IsLegDiagonal ψ₁ ψ₂ D) {i : I} {N : ℕ}
  (hN : ψ₁ (Uq.E k q R i) ^ N = 0)

include hq hD hN

/-- The R-matrix of an index carries the coproduct of `E_i` to the opposite one. -/
theorem mul_legSeries_mul_E :
    D * legSeries ψ₁ ψ₂ i N *
        Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm (Uq.comul k q R (Uq.E k q R i)) =
      Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm
          (TensorProduct.comm k (Uq k q R) (Uq k q R) (Uq.comul k q R (Uq.E k q R i))) *
        (D * legSeries ψ₁ ψ₂ i N) := by
  have hK : ψ₂ (Uq.K k q R (R.root i)) * ψ₂ (Uq.K k q R (-R.root i)) = 1 := by
    rw [← map_mul, Uq.K_mul_K_neg, map_one]
  have h := sum_smul_mul_add ((Uq.rel_root k q R i).map ψ₂) (hcomm (Uq.E k q R i) _) (hcomm _ _)
    (hcomm _ _) (thetaCoeff_succ_mul (Uq.pow_ne_one_of_not_root hq i)) (by rw [hN, zero_mul])
  have h1 : Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm (Uq.comul k q R (Uq.E k q R i)) =
      ψ₁ (Uq.E k q R i) * ψ₂ (Uq.K k q R (R.root i)) + ψ₂ (Uq.E k q R i) := by simp
  have h2 : Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm
      (TensorProduct.comm k (Uq k q R) (Uq k q R) (Uq.comul k q R (Uq.E k q R i))) =
      ψ₁ (Uq.E k q R i) + ψ₁ (Uq.K k q R (R.root i)) * ψ₂ (Uq.E k q R i) := by simp [add_comm]
  rw [h1, h2, mul_assoc, legSeries, h, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_add, ← mul_assoc, hD.mul_fst_E, mul_assoc, (hD.commute_snd_K _).eq, ← mul_assoc,
    mul_assoc _ _ (ψ₂ _), hK, mul_one, hD.mul_snd_E, add_mul]

/-- The R-matrix of an index carries the coproduct of `F_i` to the opposite one. -/
theorem mul_legSeries_mul_F :
    D * legSeries ψ₁ ψ₂ i N *
        Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm (Uq.comul k q R (Uq.F k q R i)) =
      Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm
          (TensorProduct.comm k (Uq k q R) (Uq k q R) (Uq.comul k q R (Uq.F k q R i))) *
        (D * legSeries ψ₁ ψ₂ i N) := by
  have hcomm' := fun x y => (hcomm x y).symm
  have hK : ψ₁ (Uq.K k q R (-R.root i)) * ψ₁ (Uq.K k q R (R.root i)) = 1 := by
    rw [← map_mul, Uq.K_neg_mul_K, map_one]
  have h := sum_smul_mul_add ((Uq.rel_root k q R i).map ψ₁).swap (hcomm' _ (Uq.F k q R i))
    (hcomm' _ _) (hcomm' _ _) (thetaCoeff_succ_mul (Uq.pow_ne_one_of_not_root hq i))
    (N := N) (by rw [hN, mul_zero, zero_mul, sub_zero, mul_zero])
  have h1 : Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm (Uq.comul k q R (Uq.F k q R i)) =
      ψ₂ (Uq.F k q R i) * ψ₁ (Uq.K k q R (-R.root i)) + ψ₁ (Uq.F k q R i) := by
    simp [add_comm, (hcomm' _ _).eq]
  have h2 : Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm
      (TensorProduct.comm k (Uq k q R) (Uq k q R) (Uq.comul k q R (Uq.F k q R i))) =
      ψ₂ (Uq.F k q R i) + ψ₁ (Uq.F k q R i) * ψ₂ (Uq.K k q R (-R.root i)) := by simp
  have h3 : legSeries ψ₁ ψ₂ i N = ∑ m ∈ Finset.range N,
      thetaCoeff (q ^ C.d i) m • (ψ₂ (Uq.F k q R i) ^ m * ψ₁ (Uq.E k q R i) ^ m) :=
    Finset.sum_congr rfl fun m _ => by rw [((hcomm _ _).pow_pow m m).eq]
  rw [h1, h2, mul_assoc, h3, h, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_add, ← mul_assoc, hD.mul_snd_F, mul_assoc, (hD.commute_fst_K _).eq, ← mul_assoc,
    mul_assoc _ _ (ψ₁ _), (hcomm' _ _).eq, ← mul_assoc, hK, one_mul, hD.mul_fst_F, add_mul]

omit hq hN in
/-- The R-matrix of an index carries the coproduct of `K_μ` to the opposite one. -/
theorem mul_legSeries_mul_K (μ : Λ) :
    D * legSeries ψ₁ ψ₂ i N *
        Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm (Uq.comul k q R (Uq.K k q R μ)) =
      Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm
          (TensorProduct.comm k (Uq k q R) (Uq k q R) (Uq.comul k q R (Uq.K k q R μ))) *
        (D * legSeries ψ₁ ψ₂ i N) := by
  have h1 : Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm (Uq.comul k q R (Uq.K k q R μ)) =
      ψ₁ (Uq.K k q R μ) * ψ₂ (Uq.K k q R μ) := by simp
  have h2 : Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm
      (TensorProduct.comm k (Uq k q R) (Uq k q R) (Uq.comul k q R (Uq.K k q R μ))) =
      ψ₁ (Uq.K k q R μ) * ψ₂ (Uq.K k q R μ) := by simp
  have hS : Commute (ψ₁ (Uq.E k q R i) * ψ₂ (Uq.F k q R i))
      (ψ₁ (Uq.K k q R μ) * ψ₂ (Uq.K k q R μ)) := by
    have e1 : ψ₁ (Uq.K k q R μ) * ψ₁ (Uq.E k q R i) =
        ((q ^ R.pairing i μ : kˣ) : k) • (ψ₁ (Uq.E k q R i) * ψ₁ (Uq.K k q R μ)) := by
      rw [← map_mul, Uq.K_mul_E, map_smul, map_mul]
    have e2 : ψ₂ (Uq.K k q R μ) * ψ₂ (Uq.F k q R i) =
        ((q ^ (-R.pairing i μ) : kˣ) : k) • (ψ₂ (Uq.F k q R i) * ψ₂ (Uq.K k q R μ)) := by
      rw [← map_mul, Uq.K_mul_F, map_smul, map_mul]
    refine Eq.symm ?_
    rw [(hcomm _ _).symm.mul_mul_mul_comm, e1, e2, smul_mul_smul_comm, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul, (hcomm _ _).mul_mul_mul_comm]
  rw [h1, h2]
  refine ((hD.commute_fst_K μ).mul_right (hD.commute_snd_K μ)).mul_left
    (Commute.sum_left _ _ _ fun m _ => Commute.smul_left ?_ _)
  rw [← (hcomm _ _).mul_pow]
  exact hS.pow_left m

end legs

end FurtherNotions.RMatrixBraiding
