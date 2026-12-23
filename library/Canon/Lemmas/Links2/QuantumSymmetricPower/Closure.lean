/-
The first strand of Jimbo's R-matrix, closed.
-/
import Canon.QuantumGroup.JimboRMatrix

/-!
# Closing a strand of Jimbo's R-matrix

* `sum_close_jimboRMatrix`: the contraction of the first factor of Jimbo's R-matrix with the weights
  `q ^ (2 i + 1 - N)`, for `i = 0, …, N - 1`, is the scalar `q ^ N`.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup TensorProduct

/-- The contraction of the first factor of Jimbo's R-matrix with the weights `q ^ (2 i + 1 - N)` is
the scalar `q ^ N`. -/
theorem sum_close_jimboRMatrix {k : Type*} [Field k] (q : kˣ) (N : ℕ)
    (φ : Module.Dual k (Fin N → k)) :
    ∑ i : Fin N, ((q ^ (2 * (i : ℤ) + 1 - N) : kˣ) : k) • (LinearMap.proj i ∘ₗ
      (TensorProduct.rid k (Fin N → k)).toLinearMap ∘ₗ LinearMap.lTensor _ φ ∘ₗ
        jimboRMatrix q N ∘ₗ TensorProduct.mk k _ _ (Pi.single i 1)) =
      ((q ^ N : kˣ) : k) • φ := by
  refine (Pi.basisFun k (Fin N)).ext fun j => ?_
  have hR : ∀ i : Fin N, jimboRMatrix q N (Pi.single i 1 ⊗ₜ[k] Pi.single j 1) =
      if i = j then (q : k) • (Pi.single i 1 ⊗ₜ[k] Pi.single j 1)
      else Pi.single j 1 ⊗ₜ[k] Pi.single i 1 + if j < i then
        ((q : k) - ((q⁻¹ : kˣ) : k)) • (Pi.single i 1 ⊗ₜ[k] Pi.single j 1) else 0 := fun i => by
    rw [← Pi.basisFun_apply, ← Pi.basisFun_apply, ← Module.Basis.tensorProduct_apply,
      jimboRMatrix, Module.Basis.constr_basis]
    simp only [Module.Basis.tensorProduct_apply]
  have hg : ∀ m : ℕ, ∑ i ∈ Finset.range m, (if i = (j : ℕ) then
      ((q ^ (2 * (i : ℤ) + 2 - N) : kˣ) : k) else if (j : ℕ) < i then
        ((q ^ (2 * (i : ℤ) + 2 - N) : kˣ) : k) - ((q ^ (2 * (i : ℤ) - N) : kˣ) : k) else 0) =
      if (j : ℕ) < m then ((q ^ (2 * (m : ℤ) - N) : kˣ) : k) else 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        show 2 * ((m + 1 : ℕ) : ℤ) - N = 2 * m + 2 - N by push_cast; ring]
      rcases lt_trichotomy m j with h | h | h
      · simp [h.ne, h.not_gt, Nat.not_lt.2 h]
      · simp [h]
      · simp [h, h.ne', Nat.lt_succ_of_lt h]
  have ht : ∀ i : Fin N, ((q ^ (2 * (i : ℤ) + 1 - N) : kˣ) : k) • (LinearMap.proj i ∘ₗ
      (TensorProduct.rid k (Fin N → k)).toLinearMap ∘ₗ LinearMap.lTensor _ φ ∘ₗ
        jimboRMatrix q N ∘ₗ TensorProduct.mk k _ _ (Pi.single i 1)) (Pi.single j 1) =
      (if (i : ℕ) = j then ((q ^ (2 * (i : ℤ) + 2 - N) : kˣ) : k) else if (j : ℕ) < i then
        ((q ^ (2 * (i : ℤ) + 2 - N) : kˣ) : k) - ((q ^ (2 * (i : ℤ) - N) : kˣ) : k) else 0) *
        φ (Pi.single j 1) := fun i => by
    have h2 : (q : k) ^ (2 * (i : ℤ) + 2 - N) = q ^ (2 * (i : ℤ) + 1 - N) * q := by
      rw [← zpow_add_one₀ q.ne_zero]
      congr 1
      ring
    have h0 : (q : k) ^ (2 * (i : ℤ) - N) = q ^ (2 * (i : ℤ) + 1 - N) * (q : k)⁻¹ := by
      rw [← zpow_sub_one₀ q.ne_zero]
      congr 1
      ring
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, hR]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, h.not_gt, Fin.val_ne_of_ne h.ne]
    · simp [h2, mul_assoc]
    · simp [h.ne', h, Fin.val_ne_of_ne h.ne', h2, h0]
      ring
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Pi.basisFun_apply, ht]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range fun i => if i = (j : ℕ) then
    ((q ^ (2 * (i : ℤ) + 2 - N) : kˣ) : k) else if (j : ℕ) < i then
      ((q ^ (2 * (i : ℤ) + 2 - N) : kˣ) : k) - ((q ^ (2 * (i : ℤ) - N) : kˣ) : k) else 0, hg,
    if_pos j.isLt, smul_eq_mul]
  congr 2
  rw [← zpow_natCast]
  congr 1
  ring

end Published2.QuantumSymmetricPower
