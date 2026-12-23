/-
Adams' expansion of a diagram with too many rows.
-/
import Canon.Lemmas.Homfly.TorusPlethysm.Specialisation

/-!
# The plethysm of a diagram with more than `N` rows

For a diagram `λ` with more than `N` rows the module of `sl_N` of `λ` is zero, and so is Adams'
expansion of it: the coefficients of `ψ_m s_λ` in the Schur functions, kept for the diagrams with
at most `N` rows, sum to zero on every weight of `sl_N`.

## Main results

* `Homfly.TorusPlethysm.mapDomain_filter_eq_zero`.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open QuantumGroup QuantumGroup.CartanDatum JacobiTrudi SymmetricFunction

/-- The diagrams with at most `N` rows in the expansion of `ψ_m s_λ` cancel on the weights of
`sl_N` when `λ` has more than `N` rows. -/
theorem mapDomain_filter_eq_zero {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {lam : YoungDiagram} (hlam : N < lam.colLen 0) (c : YoungDiagram →₀ ℤ)
    {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (hψ : IsPowerSumPlethysm m ψ)
    (hc : ψ (schur ℤ lam) = c.sum fun μ a => a • schur ℤ μ) :
    (c.filter (·.colLen 0 ≤ N)).mapDomain (·.slWeight N) = 0 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := charZero_weightGroupRing (n := n)
  have hw : ∀ μ : YoungDiagram, μ.slWeight (n + 1) =
      typeAWeight n fun i => (μ.rowLen i : ℤ) :=
    fun μ => slWeight_eq_typeAWeight μ n
  let φ : MvPolynomial ℕ ℤ →+* AddMonoidAlgebra ℤ (Fin n → ℤ) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => completeHom (typeAExp n) (j + 1)
  have hφ : ∀ j, φ (MvPolynomial.X j) = completeHom (typeAExp n) (j + 1) := fun j =>
    MvPolynomial.eval₂Hom_X' _ _ j
  have hψφ : ∀ j, (φ.comp ψ) (MvPolynomial.X j) =
      completeHom (fun a => typeAExp n a ^ m) (j + 1) := fun j => by
    rw [RingHom.comp_apply, ← map_adams_eq_completeHom hm (powerSum ℤ) (succ_mul_complete ℤ) ψ
      (fun k => hψ _ k.succ_pos) φ _ hφ (j + 1), complete, if_neg (by omega), if_neg (by omega)]
    simp
  have h0 := map_schur_completeHom_eq_zero (φ.comp ψ) _ hψφ lam hlam
  rw [RingHom.comp_apply, hc, map_finsuppSum] at h0
  simp only [map_zsmul, map_schur_typeAExp φ hφ, smul_ite, smul_zero, ← hw] at h0
  set d : (Fin n → ℤ) →₀ ℤ :=
    (c.filter (·.colLen 0 ≤ n + 1)).mapDomain (·.slWeight (n + 1)) with hd
  have hsum : d.sum (fun y a => a • (typeA n).weylCharacter y) = 0 := by
    rw [hd, Finsupp.sum_mapDomain_index (h := fun y (a : ℤ) => a • (typeA n).weylCharacter y)
      (fun _ => zero_zsmul _) fun _ a b => add_zsmul _ a b,
      Finsupp.sum, Finsupp.support_filter, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) h0
    beta_reduce
    split_ifs with h
    · rw [Finsupp.filter_apply_pos (fun μ => μ.colLen 0 ≤ n + 1) c h]
    · rfl
  show d = 0
  refine Finsupp.ext fun y => ?_
  by_contra hy
  exact hy <| (isFiniteType_typeA n).eq_zero_of_sum_smul_weylCharacter_eq_zero d.support
    (fun z hz => by
      obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
      rw [hw]
      exact QuantumInvariant.isDominant_typeAWeight_rowLen μ)
    d hsum (Finsupp.mem_support_iff.2 hy)

end Homfly.TorusPlethysm
