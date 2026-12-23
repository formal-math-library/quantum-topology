/-
The specialisations of the plethysm formula at `v = s ^ (-N)`.
-/
import Canon.Lemmas.Homfly.TorusPlethysm.SlValue
import Canon.Lemmas.RootSystem.TypeAAdams
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.RootSystem.AdamsOperation

/-!
# The plethysm formula at `v = s ^ (-N)`

The coefficients of `ψ_m s_λ` in the Schur functions, kept for the diagrams with at most `N` rows,
expand Adams' operation of the module of `sl_N` of `λ`, and at `w = u ^ N`, `v = u ^ (-m N²)` the
factor of the term of `μ` is a power of `u` times the twist scalar.

## Main results

* `Homfly.TorusPlethysm.isAdamsExpansion_mapDomain_filter`.
* `Homfly.TorusPlethysm.zpow_term_eq_twistScalar`.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open QuantumGroup SymmetricFunction

/-- The diagrams with at most `n + 1` rows of a combination in the Schur functions expand Adams'
operation. -/
theorem isAdamsExpansion_mapDomain_filter {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ N) (c : YoungDiagram →₀ ℤ)
    {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (hψ : IsPowerSumPlethysm m ψ)
    (hc : ψ (schur ℤ lam) = c.sum fun μ a => a • schur ℤ μ) :
    (slDatum N).IsAdamsExpansion m (lam.slWeight N)
      ((c.filter (·.colLen 0 ≤ N)).mapDomain (·.slWeight N)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hw : ∀ μ : YoungDiagram, μ.slWeight (n + 1) =
      CartanDatum.typeAWeight n fun i => (μ.rowLen i : ℤ) :=
    fun μ => slWeight_eq_typeAWeight μ n
  have key := CartanDatum.mapDomain_nsmul_weylCharacter_eq_sum_of_adams_schur (n := n) hm
    (powerSum ℤ) (succ_mul_complete ℤ) ψ (fun k => hψ _ k.succ_pos) hlam c.support c
    (hc.trans (Finsupp.sum.eq_def _ _))
  refine ⟨CartanDatum.isFiniteType_typeA _, fun i => ?_, fun y hy => ?_, ?_⟩
  · rw [hw]
    exact QuantumInvariant.isDominant_typeAWeight_rowLen lam i
  · classical
    obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    rw [hw]
    exact QuantumInvariant.isDominant_typeAWeight_rowLen μ
  · classical
    rw [Finsupp.sum_mapDomain_index (h := fun y (a : ℤ) => a • (slDatum (n + 1)).weylCharacter y)
      (fun _ => zero_zsmul _) fun _ a b => add_zsmul _ a b,
      Finsupp.sum, Finsupp.support_filter]
    refine Eq.trans ?_ (key.trans (Finset.sum_congr rfl fun μ hμ => ?_))
    · rw [hw]
      rfl
    · rw [Finsupp.filter_apply, if_pos (Finset.mem_filter.1 hμ).2, hw]
      rfl

/-- **The factor of a term** at `w = u ^ N`, `v = u ^ (-m N²)`. -/
theorem zpow_term_eq_twistScalar {m N : ℕ} (hN : 0 < N) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    {l : ℕ} (hl : μ.cells.card = m * l) {K : Type*} [Field K] (u : Kˣ) (n : ℤ) :
    (u ^ (-((m : ℤ) * N ^ 2))) ^ (-(n * (l : ℤ))) *
        (u ^ N) ^ (n * (2 * HeckeAlgebraB.ContentRep.contentSum μ)) =
      u ^ (n * (m : ℤ) ^ 2 * (l : ℤ) ^ 2) * (slDatum N).twistScalar u (μ.slWeight N) ^ n := by
  have h := congrArg (fun y : Kˣ => y ^ n) (zpow_twist_eq_twistScalar 1 hN hμ u)
  simp only [pow_one, Nat.cast_one, one_mul, hl, Nat.cast_mul] at h
  rw [mul_zpow, mul_zpow, ← zpow_natCast u N] at h
  rw [← zpow_natCast u N, mul_comm (u ^ (n * (m : ℤ) ^ 2 * (l : ℤ) ^ 2))]
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [← zpow_mul, ← zpow_add]
    congr 1
    ring
  · rw [← zpow_mul u (((m : ℤ) * l) ^ 2) n]
    congr 2
    ring

end Homfly.TorusPlethysm
