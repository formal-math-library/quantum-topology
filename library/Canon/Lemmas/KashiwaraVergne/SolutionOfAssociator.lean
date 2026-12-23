import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.KVFirstEquation
import Canon.Lemmas.KashiwaraVergne.PentagonInduction
import Canon.Lemmas.KashiwaraVergne.SolutionOfPentagon
import Canon.Lemmas.KashiwaraVergne.Symmetry

/-!
# The symmetric Kashiwara–Vergne solution of a Drinfeld associator

Let `Φ` be a Drinfeld associator with coefficients in a field of characteristic zero. The
operator `Φ^{1,2,3} = Φ(t^{1,2}, t^{2,3})` is the exponential of a special tangential derivation
`ψ` in three variables that satisfies the inversion and pentagon relations and has
`π(ψ₂) = 1 / 8` (`KV.exists_tder_assocAut`). By Theorem 7.1 of Alekseev and Torossian it is the
pentagon solution `Φ_F` of a tangential automorphism `F = exp u` with `u = r / 2 + ⋯`
(`KV.exists_pentagonSolution_eq`); by their Proposition 7.4 the automorphism `F` solves the
generalized Kashiwara–Vergne problem (`KV.tanExp_apply_add_eq_ch`, `KV.exists_isDufloFunction`),
and by their Proposition 9.2 it is symmetric (`KV.tau_tanExp_eq`). The result is
`KV.exists_solution_of_isDrinfeldAssociator`.
-/

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K]

/-- **The symmetric solution of a Drinfeld associator** (Alekseev–Torossian, proof of
Theorem 9.2). For a Drinfeld associator `Φ` with coefficients in a field of characteristic zero
there are a tangential derivation `u` in two variables and a power series `a` such that
`F = exp u` has the pentagon solution `Φ_F = Φ(t^{1,2}, t^{2,3})`, solves the generalized
Kashiwara–Vergne problem with the Duflo function `a`, and is symmetric: `τ(F) = F`. -/
theorem exists_solution_of_isDrinfeldAssociator (Φ : Ass K (Fin 2))
    (hΦ : IsDrinfeldAssociator Φ) :
    ∃ (u : tder K 2) (a : PowerSeries K),
      pentagonSolution (u : Fin 2 → Ass K (Fin 2)) = assocAut Φ 0 1 2 ∧ IsSolution u ∧
        IsDufloFunction u a ∧
        tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2)) := by
  obtain ⟨ψ, hψ, hΨ, h2, hsp, hj, hπ, hinv, hpent⟩ := exists_tder_assocAut hΦ
  obtain ⟨u, hu, h1, hpu⟩ := exists_pentagonSolution_eq hψ h2 hsp hπ hpent
  have hsp' : pentagonSolution u (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 := by
    rw [hpu]
    exact tanExp_apply_of_tupleDer_eq_zero ψ hsp
  have hkv := tanExp_apply_add_eq_ch hu h1 hsp'
  obtain ⟨a, ha⟩ := exists_isDufloFunction (u := ⟨u, hu⟩) hψ hpu hj hkv
  exact ⟨⟨u, hu⟩, a, hpu.trans hΨ, ⟨hkv, a, ha⟩, ha,
    tau_tanExp_eq hu h1 hψ hpu hsp hinv hkv⟩

end KV
