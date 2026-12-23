import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.Descent
import Canon.Lemmas.KashiwaraVergne.SolutionOfAssociator
import Canon.Lemmas.KZAssociator.Drinfeld

/-!
# Solutions of the generalized Kashiwara–Vergne problem exist

Over every field of characteristic zero there is a tangential automorphism that solves the
generalized Kashiwara–Vergne problem and is fixed by the involution `τ`
(`KV.exists_isSolution_tau`): the Knizhnik–Zamolodchikov associator gives one over the complex
numbers, which descends to the rationals and extends from there.
-/

namespace KV

/-- Over every field `K` of characteristic zero there is a tangential derivation `u` in two
variables such that `exp u` solves the generalized Kashiwara–Vergne problem and is fixed by the
involution `τ`. -/
theorem exists_isSolution_tau (K : Type*) [Field K] [CharZero K] :
    ∃ u : tder K 2, IsSolution u ∧
      tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2)) := by
  have hμ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hΦ := isDrinfeldAssociator_subst_swap_smul hμ Associator.isDrinfeldAssociator_phi
  obtain ⟨w, -, -, hs, -, ht⟩ := exists_solution_of_isDrinfeldAssociator _ hΦ
  exact exists_symmetric_solution_of_complex ⟨w, hs, ht⟩ K

end KV
