import Canon.Lemmas.KashiwaraVergne.AssociatorConjugator

/-!
# A Drinfeld associator at commuting arguments

The logarithm of a Drinfeld associator `Φ(A, B)` is a Lie series without linear term, so it
vanishes when commuting series are substituted for `A` and `B`. Hence `Φ` is trivial on
commuting arguments: this is the degenerate case of an abelian Lie algebra, where the
associator is `1`.

* `KV.IsDrinfeldAssociator.subst_eq_one_of_commute`: `Φ(a, b) = 1` for commuting series `a`, `b`
  without constant term.
-/

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K]

/-- A Drinfeld associator is trivial on commuting arguments: `Φ(a, b) = 1` when the series `a`
and `b`, without constant term, commute. -/
theorem IsDrinfeldAssociator.subst_eq_one_of_commute {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) {Y : Type*} (b : Fin 2 → Ass K Y)
    (hb0 : ∀ x, coeff [] (b x) = 0) (hb : ∀ x x', Commute (b x) (b x')) : subst b Φ = 1 := by
  obtain ⟨h0, hlie⟩ := h.log_mem_lie
  have h2 := log_mem_degreeGE_two h.coeff_letter
  rw [← GradedCompletion.exp_log h0,
    (isFilteredAlgHom_subst b).map_exp (coeff_nil_of_mem_lie hlie),
    subst_eq_zero_of_commute hlie h2 b hb0 hb, GradedCompletion.exp_zero]

end KV
