import Canon.Lemmas.Links3.Proofs.FusionCategory.LowRankRules
import Canon.Lemmas.LowRank.Signature
import Canon.Published3.FusionRules.PrimeModular

/-!
# The standard fusion rules

In the proofs a fusion rule is standard when it is equivalent to one of twelve rules, which they
write down by formulas. These are the official fusion rules of the prime modular categories of rank
two to five.

## Main result

* `Published3.Links.StandardRule.isStandardRule_iff`
-/

open ModularData

namespace Published3.Links.StandardRule

/-- Equivalent fusion rules may be exchanged. -/
theorem equiv_iff_nonempty_iso {I J K : Type*} {N : I → I → I → ℕ} {M : J → J → J → ℕ}
    {M' : K → K → K → ℕ} (e : J ≃ K) (he : ∀ i j l, M i j l = M' (e i) (e j) (e l)) :
    FusionRuleEquiv N M ↔ Nonempty (FusionRuleIso N M') :=
  ⟨fun h => LowRankRules.fusionRuleEquiv_iff.1 (h.trans ⟨e, he⟩),
    fun h => (LowRankRules.fusionRuleEquiv_iff.2 h).trans (FusionRuleEquiv.symm ⟨e, he⟩)⟩

/-- **The standard fusion rules** are those of the prime modular categories of rank two to five. -/
theorem isStandardRule_iff {I : Type*} (N : I → I → I → ℕ) :
    IsStandardRule N ↔ IsPrimeModularFusionRule N := by
  simp only [IsPrimeModularFusionRule, primeModularFusionRules, List.mem_cons, List.not_mem_nil,
    or_false, or_and_right, exists_or, exists_eq_left]
  exact or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 2)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 2)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 3)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 3)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 4)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (finProdFinEquiv (m := 2) (n := 2)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))
      (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 5)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 5)) (by decide)) <|
    or_congr (equiv_iff_nonempty_iso (Equiv.refl (Fin 5)) (by decide))
      (equiv_iff_nonempty_iso (Equiv.swap 2 4 : Equiv.Perm (Fin 5)) (by decide))

end Published3.Links.StandardRule
