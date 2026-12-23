/-
Configurations of type A are the standard subsets with Lisca's invariant `-3`.
-/
import Canon.Lemmas.Links3.Proofs.Lisca.Subset

/-!
# Configurations of type A

A configuration of type A consists of a single path of rows with a column that has just one entry.
The configurations of type A are exactly the standard subsets of the diagonal lattice with Lisca's
invariant `I(S) = -3`, up to the order of the rows.

## Main results

* `Published3.Links.LiscaSubset.isTypeA_iff`: the two descriptions agree.
-/

namespace Published3.Links.LiscaSubset

open Finset Knot.SliceRibbon

variable {n : ℕ} {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- A configuration has type A exactly when its rows, in a suitable order, form a standard subset of
the diagonal lattice with Lisca's invariant `I(S) = -3`. -/
theorem isTypeA_iff (h : Lisca.IsConfig v R C) (γ : Fin n ≃ C) :
    Lisca.IsTypeA v R C ↔ ∃ ρ : Fin n ≃ R,
      Published3.Lisca.IsStandardSubset (vectors v ρ γ) ∧
        Published3.Lisca.excess (vectors v ρ γ) = -3 := by
  constructor
  · intro hA
    obtain ⟨Z, hZ⟩ := hA.exists_isStd
    have hn : n = Z.length := by
      rw [← List.toFinset_card_of_nodup hZ.nodup, hZ.rows, h.card_eq, ← Fintype.card_coe,
        ← Fintype.card_congr γ, Fintype.card_fin]
    subst hn
    let ρ : Fin Z.length ≃ R := (hZ.nodup.getEquiv Z).trans
      (Equiv.subtypeEquivRight fun x => by rw [← hZ.rows, List.mem_toFinset])
    have hρ : (List.ofFn fun i => (ρ i : ℕ)) = Z := List.ofFn_get Z
    exact ⟨ρ, (isStd_iff ρ γ h).1 (hρ.symm ▸ hZ),
      (configExcess_eq ρ γ).symm.trans hA.configExcess_eq⟩
  · rintro ⟨ρ, hS, hI⟩
    have hZ := (isStd_iff ρ γ h).2 hS
    rw [← configExcess_eq ρ γ] at hI
    refine (Lisca.isTypeA_of_level_le h hZ.irreducible ?_).2
    rw [Lisca.level, hZ.bridges_eq_empty h (by omega), hI, card_empty]
    rfl

end Published3.Links.LiscaSubset
