import Canon.Lemmas.Braid.WordAlgorithmTables
import Canon.Published.Garside.GreedyProduct

/-!
# The greedy step on permutations

In the monoid of positive braids, and in every Garside system, the left divisors of the Garside
element `Δ` are the permutation braids: there is one for each permutation. The greedy step of
Thurston's algorithm turns a pair of left divisors of `Δ` into another one. The proof that the
algorithm is correct works with a step on pairs of permutations. It is the greedy step on the pairs
of their permutation braids.

## Main results

* `Published.Links.GreedyStep.isGreedyStep_permBraid_iff`: the outcome of the greedy step on two
  permutation braids.
* `Published.Links.GreedyStep.permStep_eq_iff`: the step on permutations is the greedy step.
-/

open Braid.WordAlgorithm Garside.Perm

namespace Published.Links.GreedyStep

variable {m : ℕ} {M : Type*} [Monoid M] {σ : Fin m → M} {len : M → ℕ}
  {ρ : M →* Equiv.Perm (Fin (m + 1))}

/-- In a Garside system the greedy step `Published.Garside.IsGreedyStep` turns the pair of the
permutation braids of `γ` and `π` into the pair of the permutation braids of the two permutations
that `Braid.WordAlgorithm.permStep` assigns to `γ` and `π`, and into no other pair. -/
theorem isGreedyStep_permBraid_iff (h : GarsideSystem σ len ρ) (γ π : Equiv.Perm (Fin (m + 1)))
    {a b : M} :
    Garside.IsGreedyStep (fundamental σ) (permBraid σ γ) (permBraid σ π) a b ↔
      a = permBraid σ (permStep γ π).1 ∧ b = permBraid σ (permStep γ π).2 := by
  obtain ⟨s, hs, hstep⟩ := isPairStep_permStep γ π
  rw [hstep]
  have hγ : permBraid σ (γ * s) = permBraid σ γ * permBraid σ s :=
    permBraid_mul h.toBraidRel hs.1.invCount_mul
  have hπ : permBraid σ π = permBraid σ s * permBraid σ (s⁻¹ * π) :=
    h.cancel (permBraid σ γ) _ _ (by
      rw [← hs.1.permBraid_mul h.toBraidRel, hγ, mul_assoc])
  have hgcd := h.isGcd_permBraid_mul hs
  rw [hγ] at hgcd
  have hmax : ∀ t, t ∣ permBraid σ π → permBraid σ γ * t ∣ fundamental σ → t ∣ permBraid σ s :=
    fun t ht hd => h.dvd_of_mul_dvd_mul (hgcd.2.2 _ (mul_dvd_mul_left _ ht) hd)
  constructor
  · rintro ⟨t, rfl, hb, hd, ht⟩
    obtain rfl : t = permBraid σ s := h.dvd_antisymm (hmax t (Dvd.intro _ hb.symm) hd)
      (ht _ (Dvd.intro _ hπ.symm) hgcd.2.1)
    exact ⟨hγ.symm, h.cancel _ _ _ (hb.symm.trans hπ)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨permBraid σ s, hγ, hπ, hgcd.2.1, hmax⟩

/-- **The step on permutations is the greedy step.** In a Garside system, such as the monoid of
positive braids on `m + 1` strands, `Braid.WordAlgorithm.permStep` assigns to two permutations the
pair `p` exactly when the greedy step `Published.Garside.IsGreedyStep` turns the pair of their
permutation braids into that of the two entries of `p`. -/
theorem permStep_eq_iff (h : GarsideSystem σ len ρ) (γ π : Equiv.Perm (Fin (m + 1)))
    (p : Equiv.Perm (Fin (m + 1)) × Equiv.Perm (Fin (m + 1))) :
    permStep γ π = p ↔ Garside.IsGreedyStep (fundamental σ) (permBraid σ γ) (permBraid σ π)
      (permBraid σ p.1) (permBraid σ p.2) := by
  rw [isGreedyStep_permBraid_iff h, h.permBraid_injective.eq_iff, h.permBraid_injective.eq_iff,
    eq_comm, Prod.ext_iff]

end Published.Links.GreedyStep
