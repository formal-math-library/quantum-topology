import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.FixedSpace

/-!
# Counting the fixed vectors of a gauge action on flows

A finite abelian group `K` of gauge parameters acts on the configurations labelled by a finite
abelian group `A` of flows: `k` moves a flow by `bd k` and multiplies by a phase, which for
`bd k = 0` varies with the flow by a character `ψ k`. The fixed space has dimension
`|A| |I| / |K|`, where `I` is the group of the parameters with `bd k = 0` and `ψ k` trivial, if
the phase at the zero flow is one on `I`. For the flows of a graph this number is one by the
Euler relation of a cellulation.

## Main results

* `LatticeConjectures.MonomialRep.card_mul_finrank_eq_card_mul`: the dimension formula.
* `LatticeConjectures.MonomialRep.finrank_eq_one_of_card`: the Euler count.
-/

namespace LatticeConjectures.MonomialRep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K A : Type*} [AddCommGroup K] [Fintype K]
  [AddCommGroup A] [Fintype A]

/-- The order of the group times the dimension of the fixed space is the number of flows times
the number of parameters that move no flow and have trivial character. -/
theorem card_mul_finrank_eq_card_mul (U : K → EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (hmul : ∀ j k, U j ∘ₗ U k = U (j + k)) (emb : A → ι) (hemb : Function.Injective emb)
    (bd : K → A) (χ : K → A → ℂ)
    (hU : ∀ k a, U k (EuclideanSpace.single (emb a) 1) =
      χ k a • EuclideanSpace.single (emb (a + bd k)) 1)
    (hout : ∀ k i, i ∉ Set.range emb → U k (EuclideanSpace.single i 1) = 0)
    (ψ : K → AddChar A ℂ) (hψ : ∀ k, bd k = 0 → ∀ a, χ k a = χ k 0 * ψ k a)
    (h₀ : ∀ k, bd k = 0 → ψ k = 0 → χ k 0 = 1) :
    (Fintype.card K : ℂ) * Module.finrank ℂ (fixedSpace U) =
      Fintype.card A * Nat.card {k // bd k = 0 ∧ ψ k = 0} := by
  classical
  rw [card_mul_finrank_eq_sum U (fun k => Function.extend emb (fun a => emb (a + bd k)) id)
    (fun k => Function.extend emb (χ k) 0) hmul fun k i => ?_]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) fun i _ hi => ?_,
      Finset.sum_image hemb.injOn]
    · simp only [hemb.extend_apply, hemb.eq_iff, add_eq_left]
      by_cases hk : bd k = 0
      · simp only [hk, if_true, true_and]
        rw [sum_eq_of_addChar _ _ (hψ k hk)]
        by_cases hp : ψ k = 0
        · simp [hp, h₀ k hk hp]
        · simp [hp]
      · simp [hk]
    · have hi' : ¬∃ a, emb a = i := fun ⟨a, ha⟩ => hi (Finset.mem_image.2 ⟨a, by simp, ha⟩)
      simp [Function.extend_apply' _ _ _ hi']
  · by_cases hi : ∃ a, emb a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [hU, hemb.extend_apply, hemb.extend_apply]
    · rw [hout k i hi, Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
      simp

/-- The Euler count: with `|A| g^V = g^(E + c)`, `|I| g^c = g^C` and `V + P = E + C`, a number
`n` with `g^P n = |A| |I|` is one. -/
theorem finrank_eq_one_of_card {n a i g V E P C c : ℕ} (hg : 0 < g)
    (hA : a * g ^ V = g ^ (E + c)) (hI : i * g ^ c = g ^ C) (hE : V + P = E + C)
    (hn : ((g ^ P : ℕ) : ℂ) * n = (a : ℂ) * i) : n = 1 := by
  have hn' : g ^ P * n = a * i := Nat.cast_injective (R := ℂ) (by push_cast at hn ⊢; exact hn)
  have hpos : 0 < g ^ (V + P + c) := Nat.pow_pos hg
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc g ^ (V + P + c) * n = g ^ V * g ^ c * (g ^ P * n) := by rw [pow_add, pow_add]; ring
    _ = (a * g ^ V) * (i * g ^ c) := by rw [hn']; ring
    _ = g ^ (V + P + c) * 1 := by rw [hA, hI, hE, mul_one, ← pow_add]; ring_nf

end LatticeConjectures.MonomialRep
