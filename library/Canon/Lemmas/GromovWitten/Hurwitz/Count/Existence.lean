/-
Every permutation is a product of transpositions that generate a transitive group, in genus zero.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Vertex

/-!
# Factorisations of genus zero

A permutation of `m` points with `n` cycles is a product of `m - n` transpositions, and with
`2 (n - 1)` further ones that join its cycles their letters generate a transitive group.  So there
are covers of the sphere of genus zero with any profile over one point.

## Main results

* `GromovWitten.exists_transitive_word`: transitive factorisations of genus zero.
* `GromovWitten.coeff_transitiveSeries_ne_zero`: their number is not zero.
-/

open Equiv Finset
open scoped Nat

namespace GromovWitten

section Words

variable {α : Type*} [Finite α] [DecidableEq α]

/-- A permutation of `m` points with `n` cycles is a product of `m - n` transpositions. -/
theorem exists_word (σ : Perm α) : ∃ v : List (Perm α), (∀ τ ∈ v, τ.IsSwap) ∧ v.prod = σ ∧
    v.length + Nat.card (Quotient (Perm.SameCycle.setoid σ)) = Nat.card α := by
  have hle (σ : Perm α) : Nat.card (Quotient (Perm.SameCycle.setoid σ)) ≤ Nat.card α :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hle σ)
  induction k generalizing σ with
  | zero =>
    obtain rfl : σ = 1 := by
      by_contra h
      obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra! h'
        exact h (Perm.ext h')
      have h1 := Perm.card_cycles_swap_mul_of_sameCycle σ (y := σ x) ⟨1, rfl⟩ hx.symm
      have h2 := hle (swap x (σ x) * σ)
      omega
    exact ⟨[], by simp, rfl, by simp [Perm.card_cycles_one]⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
      by_contra! h
      obtain rfl : σ = 1 := Perm.ext h
      rw [Perm.card_cycles_one] at hk
      omega
    have h := Perm.card_cycles_swap_mul_of_sameCycle σ (y := σ x) ⟨1, rfl⟩ hx.symm
    obtain ⟨v, hv, hp, hl⟩ := ih (swap x (σ x) * σ) (by omega)
    refine ⟨swap x (σ x) :: v, List.forall_mem_cons.2 ⟨⟨x, σ x, hx.symm, rfl⟩, hv⟩, ?_, ?_⟩
    · rw [List.prod_cons, hp, ← mul_assoc, swap_mul_self, one_mul]
    · rw [List.length_cons]
      omega

/-- **Transitive factorisations of genus zero**: every permutation of `m` points with `n` cycles is
a product of `m + n - 2` transpositions that generate a transitive group. -/
theorem exists_transitive_word [Nonempty α] (σ : Perm α) : ∃ v : List (Perm α),
    (∀ τ ∈ v, τ.IsSwap) ∧ v.prod = σ ∧ wordSetoid v = ⊤ ∧
      v.length + 2 = Nat.card α + Nat.card (Quotient (Perm.SameCycle.setoid σ)) := by
  have hpos : 0 < Nat.card (Quotient (Perm.SameCycle.setoid σ)) :=
    Nat.card_pos_iff.2 ⟨⟨⟦Classical.arbitrary α⟧⟩, inferInstance⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  clear hpos
  induction n generalizing σ with
  | zero =>
    obtain ⟨v, hv, rfl, hl⟩ := exists_word σ
    have := (Nat.card_eq_one_iff_unique.1 hn).1
    refine ⟨v, hv, rfl, top_unique fun x y _ => setoid_prod_le_wordSetoid v
      (Quotient.exact (Subsingleton.elim (α := Quotient (Perm.SameCycle.setoid v.prod)) ⟦x⟧ ⟦y⟧)),
      by omega⟩
  | succ n ih =>
    obtain ⟨x, y, hxy⟩ : ∃ x y, ¬ σ.SameCycle x y := by
      by_contra! h
      have : Subsingleton (Quotient (Perm.SameCycle.setoid σ)) :=
        ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound (h x y)⟩
      have := Finite.card_le_one_iff_subsingleton.2 this
      omega
    have h := Perm.card_cycles_swap_mul_of_not_sameCycle σ hxy
    obtain ⟨v, hv, hp, ht, hl⟩ := ih (swap x y * σ) (by omega)
    refine ⟨swap x y :: v, List.forall_mem_cons.2 ⟨⟨x, y, fun e => hxy (e ▸ .refl _ _), rfl⟩, hv⟩,
      ?_, top_unique (ht ▸ wordSetoid_le_cons _ v), ?_⟩
    · rw [List.prod_cons, hp, ← mul_assoc, swap_mul_self, one_mul]
    · rw [List.length_cons]
      omega

end Words

/-- **There are factorisations of genus zero** of a rotation with cycles of any lengths. -/
theorem coeff_transitiveSeries_ne_zero {μ : List ℕ} (hμ : ∀ k ∈ μ, 0 < k) (h0 : μ ≠ []) {r : ℕ}
    (hr : r + 2 = μ.sum + μ.length) : PowerSeries.coeff r (transitiveSeries μ) ≠ 0 := by
  let w : Fin μ.length → ℕ := fun i => μ[i]
  have hw (i : Fin μ.length) : 0 < w i := hμ _ (List.getElem_mem _)
  have : Nonempty (Σ i, Fin (w i)) := ⟨⟨⟨0, List.length_pos_of_ne_nil h0⟩, 0, hw _⟩⟩
  obtain ⟨v, hv, hp, ht, hl⟩ := exists_transitive_word (rotation w)
  rw [card_quotient_of_surjective (f := Sigma.fst) (fun i => ⟨⟨i, 0, hw i⟩, rfl⟩)
    fun x y => (sameCycle_rotation_iff _ x y).symm] at hl
  have hs : ∑ i, w i = μ.sum := by simp [w]
  have hv' : v ∈ transitiveFactorizations r (rotation w) :=
    ⟨by simp [hs] at hl; omega, hv, hp, ⟨fun x y => (ht.symm ▸ trivial : wordSetoid v y x)⟩⟩
  rw [transitiveSeries, PowerSeries.coeff_mk, ← ncard_transitiveFactorizations]
  exact div_ne_zero (Nat.cast_ne_zero.2 (Set.ncard_ne_zero_of_mem hv'
    ((List.finite_length_eq _ r).subset fun v h => h.1))) (Nat.cast_ne_zero.2 r.factorial_ne_zero)

end GromovWitten
