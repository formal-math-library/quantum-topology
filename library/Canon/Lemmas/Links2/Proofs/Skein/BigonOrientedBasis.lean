import Canon.Lemmas.Links2.Proofs.Skein.BigonAlgebra
import Canon.Lemmas.Skein.BigonHeightExponent
import Canon.Lemmas.Skein.BigonIso
import Canon.Other.Proofs.Lemmas.Skein.Bigon.ArcExchange

/-!
# The positively ordered basis of the bigon

On the diagrams of parallel arcs in the bigon whose ends are ordered in height by the orientation of
the boundary the stated skein algebra of the proofs and the official one agree as well, when the
states on the left edge increase with the height: on both sides such a diagram is the same power of
`q` times the diagram with the same states whose heights on the left edge are reversed.

## Main results

* `Published2.Links.Skein.mk_horizontalArcs_eq_zpow_smul`: the power of `q` for every order of the
  heights on the left edge.
* `Published2.Links.Skein.bigonEquiv_orientedArcs`: the positively ordered diagrams agree.
* `Published2.Links.Skein.image_orientedBasis`: the positively ordered bases agree.
-/

open Canon.Skein (bigon)
open Canon.Skein.Bigon
open Canon.Skein.BigonSkeinAlgebra
open Skein.Bigon (arcs orientation positiveBasis)

namespace Published2.Links.Skein

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- A permutation without consecutive values that rise with the position is the reversal. -/
private theorem eq_revPerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i j, i < j → (σ j : ℕ) ≠ σ i + 1) : σ = Fin.revPerm := by
  have hanti : StrictAnti σ.symm := by
    cases n with
    | zero => exact fun s => s.elim0
    | succ n =>
      refine Fin.strictAnti_iff_succ_lt.2 fun s => ?_
      refine lt_of_le_of_ne (not_lt.1 fun hs => h _ _ hs ?_)
        (σ.symm.injective.ne s.castSucc_lt_succ.ne')
      simp
  have hmono : StrictMono (Fin.revPerm ∘ σ.symm) := fun a b hab => Fin.rev_lt_rev.2 (hanti hab)
  have hid := (hmono.range_inj strictMono_id).1 (by
    rw [Set.range_id, (Fin.revPerm.surjective.comp σ.symm.surjective).range_eq])
  refine Equiv.ext fun l => ?_
  have := congrFun hid (σ l)
  simpa using this.symm

/-- Parallel arcs whose states on the left edge do not rise with the position are the positively
ordered arcs with the same states times a power of `q`.  The exponent counts the pairs of arcs
whose heights on the left edge rise with the position: `-1` for equal states on the left, `1` for
different ones. -/
theorem mk_horizontalArcs_eq_zpow_smul {n : ℕ} {η : Fin n → ℤˣ} (hη : Antitone η) (μ : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) :
    tangleClass u (horizontalArcs σ η μ) =
      (((u ^ 2) ^ (∑ p : Fin n × Fin n with p.1 < p.2 ∧ σ p.1 < σ p.2,
        if η p.1 = η p.2 then (-1 : ℤ) else 1) : Rˣ) : R) • tangleClass u (orientedTangle η μ) := by
  induction hN : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.1 < σ p.2).card
    using Nat.strong_induction_on generalizing σ with
  | h N ih =>
    subst hN
    by_cases hex : ∃ i j, i < j ∧ (σ j : ℕ) = σ i + 1
    · obtain ⟨i, j, hij, hσ⟩ := hex
      set τ := Equiv.swap (σ i) (σ j) * σ with hτ
      have hi : τ i = σ j := by simp [hτ]
      have hj : τ j = σ i := by simp [hτ]
      have hl : ∀ l, l ≠ i → l ≠ j → τ l = σ l := fun l h h' => by
        simp [hτ, Equiv.swap_apply_of_ne_of_ne (σ.injective.ne h) (σ.injective.ne h')]
      have hmem : (i, j) ∉ Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ τ p.1 < τ p.2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, hj, Fin.lt_def]
        omega
      have hset : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.1 < σ p.2) =
          insert (i, j) (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 < p.2 ∧ τ p.1 < τ p.2) := by
        have key : ∀ l : Fin n, (l : ℕ) = i ∧ (σ l : ℕ) = σ i ∧ (τ l : ℕ) = σ i + 1 ∨
            (l : ℕ) = j ∧ (σ l : ℕ) = σ i + 1 ∧ (τ l : ℕ) = σ i ∨
            (l : ℕ) ≠ i ∧ (l : ℕ) ≠ j ∧ (τ l : ℕ) = σ l ∧ (σ l : ℕ) ≠ σ i ∧
              (σ l : ℕ) ≠ σ i + 1 := fun l => by
          rcases eq_or_ne l i with rfl | h
          · exact .inl ⟨rfl, rfl, by rw [hi, hσ]⟩
          rcases eq_or_ne l j with rfl | h'
          · exact .inr (.inl ⟨rfl, hσ, by rw [hj]⟩)
          · exact .inr (.inr ⟨Fin.val_ne_of_ne h, Fin.val_ne_of_ne h', by rw [hl l h h'],
              Fin.val_ne_of_ne (σ.injective.ne h), hσ ▸ Fin.val_ne_of_ne (σ.injective.ne h')⟩)
        ext ⟨a, b⟩
        have ha := key a
        have hb := key b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq,
          Fin.lt_def, Fin.ext_iff] at hij ⊢
        omega
      have hcard := congrArg Finset.card hset
      rw [Finset.card_insert_of_notMem hmem] at hcard
      have hsw : tangleClass u (horizontalArcs σ η μ) = _ • tangleClass u (horizontalArcs τ η μ) :=
        mk_horizontalArcs_swap hij hσ (hη hij.le)
      rw [hsw, ih _ (by omega) τ rfl, smul_smul, ← Units.val_mul, ← zpow_add, hset,
        Finset.sum_insert hmem]
    · obtain rfl : σ = Fin.revPerm := eq_revPerm fun i j h h' => hex ⟨i, j, h, h'⟩
      rw [Finset.sum_eq_zero, zpow_zero, Units.val_one, one_smul, orientedTangle]
      intro p hp
      obtain ⟨h, h'⟩ := (Finset.mem_filter.1 hp).2
      exact absurd (Fin.rev_lt_rev.1 h') h.asymm

/-- **Positively ordered arcs.**  A diagram of parallel arcs whose ends are ordered in height by the
orientation of the boundary, with states that increase with the height on the left edge, goes to the
official diagram with the same states.  Officially the states on the left edge are listed by the
level of the arc, along which the heights on that edge decrease. -/
theorem bigonEquiv_orientedArcs {n : ℕ} {η : Fin n → ℤˣ} (hη : Monotone η) (μ : Fin n → ℤˣ) :
    bigonEquiv u (orientedArcs u η μ) =
      Skein.StatedSkein.mk orientation R u (arcs.tangle (-1) (η ∘ Fin.rev) μ) := by
  obtain ⟨ψ, hψ⟩ := Skein.Bigon.exists_algEquiv_oqSL2 R u
  obtain ⟨Δ, hΔ⟩ := Skein.Bigon.exists_isCoproduct R u
  have hanti : Antitone (η ∘ Fin.rev) := fun a b h => hη (Fin.rev_le_rev.2 h)
  have h := congrArg (bigonEquiv u) (mk_horizontalArcs_eq_zpow_smul u hanti μ (Equiv.refl _))
  have hsum : (∑ p : Fin n × Fin n with p.1 < p.2 ∧ Equiv.refl _ p.1 < Equiv.refl _ p.2,
      if (η ∘ Fin.rev) p.1 = (η ∘ Fin.rev) p.2 then (-1 : ℤ) else 1) =
      ∑ i, ∑ j ∈ Finset.Ioi i, if (η ∘ Fin.rev) i = (η ∘ Fin.rev) j then (-1 : ℤ) else 1 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [map_smul, hsum] at h
  have h' := (bigonEquiv_parallelArcs u (η ∘ Fin.rev) μ).trans
    (Skein.Bigon.mk_arcs_one_eq_zpow_smul R u ψ hψ Δ hΔ hanti μ)
  exact (Units.isUnit _).smul_left_cancel.1 (h.symm.trans h')

/-- **The positively ordered basis** of the stated skein algebra of the bigon in the proofs
corresponds to the official one. -/
theorem image_orientedBasis : bigonEquiv u '' orientedBasis u = positiveBasis R u := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩
    exact ⟨_, ⟨n, η ∘ Fin.rev, μ, fun a b h => hη (Fin.rev_le_rev.2 h), hμ, rfl⟩,
      (bigonEquiv_orientedArcs u hη μ).symm⟩
  · rintro _ ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩
    have hmono : Monotone (η ∘ Fin.rev) := fun a b h => hη (Fin.rev_le_rev.2 h)
    refine ⟨_, ⟨n, η ∘ Fin.rev, μ, hmono, hμ, rfl⟩, ?_⟩
    rw [bigonEquiv_orientedArcs u hmono, Function.comp_assoc, Fin.rev_involutive.comp_self,
      Function.comp_id]

end Published2.Links.Skein
