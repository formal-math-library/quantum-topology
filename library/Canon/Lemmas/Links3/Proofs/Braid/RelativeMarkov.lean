import Canon.Lemmas.Links3.Proofs.Braid.TracedEquivalence
import Canon.Published3.Braid.RelativeMarkov

/-!
# Markov moves on traced braids

A traced braid with `p` open strands is a braid whose strands from the number `p` on are closed
up. The proofs about them have elementary changes `Canon.TracedBraid.Step p` of their own. These
are the official Markov moves relative to the first `p` strands, each read in one direction only,
together with the trivial changes.

## Main results

* `Published3.Links.RelativeMarkov.step_iff`: the elementary changes in official terms.
* `Published3.Links.RelativeMarkov.relativeMarkovMove_or_eq_iff`: the official moves are the
  elementary changes read in both directions.
* `Published3.Links.RelativeMarkov.relativeMarkovEquiv_iff`: the equivalences agree.
-/

open Published3.Braid Published3.Links.TracedEquivalence Canon.TracedBraid

namespace Published3.Links.RelativeMarkov

variable {p : ℕ} {x y : Σ n, Braid.BraidGroup n}

/-- Every braid arises from itself by a trivial elementary change, the conjugation by a generator
that does not exist. -/
theorem step_self (p : ℕ) (a : Σ n, Canon.BraidGroup n) : Step p a a := by
  obtain ⟨n, β⟩ := a
  have h := Step.conj (max p n) (le_max_left p n) β
  rwa [gen, dif_neg (by omega), inv_one, one_mul, mul_one] at h

/-- An elementary change of a traced braid with `p` open strands leaves the braid alone, or it
conjugates it by a crossing `σ i` of two closed strands, from `β` to `(σ i)⁻¹ * β * σ i`, or it is a
stabilisation at some level. -/
theorem step_iff : Step p (sigmaEquiv x) (sigmaEquiv y) ↔
    x = y ∨ (∃ i : Fin (x.1 - 1), p ≤ i.val ∧
      y = ⟨x.1, (Braid.BraidGroup.σ i)⁻¹ * x.2 * Braid.BraidGroup.σ i⟩) ∨ IsInsertion p x y := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := sigmaEquiv.symm.surjective x
    obtain ⟨b, rfl⟩ := sigmaEquiv.symm.surjective y
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    cases h with
    | @conj n l hl β =>
      by_cases hln : l + 1 < n
      · refine Or.inr (Or.inl ⟨⟨l, by show l < n - 1; omega⟩, hl, Sigma.ext rfl (heq_of_eq ?_)⟩)
        show (Bridge.Braid.groupEquiv n).symm ((gen n l)⁻¹ * β * gen n l) = _
        rw [gen, dif_pos hln, map_mul, map_mul, map_inv, Bridge.Braid.groupEquiv_symm_σ]
        rfl
      · rw [gen, dif_neg hln, inv_one, one_mul, mul_one]
        exact Or.inl rfl
    | @stab n hp hn α β o =>
      refine Or.inr (Or.inr ⟨hp, ⟨n - 1, by show n - 1 < n; omega⟩,
        (Bridge.Braid.groupEquiv n).symm α, (Bridge.Braid.groupEquiv n).symm β,
        Nat.sub_add_cancel hn, map_mul (Bridge.Braid.groupEquiv n).symm α β, ?_⟩)
      have hw (γ : Canon.BraidGroup n) : (Bridge.Braid.groupEquiv (n + 1)).symm (widen γ) =
          Braid.BraidGroup.inclSucc n ((Bridge.Braid.groupEquiv n).symm γ) := by
        rw [MulEquiv.symm_apply_eq, groupEquiv_inclSucc, MulEquiv.apply_symm_apply]
      have hg : gen (n + 1) (n - 1) = Canon.BraidGroup.σ ⟨n - 1, by omega⟩ := dif_pos (by omega)
      cases o
      · refine Or.inr (Sigma.ext rfl (heq_of_eq ?_))
        show (Bridge.Braid.groupEquiv (n + 1)).symm
          (widen α * (gen (n + 1) (n - 1))⁻¹ * widen β) = _
        rw [hg, map_mul, map_mul, map_inv, hw, hw, Bridge.Braid.groupEquiv_symm_σ]
        rfl
      · refine Or.inl (Sigma.ext rfl (heq_of_eq ?_))
        show (Bridge.Braid.groupEquiv (n + 1)).symm (widen α * gen (n + 1) (n - 1) * widen β) = _
        rw [hg, map_mul, map_mul, hw, hw, Bridge.Braid.groupEquiv_symm_σ]
        rfl
  · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨hp, i, α, β, hi, hx, hy⟩)
    · exact step_self p _
    · have h := Step.conj i.val hi (Bridge.Braid.groupEquiv x.1 x.2)
      have hg : gen x.1 i = Canon.BraidGroup.σ i := dif_pos (by omega)
      rw [hg, ← Bridge.Braid.groupEquiv_σ, ← map_inv, ← map_mul, ← map_mul] at h
      exact h
    · have hg : gen (x.1 + 1) (x.1 - 1) = Canon.BraidGroup.σ (n := x.1 + 1) i :=
        (dif_pos (by omega)).trans (congrArg _ (Fin.ext (by simp; omega)))
      have h (o : Bool) := Step.stab hp (by omega) (Bridge.Braid.groupEquiv x.1 α)
        (Bridge.Braid.groupEquiv x.1 β) o
      simp only [← map_mul (Bridge.Braid.groupEquiv x.1), ← groupEquiv_inclSucc, ← hx] at h
      rcases hy with rfl | rfl
      · have h := h true
        rw [letter, cond_true, hg, ← Bridge.Braid.groupEquiv_σ, ← map_mul, ← map_mul] at h
        exact h
      · have h := h false
        rw [letter, cond_false, hg, ← Bridge.Braid.groupEquiv_σ, ← map_inv, ← map_mul,
          ← map_mul] at h
        exact h

/-- **Moves.** Up to trivial moves, the official Markov moves relative to the first `p` strands are
the elementary changes of traced braids with `p` open strands and their inverses. -/
theorem relativeMarkovMove_or_eq_iff : RelativeMarkovMove p x y ∨ x = y ↔
    Step p (sigmaEquiv x) (sigmaEquiv y) ∨ Step p (sigmaEquiv y) (sigmaEquiv x) := by
  rw [step_iff, step_iff]
  constructor
  · rintro ((⟨i, hi, h | h⟩ | h | h) | h)
    · exact Or.inl (Or.inr (Or.inl ⟨i, hi, h⟩))
    · subst h
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, Sigma.ext rfl (heq_of_eq (by group))⟩))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (Or.inl h)
  · rintro ((h | ⟨i, hi, h⟩ | h) | (h | ⟨i, hi, h⟩ | h))
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨i, hi, Or.inl h⟩)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr h.symm
    · subst h
      exact Or.inl (Or.inl ⟨i, hi, Or.inr (Sigma.ext rfl (heq_of_eq (by group)))⟩)
    · exact Or.inl (Or.inr (Or.inr h))

/-- **Equivalence.** Braids are equivalent under the official Markov moves relative to the first `p`
strands exactly when they are equivalent as traced braids with `p` open strands. -/
theorem relativeMarkovEquiv_iff :
    RelativeMarkovEquiv p x y ↔ Canon.TracedBraid.Equiv p (sigmaEquiv x) (sigmaEquiv y) := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases relativeMarkovMove_or_eq_iff.1 (Or.inl h) with h | h
      · exact .rel _ _ h
      · exact .symm (.rel _ _ h)
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  · intro h
    have key : ∀ a b, Relation.EqvGen (Step p) a b →
        RelativeMarkovEquiv p (sigmaEquiv.symm a) (sigmaEquiv.symm b) := fun a b h => by
      induction h with
      | rel a b h =>
        rw [← sigmaEquiv.apply_symm_apply a, ← sigmaEquiv.apply_symm_apply b] at h
        rcases relativeMarkovMove_or_eq_iff.2 (Or.inl h) with h | h
        · exact .rel _ _ h
        · rw [h]
          exact .refl _
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
    simpa using key _ _ h

end Published3.Links.RelativeMarkov
