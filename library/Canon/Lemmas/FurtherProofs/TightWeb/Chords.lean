/-
Six points in pairs, and the number of classes when they are joined in other pairs.
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Joining the ends of three chords

The ends of three chords are two triples of points.  They are joined in pairs, each end of the first
triple with one of the second.  Both parities of the number of closed curves occur.

## Main results

* `FurtherProofs.TightWeb.exists_perm_even_card`
-/

open Set Function

namespace FurtherProofs.TightWeb

/-- When a relation joins the elements of a finite set and no others, the number of classes is
smaller by the number of these elements less one. -/
theorem card_quot_add_card {C : Type*} [Finite C] {r : C → C → Prop} {S : Finset C}
    (hS : S.Nonempty) (h₁ : ∀ x y, r x y → x = y ∨ x ∈ S ∧ y ∈ S)
    (h₂ : ∀ x ∈ S, ∀ y ∈ S, Quot.mk r x = Quot.mk r y) :
    Nat.card (Quot r) + S.card = Nat.card C + 1 := by
  classical
  let g : Quot r → Option {x // x ∉ S} :=
    Quot.lift (fun x ↦ if h : x ∈ S then none else some ⟨x, h⟩) fun x y hxy ↦ by
      rcases h₁ x y hxy with rfl | ⟨hx, hy⟩
      · rfl
      · simp [hx, hy]
  have hg : Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact h₂ x hx y hy
      · simp [g, hx, hy] at h
      · simp [g, hx, hy] at h
      · simp only [g, hx, hy, dite_false, Option.some.injEq, Subtype.mk.injEq] at h
        rw [h]
    · rintro (_ | ⟨x, hx⟩)
      · obtain ⟨s, hs⟩ := hS
        exact ⟨Quot.mk r s, by simp [g, hs]⟩
      · exact ⟨Quot.mk r x, by simp [g, hx]⟩
  have := Fintype.ofFinite C
  rw [Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
  have := Finset.card_le_univ S
  omega

variable {C : Type*} {c : Bool × Fin 3 → C}

/-- The ends of either triple can be numbered such that the chords join ends of equal number, or
such that this is so for one chord and the others join ends of the same triple. -/
theorem exists_perm_chords (hc : ∀ e, ∃ e' ≠ e, ∀ x, c x = c e ↔ x = e ∨ x = e') :
    ∃ u v : Equiv.Perm (Fin 3), c (false, u 0) = c (true, v 0) ∧
      (c (false, u 1) = c (true, v 1) ∧ c (false, u 2) = c (true, v 2) ∨
        c (false, u 1) = c (false, u 2) ∧ c (true, v 1) = c (true, v 2)) ∧
      c (false, u 0) ≠ c (false, u 1) ∧ c (false, u 0) ≠ c (true, v 2) ∧
        c (false, u 1) ≠ c (true, v 2) := by
  have hperm : ∀ a b b' : Fin 3, a ≠ b → a ≠ b' → b ≠ b' →
      ∃ u : Equiv.Perm (Fin 3), u 0 = a ∧ u 1 = b ∧ u 2 = b' := by decide
  have hthird : ∀ b b' : Fin 3, ∃ a, a ≠ b ∧ a ≠ b' := by decide
  have hzero : ∀ a : Fin 3, ∃ u : Equiv.Perm (Fin 3), u 0 = a := by decide
  have hall : ∀ (u : Equiv.Perm (Fin 3)) k, k = u 0 ∨ k = u 1 ∨ k = u 2 := by decide
  choose ι hι hιc using hc
  by_cases h : ∃ b, (ι (false, b)).1 = false
  · obtain ⟨b, hb⟩ := h
    obtain ⟨b', hb'⟩ : ∃ b', ι (false, b) = (false, b') := ⟨_, Prod.ext hb rfl⟩
    have hbb : b ≠ b' := fun e ↦ hι (false, b) (by rw [hb', e])
    obtain ⟨a, hab, hab'⟩ := hthird b b'
    obtain ⟨u, rfl, rfl, rfl⟩ := hperm a b b' hab hab' hbb
    have h1 := hιc (false, u 1)
    rw [hb'] at h1
    obtain ⟨a', ha'⟩ : ∃ a', ι (false, u 0) = (true, a') := by
      rcases h0 : ι (false, u 0) with ⟨_ | _, k⟩
      · have hk := (hιc (false, u 0) (false, k)).2 (.inr h0.symm)
        have hne : k ≠ u 0 := fun e ↦ hι (false, u 0) (by rw [h0, e])
        exfalso
        have : c (false, k) = c (false, u 1) := (h1 _).2 (by
          rcases hall u k with rfl | rfl | rfl
          exacts [absurd rfl hne, .inl rfl, .inr rfl])
        have := (h1 _).1 (hk.symm.trans this)
        simp at this
      · exact ⟨k, rfl⟩
    obtain ⟨v, rfl⟩ := hzero a'
    have h0 := hιc (false, u 0)
    rw [ha'] at h0
    have h2 : ι (true, v 1) = (true, v 2) := by
      have hk := (hιc (true, v 1) (ι (true, v 1))).2 (.inr rfl)
      have hne := hι (true, v 1)
      generalize ι (true, v 1) = e at hk hne
      obtain ⟨_ | _, k⟩ := e
      · exfalso
        rcases hall u k with rfl | rfl | rfl
        · have := (h0 _).1 hk.symm
          simp at this
        · have := (h1 _).1 hk.symm
          simp at this
        · have := (h1 _).1 (hk.symm.trans ((h1 _).2 (.inr rfl)))
          simp at this
      · rcases hall v k with rfl | rfl | rfl
        · have := (h0 _).1 (hk.symm.trans ((h0 _).2 (.inr rfl)))
          simp at this
        · exact absurd rfl hne
        · rfl
    refine ⟨u, v, ((h0 _).2 (.inr rfl)).symm, .inr ⟨((h1 _).2 (.inr rfl)).symm,
      ((hιc (true, v 1) _).2 (.inr h2.symm)).symm⟩, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
    · simpa using (h0 _).1 e.symm
    · simpa using (h0 _).1 e.symm
    · simpa using (h1 _).1 e.symm
  · have h' : ∀ b, ∃ k, ι (false, b) = (true, k) := fun b ↦ by
      rcases h0 : ι (false, b) with ⟨_ | _, k⟩
      · exact absurd ⟨b, by rw [h0]⟩ h
      · exact ⟨k, rfl⟩
    choose ρ hρ using h'
    have hcρ : ∀ b, c (true, ρ b) = c (false, b) := fun b ↦ (hιc _ _).2 (.inr (hρ b).symm)
    have hinj : Injective fun b ↦ c (false, b) := fun b b' hbb ↦ by
      have := (hιc _ _).1 hbb.symm
      simpa [hρ, eq_comm] using this
    have hρi : Injective ρ := fun b b' hbb ↦ hinj (by simp only [← hcρ, hbb])
    refine ⟨1, Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi), ?_, ?_⟩
    · simp [hcρ]
    · simp [hcρ, hinj.eq_iff]

/-- **The ends of three chords joined in pairs.**  Six points lie in pairs in three elements of a
finite set.  The first three points can be joined with the last three such that the number of
classes is even. -/
theorem exists_perm_even_card [Finite C]
    (hc : ∀ e, ∃ e' ≠ e, ∀ x, c x = c e ↔ x = e ∨ x = e') :
    ∃ σ : Equiv.Perm (Fin 3), ∀ r : C → C → Prop, (∀ x y, r x y → x = y ∨
      ∃ k, x = c (false, k) ∧ y = c (true, σ k) ∨ y = c (false, k) ∧ x = c (true, σ k)) →
        (∀ k, r (c (false, k)) (c (true, σ k))) → Even (Nat.card (Quot r)) := by
  classical
  obtain ⟨u, v, h0, h, h01, h02, h12⟩ := exists_perm_chords hc
  have hall : ∀ k, k = u 0 ∨ k = u 1 ∨ k = u 2 :=
    (by decide : ∀ (u : Equiv.Perm (Fin 3)) k, k = u 0 ∨ k = u 1 ∨ k = u 2) u
  -- the numbering of the ends gives the permutation, and a finite set contains the joined elements
  have key : ∀ (τ : Equiv.Perm (Fin 3)) (S : Finset C), S.Nonempty →
      (∀ i, c (false, u i) = c (true, v (τ i)) ∨ c (false, u i) ∈ S ∧ c (true, v (τ i)) ∈ S) →
      (∀ r : C → C → Prop, (∀ i, Quot.mk r (c (false, u i)) = Quot.mk r (c (true, v (τ i)))) →
        ∀ x ∈ S, ∀ y ∈ S, Quot.mk r x = Quot.mk r y) →
      Even (Nat.card C + 1 + S.card) → ∃ σ : Equiv.Perm (Fin 3), ∀ r : C → C → Prop,
        (∀ x y, r x y → x = y ∨ ∃ k, x = c (false, k) ∧ y = c (true, σ k) ∨
          y = c (false, k) ∧ x = c (true, σ k)) →
        (∀ k, r (c (false, k)) (c (true, σ k))) → Even (Nat.card (Quot r)) := by
    intro τ S hS h₁ h₂ hpar
    refine ⟨(u.symm.trans τ).trans v, fun r hr hr' ↦ ?_⟩
    have := card_quot_add_card hS (r := r) (fun x y hxy ↦ ?_) (h₂ r fun i ↦ ?_)
    · rw [← this] at hpar
      simpa [Nat.even_add, ← two_mul, add_assoc] using hpar
    · rcases hr x y hxy with h | ⟨k, h⟩
      · exact .inl h
      · obtain ⟨i, rfl⟩ := u.surjective k
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h₁ i
        · exact (h₁ i).imp Eq.symm And.symm
    · simpa using Quot.sound (hr' (u i))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hC : Even (Nat.card C)
    · refine key 1 {c (false, u 0)} (by simp) (fun i ↦ .inl ?_) (by simp) ?_
      · fin_cases i
        exacts [h0, h1, h2]
      · simpa [Nat.even_add, add_assoc] using hC
    · refine key (Equiv.swap 0 1) {c (false, u 0), c (false, u 1)} (by simp) (fun i ↦ ?_) ?_ ?_
      · fin_cases i
        · simp [← h1]
        · simp [← h0]
        · exact .inl h2
      · intro r hr
        have := hr 0
        simp only [Equiv.swap_apply_left, ← h1] at this
        simp [this]
      · rw [Finset.card_pair h01]
        simpa [Nat.even_add, parity_simps] using hC
  · by_cases hC : Even (Nat.card C)
    · refine key (Equiv.swap 0 1) {c (false, u 0), c (false, u 1), c (true, v 2)} (by simp)
        (fun i ↦ .inr ?_) (fun r hr ↦ ?_) ?_
      · fin_cases i <;> simp [← h0, ← h1, h2, Equiv.swap_apply_of_ne_of_ne]
      · have h3 := hr 0
        have h4 := hr 1
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h2, ← h0] at h3 h4
        simp [← h3, h4]
      · rw [Finset.card_eq_three.2 ⟨_, _, _, h01, h02, h12, rfl⟩]
        simpa [Nat.even_add, parity_simps] using hC
    · refine key 1 {c (false, u 1), c (true, v 2)} (by simp) (fun i ↦ ?_) (fun r hr ↦ ?_) ?_
      · fin_cases i
        · exact .inl h0
        · exact .inr (by simp [h2])
        · exact .inr (by simp [← h1])
      · simp [← (h1 ▸ hr 2 : Quot.mk r (c (false, u 1)) = Quot.mk r (c (true, v 2)))]
      · rw [Finset.card_pair h12]
        simpa [Nat.even_add, parity_simps] using hC

end FurtherProofs.TightWeb
