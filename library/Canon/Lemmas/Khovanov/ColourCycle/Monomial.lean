/-
The monomials of a chain in colour coordinates.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Basic

/-!
# Monomials of chains in colour coordinates

* `KhovanovB.ColourCycle.sum_chi_mul_eq_zero_of_mem_fil`: a chain of degree at least `N` on the
  cycles of a permutation, multiplied by the product of the roots, is orthogonal to every monomial
  of degree below `N` in the colours of the cycles.
-/

namespace KhovanovB

namespace ColourCycle

open Equiv Diagram LeeCube Finset

variable {α A : Type*} [Fintype A] [DecidableEq A] (φ : α → A)

/-- A monomial in the colours of points is the character of a labelling of their cycles with no
more marked cycles than points. -/
theorem exists_chi_eq_mon (S : List α) :
    ∃ δ : A → Bool, (univ.filter fun a => δ a = true).card ≤ S.length ∧
      ∀ κ : A → Bool, mon S (κ ∘ φ) = (chi δ κ : ℂ) := by
  induction S with
  | nil => exact ⟨fun _ => false, by simp, fun κ => by simp [mon, chi, sg]⟩
  | cons x S ih =>
    obtain ⟨δ, hcard, hδ⟩ := ih
    refine ⟨fun a => xor (decide (a = φ x)) (δ a), ?_, fun κ => ?_⟩
    · refine (card_le_card ?_).trans ((card_insert_le (φ x) _).trans (Nat.succ_le_succ hcard))
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      rw [mem_insert, mem_filter]
      by_cases h : a = φ x
      · exact Or.inl h
      · exact Or.inr ⟨mem_univ a, by simpa [h] using ha⟩
    · have hsplit : chi (fun a => xor (decide (a = φ x)) (δ a)) κ = sg (κ (φ x)) * chi δ κ := by
        have h1 : ∀ a, sg (xor (decide (a = φ x)) (δ a) && κ a) =
            (if a = φ x then sg (κ a) else 1) * sg (δ a && κ a) := by
          intro a
          by_cases h : a = φ x
          · rw [if_pos h, decide_eq_true h]
            cases δ a <;> cases κ a <;> norm_num [sg]
          · rw [if_neg h, decide_eq_false h, one_mul, Bool.false_xor]
        unfold chi
        rw [prod_congr rfl fun a _ => h1 a, prod_mul_distrib, prod_ite_eq' univ (φ x)]
        simp
      rw [show mon (x :: S) (κ ∘ φ) = (sg (κ (φ x)) : ℂ) * mon S (κ ∘ φ) by simp [mon], hδ, hsplit,
        Rat.cast_mul]

variable [Fintype α] [DecidableEq α]

/-- **Chains of high degree have no monomials of low degree.** -/
theorem sum_chi_mul_eq_zero_of_mem_fil {e : Perm α} {φ : α → A} (hφ : Function.Surjective φ)
    (he : ∀ x y, φ x = φ y ↔ e.SameCycle x y) {N : ℤ} {v : (α → Bool) → ℂ} (hv : v ∈ Fil e N)
    {ε : A → Bool}
    (hε : ((univ.filter fun a => ε a = false).card : ℤ) -
      (univ.filter fun a => ε a = true).card < N) :
    ∑ κ : A → Bool, (chi ε κ : ℂ) * ((∏ a, root (κ a)) * v (κ ∘ φ)) = 0 := by
  let _ : DecidableRel (Perm.SameCycle.setoid e).r := decidableRelSameCycleSetoid e
  let f : Quotient (Perm.SameCycle.setoid e) → A := Quotient.lift φ fun x y h => (he x y).2 h
  have hf : Function.Bijective f := by
    refine ⟨fun p q => ?_, fun a => ?_⟩
    · induction p using Quotient.inductionOn with
      | _ x =>
        induction q using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound ((he x y).1 h)
    · obtain ⟨x, rfl⟩ := hφ a
      exact ⟨Quotient.mk _ x, rfl⟩
  have hcard : (numCycles e : ℤ) = (univ.filter fun a => ε a = false).card +
      (univ.filter fun a => ε a = true).card := by
    rw [numCycles_eq_natCard, Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card,
      ← card_univ, ← card_filter_add_card_filter_not (fun a => ε a = false)]
    simp
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨S, hS, rfl⟩ := hw
    obtain ⟨δ, hδcard, hδ⟩ := exists_chi_eq_mon φ S
    have hne : ε ≠ δ := by
      intro h
      subst h
      omega
    have h1 : ∀ κ : A → Bool, (∏ a, root (κ a)) *
        ({κ | Invariant e κ}.indicator (fun κ => mon S κ / cycleRoot e κ) (κ ∘ φ)) =
          (chi δ κ : ℂ) := by
      intro κ
      have hi : Invariant e (κ ∘ φ) := fun x =>
        congrArg κ ((he _ _).2 ⟨-1, by simp⟩)
      have hG : cycleRoot e (κ ∘ φ) = ∏ a, root (κ a) := by
        unfold cycleRoot
        refine Fintype.prod_bijective (M := ℂ) f hf (fun q => root ((κ ∘ φ) q.out))
          (fun a => root (κ a)) fun q => ?_
        conv_rhs => rw [← Quotient.out_eq q]
        rfl
      rw [Set.indicator_of_mem (by exact hi), hδ, hG]
      have h0 : (∏ a, root (κ a)) ≠ 0 := prod_ne_zero_iff.2 fun a _ => root_ne_zero _
      field_simp
    simp_rw [h1]
    have := sum_chi_mul_chi ε δ
    rw [if_neg hne] at this
    exact_mod_cast this
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ c]
    simp only [mul_assoc, ← mul_sum, hx, mul_zero]

end ColourCycle

end KhovanovB
