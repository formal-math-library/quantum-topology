/-
Functionals that transform as a permutation module of the Hecke algebra.
-/
import Canon.Lemmas.LinkPoly.PlatFunctionals
import Canon.Published3.Hecke.PermutationModule

/-!
# Exchange rules and the permutation module

A proof on plat closures uses functionals, one for each set of `n` out of `2n` strands, that change
by three rules under permutations attached to neighbouring strands.  The sets of strands are the
words with `n` letters `false` and `n` letters `true`, and the rules say that the functionals
transform as the permutation module of the Hecke algebra on these words, with the relation
`T² = (1 - q) T + q` and the root `1`.

## Main results

* `Published3.Links.ExchangeRules.exchangeRules_iff`
-/

open TemperleyLieb.VertexModel Published3.Hecke

namespace Published3.Links.ExchangeRules

variable {R M : Type*} [CommRing R] {n : ℕ}

/-- The strands with the letter `true`. -/
def chosen (s : Arrangement (2 * n) fun _ : Bool => n) : Finset (Fin (2 * n)) := {k | s.1 k = true}

/-- A strand is chosen when its letter is `true`. -/
theorem mem_chosen {s : Arrangement (2 * n) fun _ : Bool => n} {k : Fin (2 * n)} :
    k ∈ chosen s ↔ s.1 k = true := by
  simp [chosen]

/-- Every set of `n` strands is chosen by a word. -/
theorem exists_chosen {J : Finset (Fin (2 * n))} (hJ : J.card = n) : ∃ s, chosen s = J := by
  refine ⟨⟨fun k => decide (k ∈ J), fun x => ?_⟩, Finset.ext fun k =>
    mem_chosen.trans decide_eq_true_iff⟩
  cases x
  · have h := Finset.card_compl J
    rw [hJ, Fintype.card_fin] at h
    rw [show ({k | decide (k ∈ J) = false} : Finset (Fin (2 * n))) = Jᶜ by ext; simp, h]
    exact Nat.sub_eq_of_eq_add (two_mul n)
  · simpa using hJ

/-- Exchanging a strand with the letter `true` for one with the letter `false`. -/
theorem chosen_exchange (s : Arrangement (2 * n) fun _ : Bool => n) {a b : Fin (2 * n)}
    (ha : s.1 a = true) (hb : s.1 b = false) :
    chosen (s.exchange a b) = insert b ((chosen s).erase a) ∧
      chosen (s.exchange b a) = insert b ((chosen s).erase a) := by
  have h : ∀ k, s.1 (Equiv.swap a b k) = true ↔ k = b ∨ k ≠ a ∧ s.1 k = true := fun k => by
    rcases eq_or_ne k a with rfl | hka
    · have : k ≠ b := fun h => by simp [h, hb] at ha
      simp [hb, this]
    · rcases eq_or_ne k b with rfl | hkb
      · simp [ha]
      · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]
  constructor <;> ext k <;>
    rw [mem_chosen, Finset.mem_insert, Finset.mem_erase, mem_chosen, ← h]
  · rfl
  · rw [Equiv.swap_comm]
    rfl

/-- **The exchange rules** say that the functionals transform as the permutation module of the Hecke
algebra on the words with `n` letters `false` and `n` letters `true`. -/
theorem exchangeRules_iff {q : R} {σ : Fin (2 * n - 1) → Equiv.Perm M}
    {ψ : Finset (Fin (2 * n)) → M → R} :
    TemperleyLieb.VertexModel.ExchangeRules q σ ψ ↔
      ∀ i y (s : Arrangement (2 * n) fun _ : Bool => n), ψ (chosen s) (σ i y) =
        Finsupp.linearCombination R (fun t => ψ (chosen t) y)
          (permutationModule (show (1 : R) ^ 2 = (1 - q) * 1 + q by ring) (2 * n) (fun _ => n)
            (HeckeAlgebraB.T (1 - q) q i) (Finsupp.single s 1)) := by
  have key : ∀ (i : Fin (2 * n - 1)) (a b : Fin (2 * n)), (a : ℕ) = i → (b : ℕ) = i + 1 →
      ∀ y (s : Arrangement (2 * n) fun _ : Bool => n),
        Finsupp.linearCombination R (fun t => ψ (chosen t) y)
          (permutationModule (show (1 : R) ^ 2 = (1 - q) * 1 + q by ring) (2 * n) (fun _ => n)
            (HeckeAlgebraB.T (1 - q) q i) (Finsupp.single s 1)) =
        if s.1 a = s.1 b then ψ (chosen s) y
        else if s.1 a < s.1 b then ψ (chosen (s.exchange a b)) y
        else q * ψ (chosen (s.exchange a b)) y + (1 - q) * ψ (chosen s) y := by
    rintro i ⟨_, _⟩ ⟨_, _⟩ rfl rfl y s
    rw [permutationModule, HeckeAlgebraB.lift_T, exchangeOp_single]
    split_ifs
    · rw [map_smul, Finsupp.linearCombination_single, one_smul, one_smul]
    · rw [Finsupp.linearCombination_single, one_smul]
    · rw [map_add, map_smul, map_smul, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, smul_eq_mul, smul_eq_mul]
  constructor
  · intro h i y s
    let a : Fin (2 * n) := ⟨i, by omega⟩
    let b : Fin (2 * n) := ⟨i + 1, by omega⟩
    have hs : (chosen s).card = n := s.2 true
    rw [key i a b rfl rfl]
    cases ha : s.1 a <;> cases hb : s.1 b
    · exact (h.same i a b rfl rfl _ hs (by simp [mem_chosen, ha, hb]) y).trans (if_pos rfl).symm
    · rw [if_neg (by decide), if_pos (by decide), (chosen_exchange s hb ha).2]
      exact h.right i a b rfl rfl _ hs (mem_chosen.2 hb) (by simp [mem_chosen, ha]) y
    · rw [if_neg (by decide), if_neg (by decide), (chosen_exchange s ha hb).1, add_comm]
      exact h.left i a b rfl rfl _ hs (mem_chosen.2 ha) (by simp [mem_chosen, hb]) y
    · exact (h.same i a b rfl rfl _ hs (by simp [mem_chosen, ha, hb]) y).trans (if_pos rfl).symm
  · intro h
    refine ⟨fun i a b ha hb J hJ hab y => ?_, fun i a b ha hb J hJ haJ hbJ y => ?_,
      fun i a b ha hb J hJ hbJ haJ y => ?_⟩ <;> obtain ⟨s, rfl⟩ := exists_chosen hJ <;>
      rw [h, key i a b ha hb]
    · rw [if_pos (Bool.eq_iff_iff.2 (by simpa only [mem_chosen] using hab))]
    · have h1 : s.1 a = true := by simpa [mem_chosen] using haJ
      have h2 : s.1 b = false := by simpa [mem_chosen] using hbJ
      rw [if_neg (by simp [h1, h2]), if_neg (by simp [h1, h2]), (chosen_exchange s h1 h2).1,
        add_comm]
    · have h1 : s.1 b = true := by simpa [mem_chosen] using hbJ
      have h2 : s.1 a = false := by simpa [mem_chosen] using haJ
      rw [if_neg (by simp [h1, h2]), if_pos (by simp [h1, h2]), (chosen_exchange s h1 h2).2]

end Published3.Links.ExchangeRules
