/-
Powers of a product of two letters are not conjugate to their inverses.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Mathlib.Tactic.Linarith

/-!
# Counting a letter in a free product

The number of letters equal to a given one, less the number of its inverses, changes by a bounded
amount when a reduced word is multiplied on either side. So it is nearly a class function, and a
power of a product of two letters, one of which is not its own inverse, is conjugate to its
inverse only when it is trivial.

## Main results

* `Monoid.CoprodI.abs_letterCount_conj_sub_le`
* `Monoid.CoprodI.eq_zero_of_conj_zpow_eq_inv`
-/

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [DecidableEq ι]
  [∀ i, DecidableEq (G i)]

/-- The number of letters `e` less the number of letters `e⁻¹` in the reduced word. -/
def letterCount (i : ι) (e : G i) (g : CoprodI G) : ℤ :=
  ((g • (Word.empty : Word G)).toList.count ⟨i, e⟩ : ℤ) -
    (g • (Word.empty : Word G)).toList.count ⟨i, e⁻¹⟩

/-- A letter changes the number of occurrences of any letter by at most one. -/
theorem Word.abs_count_of_smul_sub_le {j : ι} (m : G j) (w : Word G) (l : Σ i, G i) :
    |((of m • w).toList.count l : ℤ) - w.toList.count l| ≤ 1 := by
  have key : ∀ p : Pair G j, p.tail = (equivPair j w).tail →
      ((rcons p).toList.count l : ℤ) - (equivPair j w).tail.toList.count l ∈ Set.Icc 0 1 := by
    rintro ⟨a, t, ht⟩ hp
    dsimp only at hp
    subst hp
    rw [rcons]
    split_ifs
    · simp
    · simp only [cons, List.count_cons]
      split_ifs <;> simp
  have h₁ := key _ (rfl : (equivPair j w).tail = _)
  have h₂ := key { equivPair j w with head := m * (equivPair j w).head } rfl
  rw [show rcons (equivPair j w) = w from (equivPair j).symm_apply_apply w] at h₁
  rw [← of_smul_def] at h₂
  rw [Set.mem_Icc] at h₁ h₂
  rw [abs_le]
  omega

/-- An element changes the count of a letter by at most twice its length. -/
theorem abs_letterCount_mul_sub_le (i : ι) (e : G i) (g h : CoprodI G) :
    |letterCount i e (g * h) - letterCount i e h| ≤ 2 * syllableLength g := by
  obtain ⟨v, rfl⟩ : ∃ v : Word G, v.prod = g := ⟨_, Word.equiv.symm_apply_apply g⟩
  rw [syllableLength, Word.prod_smul_empty]
  induction v using Word.consRecOn with
  | empty => simp
  | cons j m v h1 h2 ih =>
    rw [Word.prod_cons, mul_assoc]
    have ha := Word.abs_count_of_smul_sub_le m ((v.prod * h) • Word.empty) ⟨i, e⟩
    have hb := Word.abs_count_of_smul_sub_le m ((v.prod * h) • Word.empty) ⟨i, e⁻¹⟩
    simp only [letterCount, mul_smul] at ih ha hb ⊢
    rw [abs_le] at ih ha hb ⊢
    simp only [Word.cons, List.length_cons]
    push_cast
    omega

theorem letterCount_inv (i : ι) (e : G i) (g : CoprodI G) :
    letterCount i e g⁻¹ = - letterCount i e g := by
  have key : ∀ a : G i, (g⁻¹ • (Word.empty : Word G)).toList.count ⟨i, a⟩ =
      (g • (Word.empty : Word G)).toList.count ⟨i, a⁻¹⟩ := by
    intro a
    have hinj : Function.Injective fun l : Σ i, G i => (⟨l.1, l.2⁻¹⟩ : Σ i, G i) := by
      rintro ⟨x, u⟩ ⟨y, v⟩ huv
      obtain ⟨rfl, huv⟩ := Sigma.mk.inj_iff.1 huv
      exact congrArg _ (inv_injective (eq_of_heq huv))
    rw [Word.toList_inv_smul_empty, List.count_reverse]
    conv_lhs => rw [show (⟨i, a⟩ : Σ i, G i) = (fun l : Σ i, G i => ⟨l.1, l.2⁻¹⟩) ⟨i, a⁻¹⟩ by
      simp]
    exact List.count_map_of_injective _ _ hinj _
  simp only [letterCount, key, inv_inv]
  omega

/-- The count of a letter is nearly a class function. -/
theorem abs_letterCount_conj_sub_le (i : ι) (e : G i) (u g : CoprodI G) :
    |letterCount i e (u * g * u⁻¹) - letterCount i e g| ≤ 4 * syllableLength u := by
  have h₁ := abs_letterCount_mul_sub_le i e u (g * u⁻¹)
  have h₂ := abs_letterCount_mul_sub_le i e u g⁻¹
  rw [show u * g⁻¹ = (g * u⁻¹)⁻¹ by group, letterCount_inv, letterCount_inv] at h₂
  rw [← mul_assoc] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  omega

/-- A non-trivial power of a product of two letters, the first not its own inverse, is not
conjugate to its inverse. -/
theorem eq_zero_of_conj_zpow_eq_inv {i j : ι} (hij : i ≠ j) {e : G i} {e' : G j} (he : e⁻¹ ≠ e)
    (he' : e' ≠ 1) {n : ℤ} {u : CoprodI G}
    (h : u * (of e * of e') ^ n * u⁻¹ = (of e * of e') ^ (-n)) : n = 0 := by
  have he1 : e ≠ 1 := fun h => he (by rw [h, inv_one])
  by_contra hn
  let w := (NeWord.singleton e he1).append hij (NeWord.singleton e' he')
  have hw : w.prod = of e * of e' := by simp [w]
  -- the count on a power
  have hcount : ∀ k : ℕ, letterCount i e ((of e * of e') ^ k) = k := by
    intro k
    have hs : ∀ k : ℕ, ∃ v : Word G, v.prod = (of e * of e') ^ k ∧
        v.toList = (List.replicate k w.toList).flatten := by
      intro k
      induction k with
      | zero => exact ⟨Word.empty, by simp, rfl⟩
      | succ k ih =>
        obtain ⟨v, hv, hl⟩ := ih
        refine ⟨⟨w.toList ++ v.toList, ?_, ?_⟩, ?_, ?_⟩
        · exact fun x hx => (List.mem_append.1 hx).elim (w.toWord.ne_one x) (v.ne_one x)
        · refine List.isChain_append.2 ⟨w.toWord.chain_ne, v.chain_ne, fun a ha b hb => ?_⟩
          rw [hl] at hb
          cases k with
          | zero => simp at hb
          | succ k =>
            simp [w, List.replicate_succ] at ha hb
            obtain rfl := ha
            obtain rfl := hb
            exact hij.symm
        · calc _ = w.prod * v.prod := by simp [Word.prod, NeWord.prod, NeWord.toWord]
            _ = _ := by rw [hw, hv, ← pow_succ']
        · simp [hl, List.replicate_succ]
    obtain ⟨v, hv, hl⟩ := hs k
    rw [letterCount, ← hv, Word.prod_smul_empty, hl, List.count_flatten, List.count_flatten,
      List.map_replicate, List.map_replicate, List.sum_replicate, List.sum_replicate]
    simp [w, he.symm, hij.symm]
  have hz : ∀ k : ℤ, letterCount i e ((of e * of e') ^ k) = k := by
    intro k
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, hcount]
    · rw [zpow_neg, zpow_natCast, letterCount_inv, hcount]
  set N : ℕ := 4 * syllableLength u + 1 with hN
  have h' : u * (of e * of e') ^ (n * N) * u⁻¹ = (of e * of e') ^ (-(n * N)) := by
    rw [← neg_mul, zpow_mul, zpow_mul, ← h, conj_zpow]
  have := abs_letterCount_conj_sub_le i e u ((of e * of e') ^ (n * N))
  rw [h', hz, hz, show -(n * (N : ℤ)) - n * N = -2 * n * N by ring, abs_mul, abs_mul,
    abs_neg, abs_two, Nat.abs_cast] at this
  have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  have h2 : (N : ℤ) = 4 * syllableLength u + 1 := by rw [hN]; push_cast; rfl
  nlinarith

end Monoid.CoprodI
