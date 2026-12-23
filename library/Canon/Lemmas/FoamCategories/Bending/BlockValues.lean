/-
Values of divided differences on a block split from its bottom.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockDrawing

/-!
# A block and a strand behind it

The last strand of a block passing to the left shifts the words of the others by one, so a
longest word may begin with the longest word of the others.

* `FoamCat.Strands.wordDemazure_left_long`: the last strand passing last.
* `FoamCat.Strands.wordDemazure_long_stair_pow`: the longest word on the staircase of all but
  the last strand times a power of the last variable.
-/

universe u v

open MvPolynomial

namespace FoamCat.Strands

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k] {v : ℕ → σ} {N : ℕ}
  (hv : Set.InjOn v (Set.Iio N))

/-- Exchanging the two variables negates a divided difference. -/
theorem demazure_swap_args {i j : σ} (h : i ≠ j) (f : MvPolynomial σ k) :
    Soergel.demazure j i f = -Soergel.demazure i j f := by
  refine Soergel.demazure_eq_of_mul_eq h.symm ?_
  rw [mul_neg, ← neg_mul, neg_sub, Soergel.demazure_spec, Equiv.swap_comm]

include hv

/-- A strand passing to the left moves the letters up by one. -/
theorem wordDemazure_left_shift {p j : ℕ} (hp : p ≤ j) : ∀ {r : ℕ}, j + 1 < p + r → p + r < N →
    ∀ f : MvPolynomial σ k,
      wordDemazure v (leftWord p r) (Soergel.demazure (v j) (v (j + 1)) f) =
        Soergel.demazure (v (j + 1)) (v (j + 1 + 1)) (wordDemazure v (leftWord p r) f) := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro hj hN f
    simp only [leftWord, wordDemazure_append, wordDemazure, LinearMap.comp_apply,
      LinearMap.id_apply]
    rcases Nat.lt_or_ge (j + 1) (p + r) with h | h
    · rw [← ih h (by omega)]
      congr 1
      have hne : ∀ i i', i < N → i' < N → i ≠ i' → v i ≠ v i' := fun i i' hi hi' hne e =>
        hne (hv (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hi') e)
      exact Soergel.demazure_comm_of_disjoint (ne_succ hv (by omega)) (ne_succ hv (by omega))
        (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
        (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega)) _
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      obtain rfl : j = p + s := by omega
      simp only [leftWord, wordDemazure_append, wordDemazure, LinearMap.comp_apply,
        LinearMap.id_apply, ← Nat.add_assoc]
      rw [demazure_braid_succ hv (by omega),
        wordDemazure_comm hv (by omega) (fun a ha => by have := mem_leftWord ha; omega)]

/-- A strand passing to the left moves a word up by one. -/
theorem wordDemazure_left_map {p r : ℕ} (hN : p + r < N) : ∀ (l : List ℕ),
    (∀ a ∈ l, p ≤ a ∧ a + 1 < p + r) → ∀ f : MvPolynomial σ k,
      wordDemazure v (leftWord p r) (wordDemazure v l f) =
        wordDemazure v (l.map (· + 1)) (wordDemazure v (leftWord p r) f)
  | [], _, _ => rfl
  | a :: l, hl, f => by
    obtain ⟨h1, h2⟩ := hl a List.mem_cons_self
    simp only [List.map_cons, wordDemazure, LinearMap.comp_apply]
    rw [wordDemazure_left_shift hv h1 h2 hN,
      wordDemazure_left_map hN l fun b hb => hl b (List.mem_cons_of_mem _ hb)]

/-- **The last strand passing after the others.** -/
theorem wordDemazure_left_long {p r : ℕ} (hN : p + r < N) (f : MvPolynomial σ k) :
    wordDemazure v (leftWord p r) (wordDemazure v (longWord p r) f) =
      wordDemazure v (longWord p (r + 1)) f := by
  rw [wordDemazure_left_map hv hN _ (fun a ha => mem_longWord ha), ← longWord_succ_start,
    longWord, wordDemazure_append]

/-- The chain of the last strand passing to the left. -/
theorem wordDemazure_leftWord : ∀ (r p : ℕ), p + r < N → ∀ f : MvPolynomial σ k,
    wordDemazure v (leftWord p r) f = (-1 : k) ^ r • chain (fun i => v (p + r - i)) r f
  | 0, _, _, f => by simp [leftWord, wordDemazure, chain]
  | r + 1, p, hN, f => by
    rw [leftWord_cons, wordDemazure, LinearMap.comp_apply,
      wordDemazure_leftWord r (p + 1) (by omega), map_smul, chain, LinearMap.comp_apply]
    simp only [show p + 1 + r = p + (r + 1) by omega, show p + (r + 1) - r = p + 1 by omega,
      Nat.add_sub_cancel]
    rw [demazure_swap_args (ne_succ hv (by omega)), pow_succ, mul_neg_one, neg_smul, smul_neg,
      neg_neg]

/-- A power of the last variable through the chain of its block. -/
theorem wordDemazure_left_X_pow {p r j : ℕ} (hN : p + r < N) (hj : j ≤ r) :
    wordDemazure v (leftWord p r) (X (v (p + r)) ^ j : MvPolynomial σ k) =
      if j = r then (-1 : k) ^ r • 1 else 0 := by
  rcases subsingleton_or_nontrivial k with h | h
  · exact Subsingleton.elim _ _
  have e := chain_eval (k := k) (fun i => v (p + r - i)) r (Polynomial.X ^ j)
    (fun i hi i' hi' h => by
      have := hv (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
      omega)
    fun i _ => by simp
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Nat.sub_zero] at e
  rw [wordDemazure_leftWord hv r p hN, e, res_of_natDegree_lt (monic_blockPoly _ _)
    (by rw [natDegree_blockPoly, Polynomial.natDegree_X_pow]; omega),
    natDegree_blockPoly, Nat.add_sub_cancel, Polynomial.coeff_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | omega | simp

/-- A polynomial of the longest word of a block is invariant in the block. -/
theorem rename_swap_wordDemazure_long {p r a : ℕ} (hN : p + r ≤ N)
    (ha : a ∈ longWord p r) (f : MvPolynomial σ k) :
    rename (Equiv.swap (v a) (v (a + 1))) (wordDemazure v (longWord p r) f) =
      wordDemazure v (longWord p r) f := by
  obtain ⟨h1, h2⟩ := mem_longWord ha
  exact swapHom_eq_of_demazure_eq_zero (demazure_wordDemazure_long hv hN h1 h2 f)

/-- The longest word is linear over its values. -/
theorem wordDemazure_long_mul_long {p r : ℕ} (hN : p + r ≤ N) (g f : MvPolynomial σ k) :
    wordDemazure v (longWord p r) (g * wordDemazure v (longWord p r) f) =
      wordDemazure v (longWord p r) g * wordDemazure v (longWord p r) f := by
  rw [mul_comm g, wordDemazure_invariant_mul (v := v)
    (fun a ha => ne_succ hv (by have := mem_longWord ha; omega))
    (fun a ha => rename_swap_wordDemazure_long hv hN ha f), mul_comm]

/-- **The longest word on the staircase of all but the last strand times a power of the last
variable.** -/
theorem wordDemazure_long_stair_pow {p r j : ℕ} (hN : p + r < N) (hj : j ≤ r) :
    wordDemazure v (longWord p (r + 1))
        (stairPoly v p r * X (v (p + r)) ^ j : MvPolynomial σ k) =
      if j = r then (-1 : k) ^ r • 1 else 0 := by
  rw [← wordDemazure_left_long hv hN, mul_comm, wordDemazure_invariant_mul (v := v)
    (fun a ha => ne_succ hv (by have := mem_longWord ha; omega)) (fun a ha => by
      have := mem_longWord ha
      rw [map_pow, rename_swap_X hv (by omega) (by omega) (by omega) (by omega) (by omega)]),
    wordDemazure_long_stair hv (by omega), mul_one, wordDemazure_left_X_pow hv hN hj]

end FoamCat.Strands
