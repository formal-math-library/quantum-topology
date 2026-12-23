/-
The projectors onto the symmetric part of blocks of equal colours.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockWords
import Canon.Lemmas.FoamCategories.Bending.SquareTransfer

/-!
# Projectors of blocks

The longest word of a block after a staircase of dots is the projector onto the polynomials that
are symmetric in the block.

* `FoamCat.Strands.acts_tauWord_same`: words inside blocks act by divided differences.
* `FoamCat.Strands.wordDemazure_long_stair`: the longest word takes the staircase to `1`.
* `FoamCat.Strands.isProjector_twoBlocks`: the projector of two blocks.
-/

universe u v w z

open MvPolynomial KLRAlgebra

namespace FoamCat.Strands

variable {Λ : Type*} [DecidableEq Λ] {k : Type v} [CommRing k] {v : ℕ → Λ}

/-- A factor invariant under the crossings of a word leaves its operator. -/
theorem wordDemazure_invariant_mul {l : List ℕ} {g : MvPolynomial Λ k}
    (hne : ∀ a ∈ l, v a ≠ v (a + 1))
    (hg : ∀ a ∈ l, rename (Equiv.swap (v a) (v (a + 1))) g = g) (f : MvPolynomial Λ k) :
    wordDemazure v l (g * f) = g * wordDemazure v l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [wordDemazure, LinearMap.comp_apply,
      ih (fun b hb => hne b (List.mem_cons_of_mem _ hb))
        fun b hb => hg b (List.mem_cons_of_mem _ hb)]
    exact Soergel.demazure_invariant_mul (hne a List.mem_cons_self) (hg a List.mem_cons_self) _

/-- The staircase of a block. -/
noncomputable def stairPoly (v : ℕ → Λ) (p : ℕ) : ℕ → MvPolynomial Λ k
  | 0 => 1
  | r + 1 => X (v p) ^ r * stairPoly v (p + 1) r

/-- The chain of a strand through its block is the chain of divided differences. -/
theorem wordDemazure_rightWord (p : ℕ) : ∀ r (f : MvPolynomial Λ k),
    wordDemazure v (rightWord p r) f = chain (fun i => v (p + i)) r f
  | 0, _ => rfl
  | r + 1, f => by
    simp only [rightWord, wordDemazure, chain, LinearMap.comp_apply,
      wordDemazure_rightWord p r f, Nat.add_assoc]

variable {N : ℕ} (hv : Set.InjOn v (Set.Iio N))

include hv

/-- The exchange of two positions fixes the variable of a third. -/
theorem rename_swap_X {a b q : ℕ} (ha : a < N) (hb : b < N) (hq : q < N) (h1 : q ≠ a)
    (h2 : q ≠ b) :
    rename (Equiv.swap (v a) (v b)) (X (v q) : MvPolynomial Λ k) = X (v q) := by
  rw [rename_X, Equiv.swap_apply_of_ne_of_ne (fun e => h1 (hv hq ha e)) fun e => h2 (hv hq hb e)]

/-- A staircase is fixed by the exchanges outside its block. -/
theorem rename_swap_stairPoly : ∀ {r p : ℕ} {a : ℕ}, p + r ≤ N → a + 1 < N →
    (a + 1 < p ∨ p + r ≤ a) →
    rename (Equiv.swap (v a) (v (a + 1))) (stairPoly v p r : MvPolynomial Λ k) = stairPoly v p r
  | 0, _, _, _, _, _ => map_one _
  | r + 1, p, a, hp, ha, h => by
    rw [stairPoly, map_mul, map_pow,
      rename_swap_stairPoly (p := p + 1) (by omega) ha (by omega),
      rename_swap_X hv (by omega) ha (by omega) (by omega) (by omega)]

/-- A power of the first variable through the chain of its block. -/
theorem wordDemazure_right_X_pow {p r j : ℕ} (hN : p + r < N) (hj : j ≤ r) :
    wordDemazure v (rightWord p r) (X (v p) ^ j : MvPolynomial Λ k) =
      if j = r then 1 else 0 := by
  rcases subsingleton_or_nontrivial k with h | h
  · exact Subsingleton.elim _ _
  have e := chain_eval (k := k) (fun i => v (p + i)) r (Polynomial.X ^ j)
    (fun i hi i' hi' h => by
      have := hv (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
      omega)
    fun i _ => by simp
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Nat.add_zero] at e
  rw [wordDemazure_rightWord, e, res_of_natDegree_lt (monic_blockPoly _ _)
    (by rw [natDegree_blockPoly, Polynomial.natDegree_X_pow]; omega),
    natDegree_blockPoly, Nat.add_sub_cancel, Polynomial.coeff_X_pow]
  exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

/-- **The longest word takes the staircase to `1`.** -/
theorem wordDemazure_long_stair : ∀ {r p : ℕ}, p + r ≤ N →
    wordDemazure v (longWord p r) (stairPoly v p r : MvPolynomial Λ k) = 1
  | 0, _, _ => rfl
  | r + 1, p, hN => by
    have hne : ∀ a ∈ longWord (p + 1) r, v a ≠ v (a + 1) := fun a ha =>
      ne_succ hv (by have := mem_longWord ha; omega)
    rw [← wordDemazure_right_long hv (by omega), stairPoly,
      wordDemazure_invariant_mul hne fun a ha => by
        have := mem_longWord ha
        rw [map_pow, rename_swap_X hv (by omega) (by omega) (by omega) (by omega) (by omega)],
      wordDemazure_long_stair (by omega), mul_one,
      wordDemazure_right_X_pow hv (by omega) le_rfl, if_pos rfl]

omit hv

section Elements

variable {I : Type u} {Γ : Quiver.{w} I} {ν : Multiset I} {col : Λ → I} {e : Naming ν col}

/-- Crossings inside blocks act by divided differences. -/
theorem acts_tauWord_same (hev : ∀ p : Fin (Multiset.card ν), e.name p = v p) : ∀ {l : List ℕ},
    (∀ a ∈ l, a + 1 < Multiset.card ν ∧ col (v a) = col (v (a + 1))) →
    Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) l) e e (wordDemazure v l)
  | [], _ => acts_tauWord_nil e
  | a :: l, hl => by
    obtain ⟨h1, h2⟩ := hl a List.mem_cons_self
    rw [tauWord_cons]
    exact (acts_tauWord_same hev fun b hb => hl b (List.mem_cons_of_mem _ hb)).mul
      (acts_tau_of_eq e h1 (hev _) (hev _) h2)

/-- Elements with the same operator agree on their sequence. -/
theorem mul_idem_eq_of_acts [IsDomain k] {r r' : KLRAlgebra (orientedDatum (k := k) Γ) ν}
    {e' : Naming ν col} {A B : MvPolynomial Λ k → MvPolynomial Λ k} (hr : Acts Γ r e e' A)
    (hr' : Acts Γ r' e e' B) (h : ∀ f, A f = B f) :
    r * idem (orientedDatum Γ) e.seq = r' * idem (orientedDatum Γ) e.seq :=
  mul_eq_mul_of_acts ∅ hr hr' (idem_mul_idem _ _) (by simp) fun f _ => h f

/-- **The projector of two blocks.** The longest words of two disjoint blocks after their
staircases, cut at the sequence, project onto the polynomials symmetric in both. -/
theorem isProjector_twoBlocks [IsDomain k] (hev : ∀ p : Fin (Multiset.card ν), e.name p = v p)
    {p₁ r₁ p₂ r₂ : ℕ} (h₁ : p₁ + r₁ ≤ p₂) (h₂ : p₂ + r₂ ≤ Multiset.card ν) {S : Set ℕ}
    (hS : ∀ a, a ∈ S ↔ (p₁ ≤ a ∧ a + 1 < p₁ + r₁) ∨ (p₂ ≤ a ∧ a + 1 < p₂ + r₂))
    (hcol : ∀ a ∈ S, col (v a) = col (v (a + 1)))
    {δ : KLRAlgebra (orientedDatum (k := k) Γ) ν}
    (hδ : Acts Γ δ e e fun h => stairPoly v p₁ r₁ * stairPoly v p₂ r₂ * h) :
    IsProjector e S (idem (orientedDatum Γ) e.seq *
      (tauWord (orientedDatum Γ) (longWord p₁ r₁ ++ longWord p₂ r₂) * δ *
        idem (orientedDatum Γ) e.seq)) := by
  have hv : Set.InjOn v (Set.Iio (Multiset.card ν)) := fun i hi j hj h => by
    have := e.name_injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (by rw [hev, hev]; exact h)
    simpa using congrArg Fin.val this
  have hmem : ∀ a ∈ longWord p₁ r₁ ++ longWord p₂ r₂, a ∈ S := fun a ha =>
    (hS a).2 ((List.mem_append.1 ha).imp mem_longWord mem_longWord)
  have hlt : ∀ a ∈ S, a + 1 < Multiset.card ν := fun a ha => by
    rcases (hS a).1 ha with h | h <;> omega
  have hW := acts_tauWord_same (Γ := Γ) (k := k) hev (l := longWord p₁ r₁ ++ longWord p₂ r₂)
    fun a ha => ⟨hlt a (hmem a ha), hcol a (hmem a ha)⟩
  have hP := ((((acts_idem (Γ := Γ) (k := k) e).mul (hδ.mul hW)).mul (acts_idem e)))
  have hswap : ∀ g : MvPolynomial Λ k,
      wordDemazure v (longWord p₁ r₁) (wordDemazure v (longWord p₂ r₂) g) =
        wordDemazure v (longWord p₂ r₂) (wordDemazure v (longWord p₁ r₁) g) := by
    intro g
    have : ∀ l : List ℕ, (∀ a ∈ l, p₁ ≤ a ∧ a + 1 < p₁ + r₁) →
        wordDemazure v l (wordDemazure v (longWord p₂ r₂) g) =
          wordDemazure v (longWord p₂ r₂) (wordDemazure v l g) := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons a l ih =>
        intro hl
        have := hl a List.mem_cons_self
        simp only [wordDemazure, LinearMap.comp_apply,
          ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
        exact (wordDemazure_comm hv (by omega)
          (fun b hb => by have := mem_longWord hb; omega) _).symm
    exact this _ fun a ha => mem_longWord ha
  refine ⟨⟨by rw [← mul_assoc, idem_mul_idem], fun a ha => ?_⟩, fun r hr => ?_⟩
  · have h1 := hlt a ha
    have ht := acts_tau_of_eq (Γ := Γ) (k := k) e h1 (hev _) (hev _) (hcol a ha)
    have e₁ := mul_idem_eq_of_acts (hP.mul ht) (acts_zero e e) fun f => by
      simp only [id, wordDemazure_append]
      rcases (hS a).1 ha with h | h
      · exact demazure_wordDemazure_long hv (by omega) h.1 h.2 _
      · rw [hswap]
        exact demazure_wordDemazure_long hv (by omega) h.1 h.2 _
    simpa only [mul_assoc, idem_mul_idem, zero_mul] using e₁
  · have key := mul_eq_mul_of_acts S hP (acts_idem e) hr.idem_mul
      (fun a ha hp => ⟨by simpa only [hev] using hcol a ha, hr.kill a ha⟩)
      fun f hf => by
        simp only [id, wordDemazure_append]
        have hinv : ∀ a ∈ S, rename (Equiv.swap (v a) (v (a + 1))) f = f := fun a ha => by
          have h0 := hf a ha (hlt a ha)
          rw [hev, hev] at h0
          exact swapHom_eq_of_demazure_eq_zero h0
        have hne : ∀ a ∈ S, v a ≠ v (a + 1) := fun a ha => ne_succ hv (hlt a ha)
        have hSl : ∀ a ∈ longWord p₁ r₁, a ∈ S := fun a ha =>
          hmem a (List.mem_append_left _ ha)
        have hSr : ∀ a ∈ longWord p₂ r₂, a ∈ S := fun a ha =>
          hmem a (List.mem_append_right _ ha)
        rw [mul_comm _ f, wordDemazure_invariant_mul (fun a ha => hne a (hSr a ha))
            (fun a ha => hinv a (hSr a ha)),
          wordDemazure_invariant_mul (fun a ha => hne a (hSl a ha))
            (fun a ha => hinv a (hSl a ha)),
          wordDemazure_invariant_mul (fun a ha => hne a (hSr a ha)) (fun a ha => by
            have := mem_longWord ha
            exact rename_swap_stairPoly hv (by omega) (by omega) (by omega)),
          wordDemazure_long_stair hv h₂, mul_one, wordDemazure_long_stair hv (by omega), mul_one]
    rw [key, hr.idem_mul]

end Elements

end FoamCat.Strands
