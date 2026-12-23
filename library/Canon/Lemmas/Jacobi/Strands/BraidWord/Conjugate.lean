/-
Images of the letters of braid words that are conjugate to those of a braiding pair.
-/
import Canon.Lemmas.StrandChord.BraidRepStabilise
import Canon.Lemmas.StrandChord.ClosureCyclic
import Canon.Lemmas.StrandChord.MarkovValue

/-!
# Letters conjugate to the generators of a braiding pair

Suppose that the letters on `n + 1` strands are, for a series `E (n + 1)`, those on `n` strands
with one more strand conjugated by `E (n + 1)`, except for the two letters at the last place,
which are the generators of the braiding pair conjugated by `E n`, with one more strand, times
`E (n + 1)`.  Then all letters on `n` strands are the generators conjugated by one series, so
the product along a word is the image of the word conjugated by it, and so has the same closure.

## Main definitions

* `StrandChord.BraidRep.Semi`: the semidirect product of the units and the permutations.
* `StrandChord.BraidRep.chain`: the conjugating series.

## Main results

* `StrandChord.BraidRep.letter_eq_conj`, `StrandChord.BraidRep.wordProd_eq_conj`

This file contains lemmas and auxiliary definitions only.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

namespace BraidRep

variable (R : Type*) [CommRing R]

/-- The semidirect product of the units of the chord diagrams on `n` strands and the
permutations. -/
abbrev Semi (n : ℕ) : Type _ :=
  (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n)

variable {R} (E : ∀ n, (CompletedChordAlgebra R (Fin n))ˣ)

/-- The product of the series `E m`, each with the missing strands added last. -/
noncomputable def chain : ∀ n, (CompletedChordAlgebra R (Fin n))ˣ
  | 0 => 1
  | n + 1 => pullU R (addLast n) (chain n) * E (n + 1)

variable {Φ : (CompletedChordAlgebra R (Fin 3))ˣ} {r : (CompletedChordAlgebra R (Fin 2))ˣ}
  (h : IsBraidingPair R Φ r)

/-- The generator to the power of the sign of a letter. -/
noncomputable def signedGen {n : ℕ} (a : Fin (n - 1) × Bool) : Semi R n :=
  cond a.2 (braidRepOfPair h n (σ a.1)) (braidRepOfPair h n (σ a.1))⁻¹

/-- A signed generator is the image of its letter. -/
theorem signedGen_eq {n : ℕ} (a : Fin (n - 1) × Bool) :
    signedGen h a = braidRepOfPair h n (BraidGroup.mk n (FreeGroup.mk [a])) := by
  obtain ⟨i, b⟩ := a
  cases b
  · rw [signedGen, cond_false, ← map_inv]; rfl
  · rfl

/-- The permutation of a signed generator. -/
theorem right_signedGen {n : ℕ} (a : Fin (n - 1) × Bool) :
    (signedGen h a).right = adjSwap n a.1 := by
  obtain ⟨i, b⟩ := a
  cases b
  · rw [signedGen, cond_false, SemidirectProduct.inv_right, right_braidRepOfPair, toPerm_σ]
    exact Equiv.swap_inv _ _
  · rw [signedGen, cond_true, right_braidRepOfPair, toPerm_σ]

/-- Adding a last strand to a signed generator. -/
theorem left_signedGen_succ {n : ℕ} (a : Fin (n - 1) × Bool) (i : Fin (n + 1 - 1))
    (hi : i.val = a.1.val) :
    (signedGen h (n := n + 1) (i, a.2)).left =
      pullU R (addLast n) (signedGen h a).left := by
  obtain ⟨j, b⟩ := a
  have hij : inclSucc n (σ j) = σ i := by
    rw [inclSucc_σ]
    congr 1
    exact Fin.ext hi.symm
  have hkey : ∀ β, (braidRepOfPair h (n + 1) (inclSucc n β)).left =
      pullU R (addLast n) (braidRepOfPair h n β).left := left_braidRepOfPair_inclSucc h n
  cases b
  · have := hkey (σ j)⁻¹
    rw [map_inv (inclSucc n), hij] at this
    simpa [signedGen] using this
  · have := hkey (σ j)
    rw [hij] at this
    simpa [signedGen] using this

/-- The conjugate of an element by a unit. -/
noncomputable def conjBy {n : ℕ} (u : (CompletedChordAlgebra R (Fin n))ˣ) (g : Semi R n) :
    Semi R n :=
  (inl u)⁻¹ * g * inl u

/-- Conjugating twice. -/
theorem conjBy_conjBy {n : ℕ} (u v : (CompletedChordAlgebra R (Fin n))ˣ) (g : Semi R n) :
    conjBy v (conjBy u g) = conjBy (u * v) g := by
  simp only [conjBy, map_mul, mul_inv_rev, mul_assoc]

/-- The left part of a conjugate. -/
theorem left_conjBy {n : ℕ} (u : (CompletedChordAlgebra R (Fin n))ˣ) (g : Semi R n) :
    (conjBy u g).left = u⁻¹ * g.left * permAut R (Fin n) g.right u := by
  simp [conjBy]

/-- The permutation of a conjugate. -/
theorem right_conjBy {n : ℕ} (u : (CompletedChordAlgebra R (Fin n))ˣ) (g : Semi R n) :
    (conjBy u g).right = g.right := by
  simp [conjBy]

/-- A series with two missing strands added last commutes with the generators at the last
place. -/
theorem conjBy_addLast_addLast {m : ℕ} (x : (CompletedChordAlgebra R (Fin m))ˣ) (b : Bool) :
    conjBy (pullU R (addLast (m + 1)) (pullU R (addLast m) x))
        (signedGen h (n := m + 2) (⟨m, by omega⟩, b)) =
      signedGen h (n := m + 2) (⟨m, by omega⟩, b) := by
  set e : Fin (m + 2) → Option (Fin m) := fun c => (addLast (m + 1) c).bind (addLast m) with he
  have hx : pullU R (addLast (m + 1)) (pullU R (addLast m) x) = pullU R e x := pullU_pullU R _ _ x
  have hnone : ∀ c : Fin (m + 2), ¬c.val < m → e c = none := fun c hlt => by
    by_cases h1 : c.val < m + 1
    · simp only [he, addLast]
      rw [dif_pos h1]
      exact dif_neg hlt
    · simp only [he, addLast]
      rw [dif_neg h1]
      rfl
  have hval : ∀ c, e c ≠ none → c.val < m := fun c hc => by
    by_contra hlt
    exact hc (hnone c hlt)
  have h1 : Commute (inl (pullU R e x) : Semi R (m + 2)) (inl (pullU R (cab (m + 2) m) Φ)) := by
    refine ((commute_pullU_pullU_of_fibre R (cab (m + 2) m) e 0 (fun c hc => ?_) Φ x).symm).map inl
    have := hval c hc
    simp [cab, this]
  have h2 : Commute (inl (pullU R e x) : Semi R (m + 2))
      (inl (pullU R (pair (m + 2) m) r) * inr (adjSwap (m + 2) ⟨m, by omega⟩)) := by
    refine commute_inl_mul_inr (commute_pullU_pullU_of_disjoint R _ _ (fun c => ?_) x r)
      (permAut_pullU_eq R _ _ _ (fun c => ?_) x)
    · by_cases hc : e c = none
      · exact Or.inl hc
      · have hlt := hval c hc
        exact Or.inr (by simp only [pair]; rw [if_neg (by omega), if_neg (by omega)])
    · by_cases hlt : c.val < m
      · congr 1
        apply Fin.ext
        rw [adjSwap_symm_apply]
        split_ifs <;> simp_all
      · rw [hnone c hlt, hnone _ (by rw [adjSwap_symm_apply]; split_ifs <;> simp_all)]
  have h3 : Commute (inl (pullU R e x) : Semi R (m + 2))
      (signedGen h (n := m + 2) (⟨m, by omega⟩, b)) := by
    have hg : Commute (inl (pullU R e x) : Semi R (m + 2))
        (gen Φ r (m + 2) ⟨m, by omega⟩) :=
      (h1.inv_right.mul_right h2).mul_right h1
    cases b
    · simpa [signedGen] using hg.inv_right
    · simpa [signedGen] using hg
  rw [hx, conjBy, mul_assoc, ← h3.eq, inv_mul_cancel_left]

variable (L : ∀ n, Fin (n - 1) × Bool → Semi R n)
  (hfirst : ∀ n (a : Fin (n - 1) × Bool) (i : Fin (n + 1 - 1)), i.val = a.1.val →
    L (n + 1) (i, a.2) = conjBy (E (n + 1))
      (inl (pullU R (addLast n) (L n a).left) * inr (adjSwap (n + 1) i)))
  (hlast : ∀ m b, L (m + 2) (⟨m, by omega⟩, b) =
    conjBy (pullU R (addLast (m + 1)) (E (m + 1)) * E (m + 2))
      (signedGen h (n := m + 2) (⟨m, by omega⟩, b)))

include hfirst hlast in
/-- **Every letter is a generator conjugated by the chain.** -/
theorem letter_eq_conj : ∀ n (a : Fin (n - 1) × Bool), L n a = conjBy (chain E n) (signedGen h a)
  | 0, a => absurd a.1.isLt (by omega)
  | 1, a => absurd a.1.isLt (by omega)
  | m + 2, ⟨i, b⟩ => by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt : i.val ≤ m) with hi | hi
    · have hrec := letter_eq_conj (m + 1) (⟨i.val, by omega⟩, b)
      have key : (inl (pullU R (addLast (m + 1)) (L (m + 1) (⟨i.val, by omega⟩, b)).left) *
            inr (adjSwap (m + 2) i) : Semi R (m + 2)) =
          conjBy (pullU R (addLast (m + 1)) (chain E (m + 1))) (signedGen h (i, b)) := by
        apply SemidirectProduct.ext
        · rw [left_conjBy, right_signedGen,
            left_signedGen_succ h ((⟨i.val, by omega⟩ : Fin (m + 1 - 1)), b) i rfl, hrec,
            left_conjBy, right_signedGen,
            permAut_pullU_of_comp (addLast (m + 1)) (adjSwap (m + 2) i)
              (adjSwap (m + 1) ⟨i.val, by omega⟩) ?_]
          · simp
          · intro c
            have := addLast_toPerm (m + 1) (σ (⟨i.val, by omega⟩ : Fin (m + 1 - 1))) c
            rwa [inclSucc_σ, toPerm_σ, toPerm_σ] at this
        · rw [right_conjBy, right_signedGen]
          simp
      rw [hfirst (m + 1) (⟨i.val, by omega⟩, b) i rfl, key, conjBy_conjBy]
      rfl
    · obtain rfl : i = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 2 - 1)) := Fin.ext hi
      rw [hlast, show chain E (m + 2) =
          pullU R (addLast (m + 1)) (pullU R (addLast m) (chain E m)) *
          (pullU R (addLast (m + 1)) (E (m + 1)) * E (m + 2)) by
        rw [chain, chain, map_mul, mul_assoc],
        ← conjBy_conjBy (pullU R (addLast (m + 1)) (pullU R (addLast m) (chain E m))),
        conjBy_addLast_addLast h]

include hfirst hlast in
/-- **The product along a word is the image of the word conjugated by the chain.** -/
theorem wordProd_eq_conj (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (w.map (L n)).prod =
      conjBy (chain E n) (braidRepOfPair h n (BraidGroup.mk n (FreeGroup.mk w))) := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil,
      show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl]
    simp [conjBy]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, letter_eq_conj E h L hfirst hlast n a,
      show BraidGroup.mk n (FreeGroup.mk (a :: w)) =
        BraidGroup.mk n (FreeGroup.mk [a]) * BraidGroup.mk n (FreeGroup.mk w) by
        rw [← map_mul, FreeGroup.mul_mk, List.singleton_append],
      map_mul, ← signedGen_eq]
    simp only [conjBy, mul_assoc, mul_inv_cancel_left]

end BraidRep

end StrandChord
