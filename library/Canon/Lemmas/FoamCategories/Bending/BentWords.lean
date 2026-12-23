/-
The words and projectors of the bent squares.
-/
import Canon.Lemmas.FoamCategories.Bending.CapFoams

/-!
# The words of the bent squares

The squares `E F`, `F E` and the identity at the uprights `A + 1`, `B + 1` are the retracts of the
ladders of three words in two colours. This file gives the words and names their strands.

* `FoamCat.bentNames`, `FoamCat.bentColour`: names of the strands and their colours.
* `FoamCat.exists_naming_of_word`: the naming of the strands of a word.
* `FoamCat.exists_bentNamings`: the namings of the three words by the same names.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands MvPolynomial

noncomputable section

namespace FoamCat

/-- A naming of the strands of a word from a list of distinct names of the right colours. -/
theorem exists_naming_of_word {I : Type*} {Λ : Type*} [Fintype Λ] {col : Λ → I}
    {ν : Multiset I} {y : List I} (hy : (y : Multiset I) = ν) (w : ℕ → Λ)
    (hcard : Fintype.card Λ = y.length) (hinj : Set.InjOn w (Set.Iio y.length))
    (hcol : ∀ p (h : p < y.length), y[p] = col (w p)) :
    ∃ e : Naming ν col, (∀ p, e.name p = w p) ∧ e.seq = Seq.ofWord y hy := by
  have hc : Multiset.card ν = y.length := card_of_word hy
  have hb : Function.Bijective fun p : Fin (Multiset.card ν) => w p := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q h => Fin.ext (hinj
      (Set.mem_Iio.2 (hc ▸ p.2)) (Set.mem_Iio.2 (hc ▸ q.2)) h), ?_⟩
    rw [Fintype.card_fin, hc, hcard]
  have hseq : col ∘ Equiv.ofBijective _ hb = (Seq.ofWord y hy).1 :=
    funext fun p => (hcol p (hc ▸ p.2)).symm
  exact ⟨⟨Equiv.ofBijective _ hb, hseq ▸ (Seq.ofWord y hy).2⟩, fun _ => rfl,
    Subtype.ext hseq⟩

variable (A B : ℕ)

/-- The names of the strands: `A + 1` of the colour `0` and then `B + 1` of the colour `1`. -/
def bentColour : Fin (A + 1 + (B + 1)) → Fin 2 :=
  fun i => if i.1 < A + 1 then 0 else 1

/-- The name number `i`, wrapped round. -/
def bentNames (i : ℕ) : Fin (A + 1 + (B + 1)) :=
  ⟨i % (A + 1 + (B + 1)), Nat.mod_lt _ (by omega)⟩

variable {A B}

/-- The colour of a name. -/
theorem bentColour_bentNames {i : ℕ} (h : i < A + 1 + (B + 1)) :
    bentColour A B (bentNames A B i) = if i < A + 1 then 0 else 1 := by
  simp [bentColour, bentNames, Nat.mod_eq_of_lt h]

/-- Names below the number of strands are distinct. -/
theorem bentNames_inj {i j : ℕ} (hi : i < A + 1 + (B + 1)) (hj : j < A + 1 + (B + 1))
    (h : bentNames A B i = bentNames A B j) : i = j := by
  simpa [bentNames, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h

/-- The two blocks of names. -/
theorem isBlockPair_bentNames :
    IsBlockPair (bentNames A B) (fun j => bentNames A B (A + 1 + j)) (A + 1) (B + 1) where
  left _ hi _ hj h := bentNames_inj (by omega) (by omega) h
  right i hi j hj h := by
    have := bentNames_inj (A := A) (B := B) (by omega) (by omega) h
    omega
  disjoint i hi j hj h := by
    have := bentNames_inj (A := A) (B := B) (by omega) (by omega) h
    omega

variable (A B)

/-- The multiset of the letters of the three words. -/
abbrev bentLetters : Multiset (Fin 2) :=
  ((List.replicate (B + 1) (1 : Fin 2) ++ List.replicate (A + 1) 0 : List (Fin 2)) :
    Multiset (Fin 2))

/-- The word of `E F`. -/
def splitBent : WordOf (bentLetters A B) :=
  ⟨0 :: (List.replicate (B + 1) 1 ++ List.replicate A 0), by
    refine Multiset.coe_eq_coe.2 ?_
    rw [List.replicate_succ (n := A)]
    exact List.perm_middle.symm⟩

/-- The word of `F E`. -/
def backBent : WordOf (bentLetters A B) :=
  ⟨List.replicate B 1 ++ (List.replicate (A + 1) 0 ++ [1]), by
    refine Multiset.coe_eq_coe.2 ?_
    rw [List.replicate_succ' (n := B), List.append_assoc]
    exact (List.perm_append_singleton _ _).append_left _⟩

/-- The word of the identity. -/
def weightBent : WordOf (bentLetters A B) :=
  ⟨List.replicate (B + 1) 1 ++ List.replicate (A + 1) 0, rfl⟩

/-- Namings of the three words by the same names, as the bent squares want them. -/
theorem exists_bentNamings :
    ∃ (eS eB eW : Naming (bentLetters A B) (bentColour A B)) (wS wB wW : ℕ → Fin (A + 1 + (B + 1))),
      IsSplitWord eS (bentNames A B) (fun j => bentNames A B (A + 1 + j)) (A + 1) (B + 1) ∧
      IsBackWord eB (bentNames A B) (fun j => bentNames A B (A + 1 + j)) (A + 1) (B + 1) ∧
      IsWeightWord eW (bentNames A B) (fun j => bentNames A B (A + 1 + j)) (A + 1) (B + 1) ∧
      (∀ p, eS.name p = wS p) ∧ eS.seq = Seq.ofWord (splitBent A B).1 (splitBent A B).2 ∧
      (∀ p ∈ splitBlocks (A + 1) (B + 1), bentColour A B (wS p) = bentColour A B (wS (p + 1))) ∧
      (∀ p, eB.name p = wB p) ∧ eB.seq = Seq.ofWord (backBent A B).1 (backBent A B).2 ∧
      (∀ p ∈ backBlocks (A + 1) (B + 1), bentColour A B (wB p) = bentColour A B (wB (p + 1))) ∧
      (∀ p, eW.name p = wW p) ∧ eW.seq = Seq.ofWord (weightBent A B).1 (weightBent A B).2 ∧
      ∀ p ∈ weightBlocks (A + 1) (B + 1), bentColour A B (wW p) = bentColour A B (wW (p + 1)) := by
  let N := A + 1 + (B + 1)
  let x := bentNames A B
  let y := fun j => bentNames A B (A + 1 + j)
  let wS : ℕ → Fin N := fun p => if p = 0 then x 0 else if p ≤ B + 1 then y (B + 1 - p)
    else x (p - (B + 1))
  let wB : ℕ → Fin N := fun p => if p + 1 < B + 1 then y (B + 1 - 1 - p)
    else if p + 1 < N then x (p + 1 - (B + 1)) else y 0
  let wW : ℕ → Fin N := fun p => if p < B + 1 then y (B + 1 - 1 - p) else x (p - (B + 1))
  have lS : (splitBent A B).1.length = N := by simp [splitBent, N]; omega
  have lB : (backBent A B).1.length = N := by simp [backBent, N]; omega
  have lW : (weightBent A B).1.length = N := by simp [weightBent, N]; omega
  have hN : N = A + 1 + (B + 1) := rfl
  have cS : ∀ p < N, bentColour A B (wS p) = if p = 0 ∨ B + 1 < p then 0 else 1 := by
    intro p hp
    simp only [wS, x, y, N] at hp ⊢
    split_ifs with h₁ h₂ h₃ h₄ <;>
      (rw [bentColour_bentNames (by omega)]; split_ifs <;> first | rfl | omega)
  have cB : ∀ p < N, bentColour A B (wB p) =
      if B ≤ p ∧ p + 1 < N then 0 else 1 := by
    intro p hp
    simp only [wB, x, y, N] at hp ⊢
    split_ifs with h₁ h₂ h₃ h₄ <;>
      (rw [bentColour_bentNames (by omega)]; split_ifs <;> first | rfl | omega)
  have cW : ∀ p < N, bentColour A B (wW p) = if p < B + 1 then 1 else 0 := by
    intro p hp
    simp only [wW, x, y, N] at hp ⊢
    split_ifs with h₁ <;> (rw [bentColour_bentNames (by omega)]; split_ifs <;> first | rfl | omega)
  obtain ⟨eS, nS, sS⟩ := exists_naming_of_word (col := bentColour A B) (splitBent A B).2 wS
    (by simp [lS, N]) (fun p hp q hq h => by
      rw [lS, Set.mem_Iio] at hp hq
      simp only [wS, x, y, N] at h hp hq
      split_ifs at h <;> (have := bentNames_inj (A := A) (B := B) (by omega) (by omega) h; omega))
    (fun p hp => by
      rw [cS p (lS ▸ hp)]
      rcases p with _ | p
      · simp [splitBent]
      · simp only [splitBent, List.getElem_cons_succ, List.getElem_append, List.length_replicate,
          List.getElem_replicate, dite_eq_ite]
        split_ifs <;> first | rfl | omega | (simp only [false_or] at *; omega))
  obtain ⟨eB, nB, sB⟩ := exists_naming_of_word (col := bentColour A B) (backBent A B).2 wB
    (by simp [lB, N]) (fun p hp q hq h => by
      rw [lB, Set.mem_Iio] at hp hq
      simp only [wB, x, y, N] at h hp hq
      split_ifs at h <;> (have := bentNames_inj (A := A) (B := B) (by omega) (by omega) h; omega))
    (fun p hp => by
      rw [cB p (lB ▸ hp)]
      have := lB ▸ hp
      simp only [backBent, List.getElem_append, List.length_replicate, List.getElem_replicate,
        List.getElem_singleton, dite_eq_ite]
      split_ifs <;> first | rfl | omega)
  obtain ⟨eW, nW, sW⟩ := exists_naming_of_word (col := bentColour A B) (weightBent A B).2 wW
    (by simp [lW, N]) (fun p hp q hq h => by
      rw [lW, Set.mem_Iio] at hp hq
      simp only [wW, x, y, N] at h hp hq
      split_ifs at h <;> (have := bentNames_inj (A := A) (B := B) (by omega) (by omega) h; omega))
    (fun p hp => by
      rw [cW p (lW ▸ hp)]
      simp only [weightBent, List.getElem_append, List.length_replicate, List.getElem_replicate,
        dite_eq_ite])
  refine ⟨eS, eB, eW, wS, wB, wW, ?_, ?_, ?_, nS, sS, ?_, nB, sB, ?_, nW, sW, ?_⟩
  · exact ⟨fun p h => (nS p).trans (if_pos h),
      fun p h h' => (nS p).trans ((if_neg (by omega)).trans (if_pos h')),
      fun p h _ => (nS p).trans ((if_neg (by omega)).trans (if_neg (by omega)))⟩
  · exact ⟨fun p h => (nB p).trans (if_pos h),
      fun p h h' => (nB p).trans ((if_neg (by omega)).trans (if_pos h')),
      fun p h => (nB p).trans ((if_neg (by omega)).trans (if_neg (by omega)))⟩
  · exact ⟨fun p h => (nW p).trans (if_pos h), fun p h _ => (nW p).trans (if_neg (by omega))⟩
  · intro p hp
    simp only [splitBlocks, Set.mem_ofPred_eq] at hp
    rw [cS p (by omega), cS (p + 1) (by omega)]
    split_ifs <;> first | rfl | omega | (simp only [false_or] at *; omega)
  · intro p hp
    simp only [backBlocks, Set.mem_ofPred_eq] at hp
    rw [cB p (by omega), cB (p + 1) (by omega)]
    split_ifs <;> first | rfl | omega
  · intro p hp
    simp only [weightBlocks, Set.mem_ofPred_eq] at hp
    rw [cW p (by omega), cW (p + 1) (by omega)]
    split_ifs <;> first | rfl | omega

end FoamCat
