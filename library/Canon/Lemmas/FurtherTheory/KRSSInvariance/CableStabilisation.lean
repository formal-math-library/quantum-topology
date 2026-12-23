import Canon.Lemmas.FurtherTheory.KRSSInvariance.CableClosing
import Canon.Lemmas.FoamCategories.KRSS.ColouredFinite

/-!
# Stabilisation in every colour and every Hochschild degree

Let the permutation of the word `a b` on `n` strands be one cycle. In every colour `r` and in
every tridegree, the reduced coloured homology of `a σ_n^± b` on `n + 1` strands is that of `a b`,
moved by `(r², 0, -r²)` for the positive and by `(4r - r², -r, r² - r)` for the negative crossing,
and the monomials do not change.

## Main results

* `FurtherTheory.reducedBlockHomology_middleStabilisation`.
* `FurtherTheory.colouredMonomial_middleStabilisation`.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers Garside Braid
  Braid.BraidGroup FoamCat

/-- The move of the tridegree by a stabilisation in the colour `r`. -/
def stabilisationShift (r : ℕ) (e : Bool) : ℤ × ℤ × ℤ :=
  if e then ((r : ℤ) ^ 2, 0, -(r : ℤ) ^ 2)
  else (4 * (r : ℤ) - (r : ℤ) ^ 2, -(r : ℤ), (r : ℤ) ^ 2 - (r : ℤ))

/-- Adding variables in two steps is adding them at once. -/
theorem extendTo_extendTo {k : Type} [CommRing k] {r n N : ℕ} (L : BimoduleComplex k r)
    (h : r ≤ n) (h' : n ≤ N) : (L.extendTo n).extendTo N = L.extendTo N := by
  induction N, h' using Nat.le_induction with
  | base => rw [extendTo_self]
  | succ N hN ih => rw [extendTo_succ _ hN, ih, extendTo_succ _ (h.trans hN)]

/-- The run on the last strands that closing a cable leaves, as a word inside a block. -/
def closingTwist (l : ℕ) (e : Bool) : List (ℕ × Bool) :=
  if e then runPower 0 l (l + 1) else invWord (runPower 0 l (l + 1))

/-- The letters of the closing twist stay inside the block of `l + 1` strands. -/
theorem lt_of_mem_closingTwist {l : ℕ} {e : Bool} {x : ℕ × Bool} (hx : x ∈ closingTwist l e) :
    x.1 + 1 < l + 1 := by
  cases e
  · obtain ⟨y, hy, h⟩ := exists_mem_of_mem_invWord (u := runPower 0 l (l + 1)) hx
    have := runPower_bound hy
    omega
  · have := runPower_bound (p := 0) (l := l) (t := l + 1) hx
    omega

/-- The closing twist moved to the strands from `p` on is the run there, or its inverse. -/
theorem shiftWord_closingTwist (l p : ℕ) (e : Bool) :
    shiftWord p (closingTwist l e) =
      if e then runPower p l (l + 1) else invWord (runPower p l (l + 1)) := by
  cases e <;>
    simp [closingTwist, runPower, shiftWord, invWord, risingNat, List.map_flatten, List.map_map,
      List.map_reverse, Function.comp_def, Nat.add_comm]

/-- The exponent sum of the closing twist is `±(l + 1) l`. -/
theorem wordExp_closingTwist (l : ℕ) (e : Bool) :
    wordExp (word (l + 1) (closingTwist l e)) =
      if e then ((l + 1 : ℕ) : ℤ) * l else -(((l + 1 : ℕ) : ℤ) * l) := by
  rw [wordExp_word_eq_sum fun x hx => lt_of_mem_closingTwist hx]
  cases e <;>
    simp [closingTwist, runPower, invWord, risingNat, List.map_flatten, List.map_map,
      List.map_reverse, Function.comp_def, mul_comm]

/-- **Stabilisation inside a word, in every colour.** For words `a`, `b` on `n` strands such that
the permutation of `a b` is one cycle, the reduced coloured homology of `a σ_n^± b` on `n + 1`
strands is that of `a b` moved by `FurtherTheory.stabilisationShift`. -/
theorem reducedBlockHomology_middleStabilisation {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (u v : List (Fin (n - 1) × Bool)) (huv : ∀ i j : Fin n, (strandPerm (u ++ v)).SameCycle i j)
    (e : Bool) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex K r
        (addStrand u ++ ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) :: addStrand v)) r a j b ≃ₗ[ℚ]
      ReducedBlockHomology (colouredComplex K r (u ++ v)) r (a + (stabilisationShift r e).1)
        (j + (stabilisationShift r e).2.1) (b + (stabilisationShift r e).2.2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  obtain ⟨K', hK', hfree⟩ := exists_isSymmetrizerFamily ℚ
  set x : Fin (m + 1 + 1 - 1) := ⟨m + 1 - 1, by omega⟩ with hx
  obtain ⟨e₀⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hK hK' hr
    (n := m + 1 + 1) (by omega) (addStrand u ++ (x, e) :: addStrand v) a j b
  set p := m * (l + 1) with hp
  set U := (cableWord (l + 1) u).map fun x => (x.1.val, x.2) with hUdef
  set G := (cableWord (l + 1) v).map fun x => (x.1.val, x.2) with hGdef
  have hsize : (m + 1) * (l + 1) = p + l + 1 := by rw [Nat.succ_mul]; omega
  have hval : ∀ y : List (Fin ((m + 1) * (l + 1) - 1) × Bool),
      ∀ z ∈ y.map (fun x => (x.1.val, x.2)), z.1 < p + l := fun y z hz => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
    have := t.1.isLt
    show t.1.val < p + l
    omega
  set C := if e then blockCrossingWord p (l + 1) (l + 1)
    else invWord (blockCrossingWord p (l + 1) (l + 1)) with hC
  have hN : (m + 1 + 1) * (l + 1) = p + l + (l + 1) + 1 := by rw [Nat.succ_mul, hsize]; omega
  have hword : BraidGroup.mk ((m + 1 + 1) * (l + 1))
      (FreeGroup.mk (cableWord (l + 1) (addStrand u ++ (x, e) :: addStrand v))) =
      BraidGroup.mk ((m + 1 + 1) * (l + 1))
        (FreeGroup.mk (word ((m + 1 + 1) * (l + 1)) (U ++ (C ++ G)))) := by
    rw [word_append, word_append, hUdef, hGdef, ← map_val_cableWord_addStrand _ u,
      ← map_val_cableWord_addStrand _ v, word_map_val, word_map_val]
    simp only [cableWord, List.flatMap_append, List.flatMap_cons, ← FreeGroup.mul_mk, map_mul,
      mk_word]
    congr 2
    cases e
    · have hinv := mk_cableWord_invRev (r := l + 1) [(x, true)]
      simp only [cableWord, FreeGroup.invRev, List.map_cons, List.map_nil, Bool.not_true,
        List.reverse_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true,
        Bool.false_eq_true, if_false] at hinv
      rw [if_neg Bool.false_ne_true, hinv, mk_cableLetter, hC,
        if_neg Bool.false_ne_true, evalWord_invWord, evalWord_blockCrossingWord,
        ArtinFamily.cableGen_def, hx]
      simp [hp, Nat.mul_comm]
    · rw [if_pos rfl, mk_cableLetter, hC, if_pos rfl, evalWord_blockCrossingWord,
        ArtinFamily.cableGen_def, hx]
      simp [hp, Nat.mul_comm]
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv
    ((rouquierEH_htpyEquiv_of_mk_eq ℚ _ _ _ hword).tensor
      (HtpyEquiv.refl ((K' (l + 1)).extendTo ((m + 1 + 1) * (l + 1))))) (l + 1) a j b
  have hB : ((K' (l + 1)).extendTo (p + l + 1)).RightFreeUpToHtpy :=
    ((hfree (l + 1)).upToHtpy).extendTo (by omega)
  have hclose : ∀ N, N = p + l + (l + 1) + 1 → ∀ N', N' = p + l + 1 → Nonempty
      (ReducedBlockHomology ((rouquierEH ℚ N (word N (U ++ (C ++ G)))).tensor
          ((K' (l + 1)).extendTo N)) (l + 1) a j b ≃ₗ[ℚ]
        ReducedBlockHomology
          ((rouquierEH ℚ N' (word N' (U ++ (shiftWord p (closingTwist l e) ++ G)))).tensor
            ((K' (l + 1)).extendTo N')) (l + 1)
          (a + (if e then ((l + 1 : ℕ) : ℤ) else 3 * ((l + 1 : ℕ) : ℤ)))
          (j + (if e then 0 else -((l + 1 : ℕ) : ℤ)))
          (b + (if e then -((l + 1 : ℕ) : ℤ) else 0))) := by
    rintro N rfl N' rfl
    rw [← extendTo_extendTo _ (show l + 1 ≤ p + l + 1 by omega)
      (show p + l + 1 ≤ p + l + (l + 1) + 1 by omega), shiftWord_closingTwist]
    cases e
    · rw [hC]
      repeat rw [if_neg Bool.false_ne_true]
      rw [add_zero, ← sub_eq_add_neg]
      exact nonempty_reducedBlockHomology_cableClosing_neg (r := l + 1) (p := p) (l := l) hr
        (by omega) hB (hval _) (l + 1) U (hval _) a j b
    · rw [hC]
      repeat rw [if_pos rfl]
      rw [add_zero, ← sub_eq_add_neg]
      exact nonempty_reducedBlockHomology_cableClosing_pos (r := l + 1) (p := p) (l := l) hr
        (by omega) hB (hval _) (l + 1) G (hval _) a j b
  obtain ⟨e₂⟩ := hclose _ hN _ hsize
  have hblock : word ((m + 1) * (l + 1)) (U ++ (shiftWord p (closingTwist l e) ++ G)) =
      cableWord (l + 1) u ++
        (cableBlockWord (m + 1) (l + 1) m (closingTwist l e) ++ cableWord (l + 1) v) := by
    rw [word_append, word_append, hUdef, hGdef, word_map_val, word_map_val, cableBlockWord]
  rw [hblock] at e₂
  set q := strandPerm v (Fin.last m)
  have hmove : BraidGroup.mk ((m + 1) * (l + 1)) (FreeGroup.mk (cableWord (l + 1) u ++
      (cableBlockWord (m + 1) (l + 1) m (closingTwist l e) ++ cableWord (l + 1) v))) =
      BraidGroup.mk ((m + 1) * (l + 1)) (FreeGroup.mk (cableWord (l + 1) (u ++ v) ++
        cableBlockWord (m + 1) (l + 1) q.val (closingTwist l e))) := by
    have h := mk_word_shiftWord_mul_cableWord (r := l + 1) v (Fin.last m)
      (g := closingTwist l e) fun y hy => lt_of_mem_closingTwist hy
    simp only [Fin.val_last] at h
    rw [show cableWord (l + 1) (u ++ v) = cableWord (l + 1) u ++ cableWord (l + 1) v from
      List.flatMap_append, List.append_assoc]
    simp only [← FreeGroup.mul_mk, map_mul] at h ⊢
    rw [h]
  obtain ⟨t, ht⟩ := (huv q 0).exists_nat_pow_eq
  obtain ⟨e₄⟩ := nonempty_reducedBlockHomology_cableBlockWord hK' (hfree _) hr (u ++ v)
    (g := closingTwist l e) (fun y hy => lt_of_mem_closingTwist hy) t q (by rw [ht]; rfl)
    (a + (if e then ((l + 1 : ℕ) : ℤ) else 3 * ((l + 1 : ℕ) : ℤ)))
    (j + (if e then 0 else -((l + 1 : ℕ) : ℤ))) (b + (if e then -((l + 1 : ℕ) : ℤ) else 0))
  obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_equiv
    ((rouquierEH_htpyEquiv_of_mk_eq ℚ _ _ _ hmove).tensor
      (HtpyEquiv.refl ((K' (l + 1)).extendTo ((m + 1) * (l + 1))))) (l + 1)
    (a + (if e then ((l + 1 : ℕ) : ℤ) else 3 * ((l + 1 : ℕ) : ℤ)))
    (j + (if e then 0 else -((l + 1 : ℕ) : ℤ))) (b + (if e then -((l + 1 : ℕ) : ℤ) else 0))
  obtain ⟨e₅⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hK' hK hr (n := m + 1) hn
    (u ++ v) (a + (stabilisationShift (l + 1) e).1) (j + (stabilisationShift (l + 1) e).2.1)
    (b + (stabilisationShift (l + 1) e).2.2)
  rw [wordExp_closingTwist] at e₄
  have hdeg : a + (if e then ((l + 1 : ℕ) : ℤ) else 3 * ((l + 1 : ℕ) : ℤ)) +
        (if e then ((l + 1 : ℕ) : ℤ) * l else -(((l + 1 : ℕ) : ℤ) * l)) =
          a + (stabilisationShift (l + 1) e).1 ∧
      j + (if e then 0 else -((l + 1 : ℕ) : ℤ)) = j + (stabilisationShift (l + 1) e).2.1 ∧
      b + (if e then -((l + 1 : ℕ) : ℤ) else 0) -
        (if e then ((l + 1 : ℕ) : ℤ) * l else -(((l + 1 : ℕ) : ℤ) * l)) =
          b + (stabilisationShift (l + 1) e).2.2 := by
    cases e <;> simp only [stabilisationShift, Bool.false_eq_true, if_false, if_true] <;>
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring
  obtain ⟨hA, hJ, hB'⟩ := hdeg
  rw [hA, hB'] at e₄
  rw [hJ] at e₂ e₃ e₄
  exact ⟨e₀.trans (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅))))⟩

/-- A stabilisation does not change the monomial of a class. -/
theorem colouredMonomial_middleStabilisation (n : ℕ) (x : ℤ) (r : ℕ) (e : Bool) (a j b : ℤ) :
    colouredMonomial (n + 1) (x + if e then 1 else -1) r a j b =
      colouredMonomial n x r (a + (stabilisationShift r e).1)
        (j + (stabilisationShift r e).2.1) (b + (stabilisationShift r e).2.2) := by
  cases e <;>
    simp only [colouredMonomial, stabilisationShift, Bool.false_eq_true, if_false, if_true] <;>
    push_cast <;> ring_nf

end FurtherTheory
