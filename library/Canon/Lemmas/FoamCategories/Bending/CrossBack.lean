/-
A letter of the left colour brought up through a block of the right colour.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockValues
import Canon.Lemmas.FoamCategories.Bending.CrossDrawing

/-!
# A letter passes up through a block of the other colour

* `FoamCat.crossUpBack`: the crossings of the ladder of a block with a rung below it.
* `FoamCat.draws_crossUpBack`: it draws the word that moves the letter to the top.
* `FoamCat.Strands.wordDemazure_long_stair_prod`: the value of the longest word on a staircase
  times the differences with the variable of the strand that crosses the block.
-/

universe u

open PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands MvPolynomial

noncomputable section

namespace FoamCat

namespace Strands

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k] {v : ℕ → σ} {N : ℕ}
  (hv : Set.InjOn v (Set.Iio N))

include hv

/-- The longest word of a block on the staircase of all but its last strand times the differences
of their variables with one outside the block is `1`. -/
theorem wordDemazure_long_stair_prod : ∀ {b p q : ℕ}, p + b < N → q < N → q < p →
    wordDemazure v (longWord p (b + 1))
        (stairPoly v p b * ∏ j ∈ Finset.range b, (X (v (p + j)) - X (v q) : MvPolynomial σ k)) = 1
  | 0, p, q, _, _, _ => by simp [longWord, leftWord, stairPoly, wordDemazure]
  | b + 1, p, q, hp, hq, hqp => by
    have hne : ∀ a ∈ longWord (p + 1) (b + 1), v a ≠ v (a + 1) := fun a ha =>
      ne_succ hv (by have := mem_longWord ha; omega)
    have hfix : ∀ a ∈ longWord (p + 1) (b + 1),
        rename (Equiv.swap (v a) (v (a + 1)))
            (X (v p) ^ b * (X (v p) - X (v q)) : MvPolynomial σ k) =
          X (v p) ^ b * (X (v p) - X (v q)) := fun a ha => by
      have := mem_longWord ha
      rw [map_mul, map_pow, map_sub, rename_swap_X hv (by omega) (by omega) (by omega) (by omega)
        (by omega), rename_swap_X hv (by omega) (by omega) hq (by omega) (by omega)]
    have e : stairPoly v p (b + 1) *
        ∏ j ∈ Finset.range (b + 1), (X (v (p + j)) - X (v q) : MvPolynomial σ k) =
        X (v p) ^ b * (X (v p) - X (v q)) * (stairPoly v (p + 1) b *
          ∏ j ∈ Finset.range b, (X (v (p + 1 + j)) - X (v q))) := by
      rw [stairPoly, Finset.prod_range_succ', Nat.add_zero]
      rw [Finset.prod_congr rfl (g := fun j => (X (v (p + 1 + j)) - X (v q) : MvPolynomial σ k))
        fun j _ => by rw [show p + (j + 1) = p + 1 + j by omega]]
      rw [mul_comm (∏ j ∈ Finset.range b, (X (v (p + 1 + j)) - X (v q) : MvPolynomial σ k))]
      exact mul_mul_mul_comm ..
    have hchain : wordDemazure v (rightWord p (b + 1))
        (X (v q) * X (v p) ^ b : MvPolynomial σ k) = 0 := by
      rw [wordDemazure_invariant_mul (v := v) (l := rightWord p (b + 1))
          (fun a ha => ne_succ hv (by have := mem_rightWord ha; omega))
        (fun a ha => by
          have := mem_rightWord ha
          exact rename_swap_X hv (by omega) (by omega) hq (by omega) (by omega)),
        wordDemazure_right_X_pow hv (by omega) (Nat.le_succ b), if_neg (by omega), mul_zero]
    rw [e, ← wordDemazure_right_long hv (by omega), wordDemazure_invariant_mul hne hfix,
      wordDemazure_long_stair_prod (by omega) hq (by omega), mul_one, mul_sub, ← pow_succ,
      mul_comm (X (v p) ^ b), map_sub, hchain, sub_zero,
      wordDemazure_right_X_pow hv (by omega) le_rfl, if_pos rfl]

end Strands

variable (k : Type u) [CommRing k] {n : ℕ} (L : List ℕ) (p : ℕ) (R : List ℕ)

/-- A rung of the left colour is brought up through a ladder of `r` rungs of the right colour. -/
def crossUpBack : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f => whisk k (eRung (L ++ [p + 1]) r f 1) [] (crossUpBack r (1 + f)) *
      whisk k [] (ladder (L ++ [p]) 1 r (1 + f)) (crossDownFoam k L p r f R)

variable {k L p R}

/-- Bringing a rung up through a ladder is a foam. -/
theorem crossUpBack_mem : ∀ {r f : ℕ}, p + 1 ≤ n → r + 1 ≤ n → r + f ≤ n →
    crossUpBack k L p R r f ∈ foamCells k n (some (eraseZeros (L ++ [p, 1, r + f] ++ R)))
      (ladder (L ++ [p + 1]) 0 r f ++ eRung L p 0 1) (eRung L p r 1 ++ ladder (L ++ [p]) 1 r f)
  | 0, f, _, _, _ => one_mem_cells_of_eq _ (by simp [ladder])
  | r + 1, f, hp, hr, hf => by
    have ho : some (eraseZeros (L ++ [p, 1, r + 1 + f] ++ R)) =
        some (eraseZeros (L ++ [p, 1, r + (1 + f)] ++ R)) := by rw [Nat.add_assoc]
    have hg := crossDownFoam_mem (k := k) (n := n) L p r f R hp hr
    have hlab : wordAct (webAct n) (ladder (L ++ [p]) 1 r (1 + f))
        (some (eraseZeros (L ++ [p, 1, r + 1 + f] ++ R))) =
        some (eraseZeros (L ++ [p, r + 1, f + 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L ++ [p]) (A := 1) (R := R) (r := r) (f := 1 + f)
        (by omega)
      rw [ho]
      simpa [ladderLabels, Nat.add_comm 1 r, Nat.add_comm 1 f] using h
    refine mul_mem_cells (y := eRung (L ++ [p + 1]) r f 1 ++
        (eRung L p r 1 ++ ladder (L ++ [p]) 1 r (1 + f)))
      (whisk_mem _ _ (crossUpBack_mem hp (by omega) (by omega)) ?_ (by simp [ladder]) (by simp))
      (whisk_mem _ _ hg hlab (by simp [downWeb]) (by simp [upWeb, ladder, Nat.add_comm 1 r]))
    rw [wordAct_nil, ho]

variable {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
  {a : ℤ × ℤ × ℤ} {hR : ThinRelationsHold k n L R Q} {v : List (Fin 2)}

/-- **A letter `0` comes up through a block of letters `1`.** -/
theorem draws_crossUpBack (hv : WordFits n v a) : ∀ {r f : ℕ} {u : List (Fin 2)}
    {y z : WordOf ν}, y.1 = u ++ (List.replicate r 1 ++ 0 :: v) →
    z.1 = u ++ 0 :: (List.replicate r 1 ++ v) →
    a + wordShift v = ((p : ℤ), ((1 : ℕ) : ℤ), ((r + f : ℕ) : ℤ)) →
    p + 1 ≤ n → r + 1 ≤ n → r + f ≤ n →
    IsDrawnAs a hR y z (tauWord Q (leftWord u.length r))
      (whisk k (thinWord n L u (((p + 1 : ℕ) : ℤ), (r : ℤ), (f : ℤ))) (thinWord n L v a)
        (crossUpBack k L p R r f))
  | 0, f, u, y, z, hy, hz, _, _, _, _ => by
    obtain rfl : y = z := Subtype.ext (by rw [hy, hz]; rfl)
    rw [leftWord, tauWord_nil, crossUpBack, map_one]
    exact draws_one y
  | r + 1, f, u, y, z, hy, hz, ha, hp, hr, hf => by
    have hU := isUprights_one (k := k) (n := n) (L := L) (R := R) p
    have hz' : z.1 = u ++ 0 :: 1 :: (List.replicate r 1 ++ v) := by
      rw [hz, List.replicate_succ]
      rfl
    let w : WordOf ν := ⟨_, word_swap u 0 1 _ hz'⟩
    have ha' : a + wordShift v = ((p : ℤ), ((1 : ℕ) : ℤ), ((r + (1 + f) : ℕ) : ℤ)) := by
      rw [ha, show r + 1 + f = r + (1 + f) by omega]
    have hs : a + wordShift (List.replicate r 1 ++ v) =
        ((p : ℤ), ((1 + r : ℕ) : ℤ), ((1 + f : ℕ) : ℤ)) := by
      rw [wordShift_append, add_comm (wordShift (List.replicate r 1)), ← add_assoc, ha',
        hU.shift_replicate]
    have hB : WordFits n (List.replicate r 1 ++ v) a := by
      rw [wordFits_append, ha']
      exact ⟨hv, hU.wordFits_replicate (by omega) (by omega)⟩
    have hd : WordFits n (1 :: 0 :: (List.replicate r 1 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 0), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have hc : WordFits n (0 :: 1 :: (List.replicate r 1 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 1), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have d₁ := draws_tau (a := a) (hR := hR) (y := w) (z := z) rfl hz' (p := u.length) rfl hd hc
    have e : a + wordShift (1 :: 0 :: (List.replicate r 1 ++ v)) =
        (((p + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), (f : ℤ)) := by
      rw [wordShift_cons, wordShift_cons, add_comm (colourShift 0), add_comm (colourShift 1),
        ← add_assoc, ← add_assoc, hs]
      simp [colourShift]
    have g : thinGenFoam L R k ((1, some 0) : HalfGen (Fin 2))
        ((p : ℤ), ((1 + r : ℕ) : ℤ), ((1 + f : ℕ) : ℤ)) = crossDownFoam k L p r f R := by
      simp [thinGenFoam, show ((1 : ℤ) + r).toNat - 1 = r by omega,
        show ((1 : ℤ) + f).toNat - 1 = f by omega]
    rw [e, hs, g, thinWord_append, ha', hU.thinWord_replicate (by omega) (by omega)] at d₁
    have d₂ := draws_crossUpBack hv (r := r) (f := 1 + f) (u := u ++ [1]) (y := y)
      (z := w) (by rw [hy, List.replicate_succ]; simp) (by simp [w]) ha' hp (by omega) (by omega)
    have e₂ : thinWord n L (u ++ [1]) (((p + 1 : ℕ) : ℤ), (r : ℤ), ((1 + f : ℕ) : ℤ)) =
        thinWord n L u (((p + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), (f : ℤ)) ++
          eRung (L ++ [p + 1]) r f 1 := by
      rw [thinWord_append, thinWord_one, thinRung_one (x := p + 1) (b := r) (c := f)
        (Int.toNat_natCast _) rfl (by omega) (by omega) (by omega), wordShift_cons, wordShift_nil]
      simp [colourShift]
    rw [e₂, List.length_append, List.length_singleton] at d₂
    have d := d₂.mul d₁
    rw [leftWord_cons, tauWord_cons]
    simpa [crossUpBack, whisk_whisk, map_mul, tauWord_cons, tauWord_nil] using d

end FoamCat
