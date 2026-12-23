/-
A letter crossing a block of the other colour, drawn.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockDrawing
import Canon.Lemmas.FoamCategories.Bending.ThickPasses

/-!
# A letter past a block of the other colour

A letter that stands before a block of letters of the other colour crosses them along the word to
the right; the foam of this element is the composite of the crossings of a rung with a ladder of
the neighbouring colour.

* `FoamCat.draws_crossUpPass`: a letter `0` past letters `1`.
* `FoamCat.draws_crossDownPass`: a letter `1` past letters `0`.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}
  {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
  {a : ℤ × ℤ × ℤ} {hR : ThinRelationsHold k n L R Q} {v : List (Fin 2)}

omit [Fintype (WordOf ν)] in
/-- Two letters of a word change places. -/
theorem word_swap (u : List (Fin 2)) (s t : Fin 2) (w : List (Fin 2)) {y : WordOf ν}
    (hy : y.1 = u ++ s :: t :: w) : ((u ++ t :: s :: w : List (Fin 2)) : Multiset (Fin 2)) = ν := by
  rw [← y.2, hy]
  exact Multiset.coe_eq_coe.2 (List.Perm.append_left u (List.Perm.swap s t w))

/-- **A letter `0` crosses a block of letters `1`.** -/
theorem draws_crossUpPass {p : ℕ} (hv : WordFits n v a) : ∀ {r f : ℕ} {u : List (Fin 2)}
    {y z : WordOf ν}, y.1 = u ++ 0 :: (List.replicate r 1 ++ v) →
    z.1 = u ++ (List.replicate r 1 ++ 0 :: v) →
    a + wordShift v = ((p : ℤ), ((1 : ℕ) : ℤ), ((r + f : ℕ) : ℤ)) →
    p + 1 ≤ n → r + 1 ≤ n → r + f ≤ n →
    IsDrawnAs a hR y z (tauWord Q (rightWord u.length r))
      (whisk k (thinWord n L u (((p + 1 : ℕ) : ℤ), (r : ℤ), (f : ℤ))) (thinWord n L v a)
        (crossUpPass k L p R r f))
  | 0, f, u, y, z, hy, hz, _, _, _, _ => by
    obtain rfl : y = z := Subtype.ext (by rw [hy, hz]; rfl)
    rw [rightWord, tauWord_nil, crossUpPass, map_one]
    exact draws_one y
  | r + 1, f, u, y, z, hy, hz, ha, hp, hr, hf => by
    have hU := isUprights_one (k := k) (n := n) (L := L) (R := R) p
    have hy' : y.1 = u ++ 0 :: 1 :: (List.replicate r 1 ++ v) := by
      rw [hy, List.replicate_succ]
      rfl
    let w : WordOf ν := ⟨_, word_swap u 0 1 _ hy'⟩
    have ha' : a + wordShift v = ((p : ℤ), ((1 : ℕ) : ℤ), ((r + (1 + f) : ℕ) : ℤ)) := by
      rw [ha, show r + 1 + f = r + (1 + f) by omega]
    have hs : a + wordShift (List.replicate r 1 ++ v) =
        ((p : ℤ), ((1 + r : ℕ) : ℤ), ((1 + f : ℕ) : ℤ)) := by
      rw [wordShift_append, add_comm (wordShift (List.replicate r 1)), ← add_assoc, ha',
        hU.shift_replicate]
    have hB : WordFits n (List.replicate r 1 ++ v) a := by
      rw [wordFits_append, ha']
      exact ⟨hv, hU.wordFits_replicate (by omega) (by omega)⟩
    have hd : WordFits n (0 :: 1 :: (List.replicate r 1 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 1), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have hc : WordFits n (1 :: 0 :: (List.replicate r 1 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 0), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have d₁ := draws_tau (a := a) (hR := hR) (y := y) (z := w) hy' rfl (p := u.length) rfl hd hc
    have e : a + wordShift (0 :: 1 :: (List.replicate r 1 ++ v)) =
        (((p + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), (f : ℤ)) := by
      rw [wordShift_cons, wordShift_cons, add_comm (colourShift 1), add_comm (colourShift 0),
        ← add_assoc, ← add_assoc, hs]
      simp [colourShift]
      omega
    have g : thinGenFoam L R k ((0, some 1) : HalfGen (Fin 2))
        ((p : ℤ), ((1 + r : ℕ) : ℤ), ((1 + f : ℕ) : ℤ)) = crossUpFoam k L p r f R := by
      simp [thinGenFoam, show ((1 : ℤ) + r).toNat - 1 = r by omega,
        show ((1 : ℤ) + f).toNat - 1 = f by omega]
    rw [e, hs, g, thinWord_append, ha', hU.thinWord_replicate (by omega) (by omega)] at d₁
    have d₂ := draws_crossUpPass hv (r := r) (f := 1 + f) (u := u ++ [1]) (y := w)
      (z := z) (by simp [w]) (by rw [hz, List.replicate_succ]; simp) ha' hp (by omega) (by omega)
    have e₂ : thinWord n L (u ++ [1]) (((p + 1 : ℕ) : ℤ), (r : ℤ), ((1 + f : ℕ) : ℤ)) =
        thinWord n L u (((p + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), (f : ℤ)) ++
          eRung (L ++ [p + 1]) r f 1 := by
      rw [thinWord_append, thinWord_one, thinRung_one (x := p + 1) (b := r) (c := f)
        (Int.toNat_natCast _) rfl (by omega) (by omega) (by omega), wordShift_cons, wordShift_nil]
      simp [colourShift]
    rw [e₂, List.length_append, List.length_singleton] at d₂
    have d := d₁.mul d₂
    rw [rightWord_concat, tauWord_append]
    simpa [crossUpPass, whisk_whisk, map_mul, tauWord_cons, tauWord_nil] using d

/-- **A letter `1` crosses a block of letters `0`.** -/
theorem draws_crossDownPass {c : ℕ} (hv : WordFits n v a) : ∀ {r q : ℕ} {u : List (Fin 2)}
    {y z : WordOf ν}, y.1 = u ++ 1 :: (List.replicate r 0 ++ v) →
    z.1 = u ++ (List.replicate r 0 ++ 1 :: v) →
    a + wordShift v = (((0 : ℕ) : ℤ), ((r + q : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) →
    c + 1 ≤ n → r + q + 1 ≤ n →
    IsDrawnAs a hR y z (tauWord Q (rightWord u.length r))
      (whisk k (thinWord n L u ((r : ℤ), ((q + 1 : ℕ) : ℤ), (c : ℤ))) (thinWord n L v a)
        (crossDownPass k L c R r q))
  | 0, q, u, y, z, hy, hz, _, _, _ => by
    obtain rfl : y = z := Subtype.ext (by rw [hy, hz]; rfl)
    rw [rightWord, tauWord_nil, crossDownPass, map_one]
    exact draws_one y
  | r + 1, q, u, y, z, hy, hz, ha, hc, hq => by
    have hU := isUprights_zero (k := k) (n := n) (L := L) (R := R) (c + 1)
    have hy' : y.1 = u ++ 1 :: 0 :: (List.replicate r 0 ++ v) := by
      rw [hy, List.replicate_succ]
      rfl
    let w : WordOf ν := ⟨_, word_swap u 1 0 _ hy'⟩
    have ha' : a + wordShift v =
        (((0 : ℕ) : ℤ), ((r + (1 + q) : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) := by
      rw [ha, show r + 1 + q = r + (1 + q) by omega]
    have hs : a + wordShift (List.replicate r 0 ++ v) =
        (((0 + r : ℕ) : ℤ), ((1 + q : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) := by
      rw [wordShift_append, add_comm (wordShift (List.replicate r 0)), ← add_assoc, ha',
        hU.shift_replicate]
    have hB : WordFits n (List.replicate r 0 ++ v) a := by
      rw [wordFits_append, ha']
      exact ⟨hv, hU.wordFits_replicate (by omega) (by omega)⟩
    have hd : WordFits n (1 :: 0 :: (List.replicate r 0 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 0), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have hc' : WordFits n (0 :: 1 :: (List.replicate r 0 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 1), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have d₁ := draws_tau (a := a) (hR := hR) (y := y) (z := w) hy' rfl (p := u.length) rfl hd hc'
    have e : a + wordShift (1 :: 0 :: (List.replicate r 0 ++ v)) =
        (((r + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ), (c : ℤ)) := by
      rw [wordShift_cons, wordShift_cons, add_comm (colourShift 0), add_comm (colourShift 1),
        ← add_assoc, ← add_assoc, hs]
      simp [colourShift]
    have g : thinGenFoam L R k ((1, some 0) : HalfGen (Fin 2))
        (((0 + r : ℕ) : ℤ), ((1 + q : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) =
          crossDownFoam k L r q c R := by
      simp [thinGenFoam, show ((1 : ℤ) + q).toNat - 1 = q by omega]
    rw [e, hs, g, thinWord_append, ha', hU.thinWord_replicate (by omega) (by omega)] at d₁
    have d₂ := draws_crossDownPass hv (r := r) (q := 1 + q) (u := u ++ [0]) (y := w)
      (z := z) (by simp [w]) (by rw [hz, List.replicate_succ]; simp) ha' hc (by omega)
    have e₂ : thinWord n L (u ++ [0]) ((r : ℤ), ((1 + q + 1 : ℕ) : ℤ), (c : ℤ)) =
        thinWord n L u (((r + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ), (c : ℤ)) ++
          eRung L r (1 + q) 1 := by
      rw [thinWord_append, thinWord_one, thinRung_zero (a := r) (b := 1 + q)
        rfl (by omega) (by omega) (by omega), wordShift_cons, wordShift_nil]
      simp [colourShift, add_comm 1 (q : ℤ)]
    rw [e₂, List.length_append, List.length_singleton] at d₂
    have d := d₁.mul d₂
    rw [rightWord_concat, tauWord_append]
    simpa [crossDownPass, whisk_whisk, map_mul, tauWord_cons, tauWord_nil] using d

end FoamCat
