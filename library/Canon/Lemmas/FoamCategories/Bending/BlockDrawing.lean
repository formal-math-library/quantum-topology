/-
The foams of a ladder as drawn elements of a block of one colour.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockProjector
import Canon.Lemmas.FoamCategories.Bending.Drawing
import Canon.Lemmas.FoamCategories.Bending.RungPass

/-!
# A block of one colour

A block of `r` letters of one colour in a word is a ladder of `r` rungs between the ladders of
the letters on either side. Its crossings along the words of passing and along a longest word,
and the staircase, are drawn by the foams of the ladder.

* `FoamCat.IsUprights`: how the uprights of one colour sit among the three.
* `FoamCat.IsBlockAt`, `FoamCat.blockFoam`: a block in a word; a foam placed in it.
* `FoamCat.IsBlockAt.draws_passUp`, `…draws_passDown`, `…draws_longCross`,
  `…exists_draws_stair`.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

namespace Strands

/-- The word to the left, by its first letter. -/
theorem leftWord_cons (p : ℕ) : ∀ r, leftWord p (r + 1) = p :: leftWord (p + 1) r
  | 0 => rfl
  | r + 1 => by
    rw [leftWord, leftWord_cons p r, leftWord, List.cons_append, Nat.add_right_comm p 1 r,
      Nat.add_assoc]

/-- The word to the right, by its last letter. -/
theorem rightWord_concat (p : ℕ) : ∀ r, rightWord p (r + 1) = rightWord (p + 1) r ++ [p]
  | 0 => rfl
  | r + 1 => by
    rw [rightWord, rightWord_concat p r, rightWord, List.cons_append, Nat.add_right_comm p 1 r,
      Nat.add_assoc]

end Strands

/-- The uprights `A`, `g` of the colour `c` among the three, with the sheets around them. -/
structure IsUprights (k : Type u) [CommRing k] (n : ℕ) (L R : List ℕ) (c : Fin 2)
    (L' R' : List ℕ) (mk : ℕ → ℕ → ℤ × ℤ × ℤ) : Prop where
  /-- A rung moves one strand. -/
  shift : ∀ A g, mk A (g + 1) + colourShift c = mk (A + 1) g
  /-- The labels. -/
  labels : ∀ A g, thinLabels L R (mk A g) = some (eraseZeros (L' ++ [A, g] ++ R'))
  /-- When a rung fits. -/
  fits : ∀ A g, A + 1 ≤ n → g + 1 ≤ n → RungFits n c (mk A (g + 1))
  /-- The rung. -/
  rung : ∀ A g, A + 1 ≤ n → g + 1 ≤ n → thinRung n L c (mk A (g + 1)) = eRung L' A g 1
  /-- The dot. -/
  dot : ∀ A g, thinGenFoam L R k (c, none) (mk A (g + 1)) = dotFoam k L' A g R'
  /-- The crossing. -/
  cross : ∀ A g, thinGenFoam L R k (c, some c) (mk A (g + 2)) = eeCrossing k L' A g R'

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- The uprights of the colour `0`, beside an upright `z`. -/
theorem isUprights_zero (z : ℕ) :
    IsUprights k n L R 0 L (z :: R) fun A g => ((A : ℤ), ((g : ℤ), (z : ℤ))) where
  shift A g := by simp [colourShift]
  labels A g := by simp [thinLabels]
  fits A g h h' := ⟨by simp, by omega, by omega, by omega⟩
  rung A g h h' := thinRung_zero rfl (Int.natCast_succ g) h h'
  dot A g := by simp [thinGenFoam]
  cross A g := by
    simp [thinGenFoam, crossSameFoam_eq, show ((g : ℤ) + 2).toNat = g + 2 by omega]

/-- The uprights of the colour `1`, beside an upright `x`. -/
theorem isUprights_one (x : ℕ) :
    IsUprights k n L R 1 (L ++ [x]) R fun A g => ((x : ℤ), ((A : ℤ), (g : ℤ))) where
  shift A g := by simp [colourShift]
  labels A g := by simp [thinLabels]
  fits A g h h' := ⟨by simp, by omega, by omega, by omega⟩
  rung A g h h' := thinRung_one (Int.toNat_natCast x) rfl (Int.natCast_succ g) h h'
  dot A g := by simp [thinGenFoam]
  cross A g := by
    simp [thinGenFoam, crossSameFoam_eq, show ((g : ℤ) + 2).toNat = g + 2 by omega]

variable {c : Fin 2} {L' R' : List ℕ} {mk : ℕ → ℕ → ℤ × ℤ × ℤ}

namespace IsUprights

variable (hU : IsUprights k n L R c L' R' mk)
include hU

/-- A block moves its strands. -/
theorem shift_replicate : ∀ (r A f : ℕ),
    mk A (r + f) + wordShift (List.replicate r c) = mk (A + r) f
  | 0, A, f => by simp
  | r + 1, A, f => by
    rw [List.replicate_succ, wordShift_cons, add_comm (colourShift c), ← add_assoc,
      show r + 1 + f = r + (f + 1) by omega, shift_replicate r A (f + 1), hU.shift, Nat.add_assoc]

/-- A block fits. -/
theorem wordFits_replicate : ∀ {r A f : ℕ}, A + r ≤ n → r + f ≤ n →
    WordFits n (List.replicate r c) (mk A (r + f))
  | 0, _, _, _, _ => trivial
  | r + 1, A, f, hA, hf => by
    rw [List.replicate_succ, show r + 1 + f = r + (f + 1) by omega]
    refine ⟨wordFits_replicate (by omega) (by omega), ?_⟩
    rw [hU.shift_replicate]
    exact hU.fits _ _ (by omega) (by omega)

/-- A block is a ladder. -/
theorem thinWord_replicate : ∀ {r A f : ℕ}, A + r ≤ n → r + f ≤ n →
    thinWord n L (List.replicate r c) (mk A (r + f)) = ladder L' A r f
  | 0, _, _, _, _ => rfl
  | r + 1, A, f, hA, hf => by
    rw [List.replicate_succ, show r + 1 + f = r + (f + 1) by omega, thinWord, ladder,
      hU.shift_replicate, hU.rung _ _ (by omega) (by omega),
      thinWord_replicate (by omega) (by omega), Nat.add_comm f 1]

end IsUprights

variable (a : ℤ × ℤ × ℤ)

/-- In the word `y`, a block of `r` letters `c` after `u` and before `v` stands on the uprights
`A`, `r + f`. -/
structure IsBlockAt (k : Type u) [CommRing k] (n : ℕ) (L R : List ℕ) (a : ℤ × ℤ × ℤ) (c : Fin 2)
    (L' R' : List ℕ) (mk : ℕ → ℕ → ℤ × ℤ × ℤ) (y u : List (Fin 2)) (r : ℕ) (v : List (Fin 2))
    (A f : ℕ) : Prop where
  /-- The uprights of the colour. -/
  uprights : IsUprights k n L R c L' R' mk
  /-- The word. -/
  word : y = u ++ (List.replicate r c ++ v)
  /-- The uprights under the block. -/
  start : a + wordShift v = mk A (r + f)
  /-- The letters before it fit. -/
  fitsBelow : WordFits n v a
  /-- The block fits on the left. -/
  left_le : A + r ≤ n
  /-- The block fits on the right. -/
  right_le : r + f ≤ n

/-- A foam on the ladder of a block, in the ladder of the word. -/
def blockFoam (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (a : ℤ × ℤ × ℤ)
    (mk : ℕ → ℕ → ℤ × ℤ × ℤ) (u : List (Fin 2)) (r : ℕ) (v : List (Fin 2)) (A f : ℕ) :
    FoamCell k →ₐ[k] FoamCell k :=
  whisk k (thinWord n L u (mk (A + r) f)) (thinWord n L v a)

namespace IsBlockAt

variable {a} {y u v : List (Fin 2)} {r A f : ℕ}
  (h : IsBlockAt k n L R a c L' R' mk y u r v A f)
include h

/-- The uprights over the block. -/
theorem shift_above : a + wordShift (List.replicate r c ++ v) = mk (A + r) f := by
  rw [wordShift_append, add_comm (wordShift (List.replicate r c)), ← add_assoc, h.start,
    h.uprights.shift_replicate]

/-- The block with the letters before it fits. -/
theorem fits_block : WordFits n (List.replicate r c ++ v) a := by
  rw [wordFits_append, h.start]
  exact ⟨h.fitsBelow, h.uprights.wordFits_replicate h.left_le h.right_le⟩

/-- The ladder of the word around that of the block. -/
theorem thinWord_eq : thinWord n L y a =
    thinWord n L u (mk (A + r) f) ++ ladder L' A r f ++ thinWord n L v a := by
  rw [h.word, thinWord_append, thinWord_append, h.shift_above, h.start,
    h.uprights.thinWord_replicate h.left_le h.right_le, List.append_assoc]

/-- The labels under the block. -/
theorem labels_below : wordAct (webAct n) (thinWord n L v a) (thinLabels L R a) =
    ladderLabels L' A r f R' := by
  rw [wordAct_thinWord h.fitsBelow, h.start, h.uprights.labels, ladderLabels]

end IsBlockAt

/-- The block without its topmost rung. -/
theorem IsBlockAt.tail {a : ℤ × ℤ × ℤ} {y u v : List (Fin 2)} {r A f : ℕ}
    (h : IsBlockAt k n L R a c L' R' mk y u (r + 1) v A f) :
    IsBlockAt k n L R a c L' R' mk y (u ++ [c]) r v A (1 + f) where
  uprights := h.uprights
  word := by rw [h.word]; simp [List.replicate_succ]
  start := h.start.trans (by rw [show r + 1 + f = r + (1 + f) by omega])
  fitsBelow := h.fitsBelow
  left_le := Nat.le_of_succ_le h.left_le
  right_le := (by omega : r + (1 + f) = r + 1 + f).le.trans h.right_le

/-- A foam of the lower rungs of a block. -/
theorem IsBlockAt.blockFoam_tail {a : ℤ × ℤ × ℤ} {y u v : List (Fin 2)} {r A f : ℕ}
    (h : IsBlockAt k n L R a c L' R' mk y u (r + 1) v A f) (m : FoamCell k) :
    blockFoam k n L a mk (u ++ [c]) r v A (1 + f) m =
      blockFoam k n L a mk u (r + 1) v A f (whisk k (eRung L' (A + r) f 1) [] m) := by
  rw [blockFoam, blockFoam, whisk_whisk, List.nil_append, thinWord_append, thinWord_one,
    show 1 + f = f + 1 by omega, h.uprights.rung _ _ (by have := h.left_le; omega)
      (by have := h.right_le; omega), wordShift_cons, wordShift_nil, add_zero, h.uprights.shift,
    Nat.add_assoc]

variable {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
  {a} {hR : ThinRelationsHold k n L R Q} {y : WordOf ν} {u v : List (Fin 2)} {r A f : ℕ}

/-- The crossing of the two topmost rungs of a block. -/
theorem IsBlockAt.draws_topCross (h : IsBlockAt k n L R a c L' R' mk y.1 u (r + 2) v A f) :
    IsDrawnAs a hR y y (tau Q ν u.length)
      (blockFoam k n L a mk u (r + 2) v A f (topCross k L' A R' r f)) := by
  have hw : y.1 = u ++ c :: c :: (List.replicate r c ++ v) := by
    rw [h.word, List.replicate_succ, List.replicate_succ]
    rfl
  have hA := h.left_le
  have hf := h.right_le
  have d := draws_tau (a := a) (hR := hR) (y := y) (z := y) hw hw (p := u.length) rfl
    (by simpa [List.replicate_succ] using h.fits_block)
    (by simpa [List.replicate_succ] using h.fits_block)
  have e : a + wordShift (List.replicate r c ++ v) = mk (A + r) (f + 2) := by
    rw [wordShift_append, add_comm (wordShift (List.replicate r c)), ← add_assoc, h.start,
      show r + 2 + f = r + (f + 2) by omega, h.uprights.shift_replicate]
  have e' : a + wordShift (c :: c :: (List.replicate r c ++ v)) = mk (A + (r + 2)) f := by
    rw [← h.shift_above, List.replicate_succ, List.replicate_succ]
    rfl
  rw [e, e', h.uprights.cross, thinWord_append, h.start,
    show r + 2 + f = r + (1 + (1 + f)) by omega,
    h.uprights.thinWord_replicate (by omega) (by omega)] at d
  simpa [blockFoam, topCross, whisk_whisk] using d

/-- The bottom rung of a block moved to the top. -/
theorem IsBlockAt.draws_passUp : ∀ {r f : ℕ} {u : List (Fin 2)},
    IsBlockAt k n L R a c L' R' mk y.1 u (r + 1) v A f →
    IsDrawnAs a hR y y (tauWord Q (leftWord u.length r))
      (blockFoam k n L a mk u (r + 1) v A f (passUp k L' A R' r f))
  | 0, f, u, _ => by
    rw [leftWord, tauWord_nil, passUp, map_one]
    exact draws_one y
  | r + 1, f, u, h => by
    have d := (IsBlockAt.draws_passUp h.tail).mul (h.draws_topCross (hR := hR))
    rw [h.blockFoam_tail, ← map_mul] at d
    rw [leftWord_cons, tauWord_cons, passUp]
    simpa using d

/-- The top rung of a block moved to the bottom. -/
theorem IsBlockAt.draws_passDown : ∀ {r f : ℕ} {u : List (Fin 2)},
    IsBlockAt k n L R a c L' R' mk y.1 u (r + 1) v A f →
    IsDrawnAs a hR y y (tauWord Q (rightWord u.length r))
      (blockFoam k n L a mk u (r + 1) v A f (passDown k L' A R' r f))
  | 0, f, u, _ => by
    rw [rightWord, tauWord_nil, passDown, map_one]
    exact draws_one y
  | r + 1, f, u, h => by
    have d := (h.draws_topCross (hR := hR)).mul (IsBlockAt.draws_passDown h.tail)
    rw [h.blockFoam_tail, ← map_mul] at d
    rw [rightWord_concat, tauWord_append, passDown]
    simpa [tauWord_cons, tauWord_nil] using d

/-- The crossings along a longest word of a block. -/
theorem IsBlockAt.draws_longCross : ∀ {r f : ℕ} {u : List (Fin 2)},
    IsBlockAt k n L R a c L' R' mk y.1 u r v A f →
    IsDrawnAs a hR y y (tauWord Q (longWord u.length r))
      (blockFoam k n L a mk u r v A f (longCross k L' A R' r f))
  | 0, f, u, _ => by
    rw [longWord, tauWord_nil, longCross, map_one]
    exact draws_one y
  | r + 1, f, u, h => by
    have d := (h.draws_passUp (hR := hR)).mul (IsBlockAt.draws_longCross h.tail)
    rw [h.blockFoam_tail, ← map_mul] at d
    rw [longWord, tauWord_append, longCross]
    simpa using d

/-- Powers of a drawn element. -/
theorem IsDrawnAs.pow {r : KLRAlgebra Q ν} {m : FoamCell k} (h : IsDrawnAs a hR y y r m) :
    ∀ j : ℕ, IsDrawnAs a hR y y (r ^ j) (m ^ j)
  | 0 => by rw [pow_zero, pow_zero]; exact draws_one y
  | j + 1 => by rw [pow_succ' r, pow_succ m]; exact (IsDrawnAs.pow h j).mul h

end FoamCat

namespace FoamCat

variable {Γ : Quiver.{0} (Fin 2)} {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}
  {c : Fin 2} {L' R' : List ℕ} {mk : ℕ → ℕ → ℤ × ℤ × ℤ} {a : ℤ × ℤ × ℤ}
  {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
  {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)} {y : WordOf ν}
  {v : List (Fin 2)} {A : ℕ} {Λ : Type*} {col : Λ → Fin 2}

/-- **The staircase of a block** is drawn and multiplies by the staircase. -/
theorem IsBlockAt.exists_draws_stair (e : Naming ν col) (he : e.seq = Seq.ofWord y.1 y.2)
    {x : ℕ → Λ} (hev : ∀ p : Fin (Multiset.card ν), e.name p = x p) :
    ∀ {r f : ℕ} {u : List (Fin 2)}, IsBlockAt k n L R a c L' R' mk y.1 u r v A f →
    ∃ δ : KLRAlgebra (orientedDatum (k := k) Γ) ν,
      IsDrawnAs a hR y y δ (blockFoam k n L a mk u r v A f (ladderStair k L' A R' r f)) ∧
      Acts Γ δ e e fun g => stairPoly x u.length r * g
  | 0, f, u, _ => by
    refine ⟨1, ?_, fun g => ?_⟩
    · rw [ladderStair, map_one]
      exact draws_one y
    · simp [stairPoly, Module.End.one_apply]
  | r + 1, f, u, h => by
    obtain ⟨δ, hδ, hδ'⟩ := IsBlockAt.exists_draws_stair e he hev h.tail
    have hw : y.1 = u ++ c :: (List.replicate r c ++ v) := by
      rw [h.word, List.replicate_succ]
      rfl
    have hp : u.length < Multiset.card ν := by
      rw [card_of_word y.2, hw]
      simp
    have d := draws_dot (a := a) (hR := hR) hw (p := ⟨u.length, hp⟩) rfl he
      (by simpa [List.replicate_succ] using h.fits_block)
    have hA := h.left_le
    have hf := h.right_le
    have e₁ : a + wordShift (List.replicate r c ++ v) = mk (A + r) (f + 1) := by
      rw [wordShift_append, add_comm (wordShift (List.replicate r c)), ← add_assoc, h.start,
        show r + 1 + f = r + (f + 1) by omega, h.uprights.shift_replicate]
    have e₂ : a + wordShift (c :: (List.replicate r c ++ v)) = mk (A + (r + 1)) f := by
      rw [← h.shift_above, List.replicate_succ]
      rfl
    rw [e₁, e₂, h.uprights.dot, thinWord_append, h.start,
      show r + 1 + f = r + (1 + f) by omega,
      h.uprights.thinWord_replicate (by omega) (by omega)] at d
    have d' : IsDrawnAs a hR y y (KLRAlgebra.dot (orientedDatum Γ) ⟨u.length, hp⟩ e.seq)
        (blockFoam k n L a mk u (r + 1) v A f (topDot k L' A R' r f)) := by
      simpa [blockFoam, topDot, whisk_whisk] using d
    refine ⟨δ * KLRAlgebra.dot (orientedDatum Γ) ⟨u.length, hp⟩ e.seq ^ r, ?_, ?_⟩
    · have := (d'.pow r).mul hδ
      rw [h.blockFoam_tail, ← map_pow, ← map_mul] at this
      exact this
    · have hd : ∀ j : ℕ, Acts Γ
          (KLRAlgebra.dot (orientedDatum (k := k) Γ) ⟨u.length, hp⟩ e.seq ^ j)
          e e fun g => MvPolynomial.X (x u.length) ^ j * g := by
        intro j
        induction j with
        | zero => intro g; simp [Module.End.one_apply]
        | succ j ih =>
          rw [pow_succ']
          refine (ih.mul (acts_dot e ⟨u.length, hp⟩)).congr fun g => ?_
          rw [hev, pow_succ', mul_assoc]
      refine ((hd r).mul hδ').congr fun g => ?_
      rw [List.length_append, List.length_singleton, stairPoly]
      ring

end FoamCat
