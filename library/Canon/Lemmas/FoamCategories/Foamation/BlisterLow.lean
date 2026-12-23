/-
Blisters with a dotted edge of label 1 and too few dots.
-/
import Canon.Lemmas.FoamCategories.Bending.DigonPolynomials
import Canon.Lemmas.FoamCategories.Foam.Layers
import Canon.Lemmas.FoamCategories.FoamCalculus.Dots
import Canon.Lemmas.FoamCategories.Foamation.NestedBlisters

/-!
# Blisters with a dotted edge of label `1` and too few dots

A digon with edges `r` and `1` and `p < r` dots on the edge `1`, on either side, is zero over any
ring: the thick edge is split once more and the two edges of label `1` are regrouped.

* `FoamCat.thinPair_swap`, `FoamCat.thinPair_diagonal`: two edges of label `1`.
* `FoamCat.blisterFoam_low_front`, `FoamCat.blisterFoam_low_back`: too few dots give zero.
* `FoamCat.blisterFoam_top_front`, `FoamCat.blisterFoam_top_back`: `r` dots give `1`, `(-1)^r`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Powers pass a split when their bases do. -/
theorem pow_past_split {L R : List ℕ} {a b : ℕ} {E E' : FoamCell k}
    (hE : E ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ R))) [] [])
    (h : FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b) (splitWord L a b)
      (whisk k (splitWord L a b) [] E) (whisk k [] (splitWord L a b) E')) (p : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b) (splitWord L a b)
      (whisk k (splitWord L a b) [] (E ^ p)) (whisk k [] (splitWord L a b) (E' ^ p)) := by
  simp only [map_pow]
  induction p with
  | zero => simpa using FoamEq.refl (1 : FoamCell k)
  | succ p ih =>
    simp only [pow_succ]
    exact ih.mul (pow_mem_cells (whisk_mem _ _ hE rfl (by simp) (by simp)) p) h
      (whisk_mem _ _ hE rfl (by simp) (by simp))

/-- A dot behind or in front of a split passes it. -/
theorem dot_front_past_split (L : List ℕ) (a b c : ℕ) (j : Fin c) (R : List ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ c :: R))) (splitWord L a b) (splitWord L a b)
      (whisk k (splitWord L a b) [] (pieceCell k (L ++ [a + b]) (.dot c j) R))
      (whisk k [] (splitWord L a b) (pieceCell k (L ++ [a, b]) (.dot c j) R)) := by
  simpa using dot_past_splitWord (k := k) (n := n) L a b [] c j R

section Pair

variable (L R : List ℕ)

/-- The decoration by `i` dots at the back and `j` in front of two facets of label `1`. -/
noncomputable def thinPair (k : Type u) [CommRing k] (i j : ℕ) : FoamCell k :=
  pieceCell k L (.dot 1 0) (1 :: R) ^ i * pieceCell k (L ++ [1]) (.dot 1 0) R ^ j

/-- Dots on two facets of label `1` are foams. -/
theorem thinDots_mem :
    pieceCell k L (.dot 1 0) (1 :: R) ∈
        foamCells k n (some (eraseZeros (L ++ [1, 1] ++ R))) [] [] ∧
      pieceCell k (L ++ [1]) (.dot 1 0) R ∈
        foamCells k n (some (eraseZeros (L ++ [1, 1] ++ R))) [] [] :=
  ⟨by simpa using pieceCell_dot_mem (k := k) (n := n) L 1 0 (1 :: R),
    by
      have h := pieceCell_dot_mem (k := k) (n := n) (L ++ [1]) 1 0 R
      rwa [show L ++ [1] ++ [1] ++ R = L ++ [1, 1] ++ R by simp] at h⟩

/-- Dots on two facets of label `1` are a foam. -/
theorem thinPair_mem (i j : ℕ) :
    thinPair L R k i j ∈ foamCells k n (some (eraseZeros (L ++ [1, 1] ++ R))) [] [] :=
  mul_mem_cells (pow_mem_cells (thinDots_mem L R).1 i) (pow_mem_cells (thinDots_mem L R).2 j)

/-- Exchanging the dots of two facets of label `1` changes the sign of their blister. -/
theorem thinPair_swap (h : 2 ≤ n) (i j : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) [] [] (blisterFoam L 1 1 R (thinPair L R k i j))
      (-blisterFoam L 1 1 R (thinPair L R k j i)) := by
  have hm := fun i j => blisterFoam_mem (k := k) (n := n) (L := L) (R := R) h (thinPair_mem L R i j)
  refine FoamEq.of_rel_sub ?_ (hm i j) (neg_mem (hm j i))
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inr (.inl (.inr (.inr ⟨L, 1, 1, R, MvPolynomial.X 0 ^ j, MvPolynomial.X 0 ^ i,
    ⟨Finsupp.single 0 j, by rw [MvPolynomial.X_pow_eq_monomial]⟩,
    ⟨Finsupp.single 0 i, by rw [MvPolynomial.X_pow_eq_monomial]⟩, rfl, rfl, rfl, ?_⟩)))))
  simp [blisterFoam, thinPair, placed, facetDecor_X_pow]

/-- The product of the dots of two facets of label `1` passes their split. -/
theorem thinProduct_past_split :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) (splitWord L 1 1) (splitWord L 1 1)
      (whisk k (splitWord L 1 1) [] (pieceCell k L (.dot 2 1) R))
      (whisk k [] (splitWord L 1 1) (thinPair L R k 1 1)) := by
  have e := dot_migration (k := k) (n := n) L R 1 1 (1 : Fin (1 + 1))
  have h₀ : ∀ L a R, facetDecor k L a R 0 = 0 := fun L a R => by simp [facetDecor]
  simp [Finset.sum_range_succ, elemSymm, facetDecor_X, h₀] at e
  simpa [thinPair] using e

/-- Equally many dots on the two facets of label `1` give a blister zero. -/
theorem thinPair_diagonal (h : 2 ≤ n) (i : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) [] []
      (blisterFoam L 1 1 R (thinPair L R k i i)) 0 := by
  induction i with
  | zero => simpa [blisterFoam, thinPair] using blister_eq_zero (k := k) L R h
  | succ i ih =>
    have hA := (thinDots_mem (k := k) (n := n) L R).1
    have hB := (thinDots_mem (k := k) (n := n) L R).2
    have hE := pieceCell_dot_mem (k := k) (n := n) L 2 1 R
    have e₁ := ((FoamEq.decor_comm (pow_mem_cells hB i) hA).mul_right hB)
    have e₂ := FoamEq.mul_left (pow_mem_cells hA i) e₁
    have e₃ := blisterFoam_mul_out (L := L) (R := R) h (thinPair_mem L R i i) hE
      (thinProduct_past_split L R)
    have e₄ : thinPair L R k i i * thinPair L R k 1 1 =
        pieceCell k L (.dot 1 0) (1 :: R) ^ i *
          (pieceCell k (L ++ [1]) (.dot 1 0) R ^ i * pieceCell k L (.dot 1 0) (1 :: R) *
            pieceCell k (L ++ [1]) (.dot 1 0) R) := by
      simp [thinPair, mul_assoc]
    have e₅ : thinPair L R k (i + 1) (i + 1) =
        pieceCell k L (.dot 1 0) (1 :: R) ^ i *
          (pieceCell k L (.dot 1 0) (1 :: R) * pieceCell k (L ++ [1]) (.dot 1 0) R ^ i *
            pieceCell k (L ++ [1]) (.dot 1 0) R) := by
      simp [thinPair, pow_succ, mul_assoc]
    rw [← e₄, ← e₅] at e₂
    exact ((FoamEq.blisterFoam h e₂).symm.trans e₃).trans (by simpa using ih.mul_right hE)

end Pair

/-- `r` dots on the front edge of a digon `r`, `1` give the facet. -/
theorem blisterFoam_top_front (L : List ℕ) (r : ℕ) (R : List ℕ) (h : r + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1] ++ R))) [] []
      (blisterFoam L r 1 R (pieceCell k (L ++ [r]) (.dot 1 0) R ^ r)) 1 :=
  blister_top_left h

/-- Fewer than `r` dots on the front edge of a digon `r`, `1` give zero. -/
theorem blisterFoam_low_front :
    ∀ (r : ℕ) (L R : List ℕ) (p : ℕ), r + 1 ≤ n → p < r →
      FoamEq k n (some (eraseZeros (L ++ [r + 1] ++ R))) [] []
        (blisterFoam L r 1 R (pieceCell k (L ++ [r]) (.dot 1 0) R ^ p)) 0 := by
  intro r
  induction r with
  | zero => intro _ _ _ _ hp; omega
  | succ q ih =>
    intro L R p h hp
    let back : FoamCell k := pieceCell k (L ++ [q]) (.dot 1 0) (1 :: R)
    let front : FoamCell k := pieceCell k (L ++ [q, 1]) (.dot 1 0) R
    let thin : FoamCell k := pieceCell k (L ++ [q + 1]) (.dot 1 0) R
    have hb : back ∈ foamCells k n (some (eraseZeros (L ++ [q, 1] ++ 1 :: R))) [] [] := by
      simpa [back] using pieceCell_dot_mem (k := k) (n := n) (L ++ [q]) 1 0 (1 :: R)
    have hf : front ∈ foamCells k n (some (eraseZeros (L ++ [q, 1] ++ 1 :: R))) [] [] := by
      simpa [front] using pieceCell_dot_mem (k := k) (n := n) (L ++ [q, 1]) 1 0 R
    have ht : thin ∈ foamCells k n (some (eraseZeros (L ++ [q + 1] ++ 1 :: R))) [] [] := by
      simpa [thin] using pieceCell_dot_mem (k := k) (n := n) (L ++ [q + 1]) 1 0 R
    have hpass := fun j => pow_past_split ht (dot_front_past_split L q 1 1 0 R) j
    have inner : ∀ i j, FoamEq k n (some (eraseZeros (L ++ [q + 1] ++ 1 :: R))) [] []
        (blisterFoam L q 1 (1 :: R) (back ^ i * front ^ j))
        (blisterFoam L q 1 (1 :: R) (back ^ i) * thin ^ j) := fun i j =>
      blisterFoam_mul_out (by omega) (pow_mem_cells hb i) (pow_mem_cells ht j) (hpass j)
    have regroup : ∀ i j, FoamEq k n (some (eraseZeros (L ++ [q + 1 + 1] ++ R))) [] []
        (blisterFoam L (q + 1) 1 R (blisterFoam L q 1 (1 :: R) (back ^ i * front ^ j)))
        (blisterFoam L q 2 R (blisterFoam (L ++ [q]) 1 1 R (thinPair (L ++ [q]) R k i j))) := by
      intro i j
      have e := blisterFoam_reassoc (L := L) (a := q) (b := 1) (c := 1) (R := R) (n := n)
        (by omega) (X := back ^ i * front ^ j)
        (by simpa using mul_mem_cells (pow_mem_cells hb i) (pow_mem_cells hf j))
      simpa [thinPair, back, front] using e
    have top : FoamEq k n (some (eraseZeros (L ++ [q + 1 + 1] ++ R))) [] []
        (blisterFoam L (q + 1) 1 R (thin ^ p))
        (blisterFoam L (q + 1) 1 R (blisterFoam L q 1 (1 :: R) (back ^ q * front ^ p))) := by
      refine FoamEq.blisterFoam (by omega) ?_
      have e := (blisterFoam_top_front (k := k) (n := n) L q (1 :: R) (by omega)).mul_right
        (pow_mem_cells ht p)
      simpa [back] using ((inner q p).trans (by simpa [back] using e)).symm
    refine top.trans ((regroup q p).trans ?_)
    rcases Nat.lt_or_ge p q with hpq | hpq
    · have swap := (thinPair_swap (k := k) (L ++ [q]) R (n := n) (by omega) q p)
      have hq2 : q + 2 ≤ n := by omega
      have out : FoamEq k n (some (eraseZeros (L ++ [q + 2] ++ R))) [] []
          (blisterFoam L q 2 R (blisterFoam (L ++ [q]) 1 1 R (thinPair (L ++ [q]) R k p q))) 0 := by
        refine (regroup p q).symm.trans ?_
        have e := (inner p q).trans ((ih L (1 :: R) p (by omega) hpq).mul_right
          (pow_mem_cells ht q))
        have hz := FoamEq.blisterFoam (L := L) (R := R) (a := q + 1) (b := 1) h
          (X := blisterFoam L q 1 (1 :: R) (back ^ p * front ^ q)) (X' := 0)
          (by simpa [back] using e)
        rw [blisterFoam_zero] at hz
        exact hz
      have e := FoamEq.blisterFoam (L := L) (R := R) (a := q) (b := 2) hq2 (by simpa using swap)
      refine e.trans ?_
      rw [← neg_one_smul k, blisterFoam_smul]
      simpa using out.smul (-1 : k)
    · obtain rfl : p = q := by omega
      have e := thinPair_diagonal (k := k) (L ++ [p]) R (n := n) (by omega) p
      have hz := FoamEq.blisterFoam (L := L) (R := R) (a := p) (b := 2) (n := n) (by omega)
        (X := blisterFoam (L ++ [p]) 1 1 R (thinPair (L ++ [p]) R k p p)) (X' := 0)
        (by simpa using e)
      rw [blisterFoam_zero] at hz
      exact hz

/-- The dots of the back edge of a digon `1`, `r` are those of the front edge of `r`, `1`. -/
theorem blisterFoam_back_eq_front (L : List ℕ) (r : ℕ) (R : List ℕ) (p : ℕ) (h : 1 + r ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R))) [] []
      (blisterFoam L 1 r R (pieceCell k L (.dot 1 0) (r :: R) ^ p))
      (((-1 : k) ^ r) • blisterFoam L r 1 R (pieceCell k (L ++ [r]) (.dot 1 0) R ^ p)) := by
  refine FoamEq.of_rel_sub ?_ (blisterFoam_mem h (pow_mem_cells
    (by simpa using pieceCell_dot_mem (k := k) (n := n) L 1 0 (r :: R)) p))
    (Submodule.smul_mem _ _ ?_)
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inr (.inl (.inr (.inr ⟨L, r, 1, R, 1, MvPolynomial.X 0 ^ p,
      ⟨0, by simp⟩, ⟨Finsupp.single 0 p, by rw [MvPolynomial.X_pow_eq_monomial]⟩,
      by rw [Nat.add_comm r 1], rfl, rfl, ?_⟩)))))
    simp [blisterFoam, placed, facetDecor_X_pow]
  · rw [Nat.add_comm 1 r]
    exact blisterFoam_mem (by omega) (pow_mem_cells
      (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [r]) 1 0 R) p)

/-- Fewer than `r` dots on the back edge of a digon `1`, `r` give zero. -/
theorem blisterFoam_low_back (L : List ℕ) (r : ℕ) (R : List ℕ) (p : ℕ) (h : 1 + r ≤ n)
    (hp : p < r) :
    FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R))) [] []
      (blisterFoam L 1 r R (pieceCell k L (.dot 1 0) (r :: R) ^ p)) 0 := by
  refine (blisterFoam_back_eq_front L r R p h).trans ?_
  rw [Nat.add_comm 1 r]
  simpa using (blisterFoam_low_front r L R p (by omega) hp).smul ((-1 : k) ^ r)

/-- `r` dots on the back edge of a digon `1`, `r` give the facet up to `(-1)^r`. -/
theorem blisterFoam_top_back (L : List ℕ) (r : ℕ) (R : List ℕ) (h : 1 + r ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R))) [] []
      (blisterFoam L 1 r R (pieceCell k L (.dot 1 0) (r :: R) ^ r)) (((-1 : k) ^ r) • 1) :=
  blister_top_right h

end FoamCat
