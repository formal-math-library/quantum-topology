/-
The bubbles of the rungs in foams.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.FoamCategories.Foamation.BlisterLow

/-!
# The bubbles of the rungs

A cup of two rungs, `m` dots on the rung of `E` and the cap: for `m` below the degree zero value
the bubble vanishes and at that value it is the identity up to the sign `(-1)^b`, where `b` is
the label of the right upright of the cup.

* `FoamCat.zip_mul_unzip`: a zip followed by the unzip is a sum of decorations.
* `FoamCat.cupEF_dot_capEF`, `FoamCat.cupFE_dot_capFE`: the bubbles.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A zip followed by the unzip is the box sum of decorations of the two facets. -/
theorem zip_mul_unzip (L : List ℕ) (c a : ℕ) (R : List ℕ) (ha : 0 < a) (hc : 0 < c)
    (h : c + a ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [c, a] ++ R))) [] []
      (pieceCell k L (.zip c a) R * pieceCell k L (.unzip c a) R)
      (boxSum k a c fun P Q => facetDecor k (L ++ [c]) a R P * facetDecor k L c (a :: R) Q) := by
  have ho : some (eraseZeros (L ++ [c, a] ++ R)) = some (eraseZeros (L ++ [c, 0, a] ++ R)) := by
    simp [eraseZeros_append, eraseZeros_cons hc.ne', eraseZeros_cons_zero]
  have hA := mergeAssoc_mem (k := k) (n := n) L c 0 a R (by omega)
  have hC := mergeCoassoc_mem (k := k) (n := n) L c 0 a R (by omega)
  have hP : ∀ P, facetDecor k (L ++ [c]) a R P ∈
      foamCells k n (some (eraseZeros (L ++ [c, a] ++ R))) [] [] := fun P => by
    simpa using facetDecor_mem (k := k) (n := n) (L ++ [c]) a R P
  have hQ : ∀ Q, facetDecor k L c (a :: R) Q ∈
      foamCells k n (some (eraseZeros (L ++ [c, a] ++ R))) [] [] := fun Q => by
    simpa using facetDecor_mem (k := k) (n := n) L c (a :: R) Q
  have hz := pieceCell_zip_mem (k := k) (n := n) L c a R h
  have hu := pieceCell_unzip_mem (k := k) (n := n) L c a R h
  have seam := (FoamEq.mul_left hz ((mergeAssoc_mul_mergeCoassoc (k := k) L c 0 a R
    (n := n) (by omega)).whisk (splitWord L c a) []
    ho (X := splitWord L c a ++ mergeWord L c a)
    (Y := splitWord L c a ++ mergeWord L c a) (by simp [mergeRight, mergeWord])
    (by simp [mergeRight, mergeWord]))).mul_right hu
  simp only [map_mul, map_one, mul_one] at seam
  refine seam.symm.trans ?_
  refine FoamEq.of_rel_sub ?_ ?_ (Submodule.sum_mem _ fun α _ =>
    Submodule.smul_mem _ _ (mul_mem_cells (hP _) (hQ _)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inr ⟨by simp, .inr (.inr (.inl ⟨L, a, c, 0, R, ha, hc, by simp, ?_, ?_, ?_⟩))⟩)
    · simp [squareN, splitWord, mergeWord]
    · simp [squareN, splitWord, mergeWord]
    · rw [if_pos (by omega)]
      simp [squareToI, squareToN, squareN, squareI, squareSum, placed, splitWord, mergeWord,
        pieceCell, FoamPiece.labels, mul_assoc]
  · refine mul_mem_cells (mul_mem_cells hz (mul_mem_cells (y := splitWord L c a ++ mergeWord L c a)
      (whisk_mem _ _ hA ho (by simp [mergeRight, mergeWord]) (by simp [mergeLeft, mergeWord]))
      (whisk_mem _ _ hC ho (by simp [mergeLeft, mergeWord]) (by simp [mergeRight, mergeWord]))))
      hu

/-- The elementary functions of the front facet of three pass the split of the other two. -/
theorem elemSymm_past_split (L : List ℕ) (a b c : ℕ) (z : ℤ) (R : List ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ c :: R))) (splitWord L a b) (splitWord L a b)
      (whisk k (splitWord L a b) [] (facetDecor k (L ++ [a + b]) c R (elemSymm k c z)))
      (whisk k [] (splitWord L a b) (facetDecor k (L ++ [a, b]) c R (elemSymm k c z))) := by
  unfold elemSymm
  split_ifs
  · simpa using FoamEq.refl (1 : FoamCell k)
  · simpa [facetDecor_X] using dot_front_past_split (k := k) (n := n) L a b c _ R
  · simpa [facetDecor] using FoamEq.refl (0 : FoamCell k)

/-- The elementary functions of the back facet of three pass the split of the other two. -/
theorem elemSymm_past_split_right (L : List ℕ) (c a b : ℕ) (z : ℤ) (R : List ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [c] ++ [a + b] ++ R))) (splitWord (L ++ [c]) a b)
      (splitWord (L ++ [c]) a b)
      (whisk k (splitWord (L ++ [c]) a b) []
        (facetDecor k L c ((a + b) :: R) (elemSymm k c z)))
      (whisk k [] (splitWord (L ++ [c]) a b)
        (facetDecor k L c (a :: b :: R) (elemSymm k c z))) := by
  unfold elemSymm
  split_ifs
  · simpa using FoamEq.refl (1 : FoamCell k)
  · simpa [facetDecor_X] using dot_past_splitWord_right (k := k) (n := n) L a b [] c _ R
  · simpa [facetDecor] using FoamEq.refl (0 : FoamCell k)

variable (L : List ℕ) (a b : ℕ) (R : List ℕ)

/-- A clockwise bubble of a rung with at most `a - b` dots. -/
theorem cupEF_dot_capEF (m : ℕ) (ha : a + 1 ≤ n) (hm : m + b ≤ a) :
    FoamEq k n (some (eraseZeros (L ++ [a + 1, b] ++ R))) [] []
      (cupEFFoam k L a b R * whisk k [] (fRung L a b 1) (dotFoam k L a b R) ^ m *
        capEFFoam k L a b R)
      (if m + b = a then ((-1 : k) ^ b) • 1 else 0) := by
  let o₃ := some (eraseZeros (L ++ [a, 1, b] ++ R))
  let x : FoamCell k := pieceCell k (L ++ [a]) (.dot 1 0) (b :: R)
  let E : ℕ → FoamCell k := fun j => facetDecor k (L ++ [a, 1]) b R (elemSymm k b (j : ℤ))
  let E' : ℕ → FoamCell k := fun j => facetDecor k (L ++ [a + 1]) b R (elemSymm k b (j : ℤ))
  have hx : x ∈ foamCells k n o₃ [] [] := by
    simpa [x, o₃] using pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 (b :: R)
  have hE : ∀ j, E j ∈ foamCells k n o₃ [] [] := fun j => by
    simpa [E, o₃] using facetDecor_mem (k := k) (n := n) (L ++ [a, 1]) b R (elemSymm k b (j : ℤ))
  have hE' : ∀ j, E' j ∈ foamCells k n (some (eraseZeros (L ++ [a + 1] ++ b :: R))) [] [] :=
    fun j => by
      simpa [E'] using facetDecor_mem (k := k) (n := n) (L ++ [a + 1]) b R (elemSymm k b (j : ℤ))
  have hz : pieceCell k (L ++ [a]) (.zip 1 b) R ∈ foamCells k n o₃ []
      (splitWord (L ++ [a]) 1 b ++ mergeWord (L ++ [a]) 1 b) := by
    simpa [o₃] using pieceCell_zip_mem (k := k) (n := n) (L ++ [a]) 1 b R (by omega)
  have hu : pieceCell k (L ++ [a]) (.unzip 1 b) R ∈ foamCells k n o₃
      (splitWord (L ++ [a]) 1 b ++ mergeWord (L ++ [a]) 1 b) [] := by
    simpa [o₃] using pieceCell_unzip_mem (k := k) (n := n) (L ++ [a]) 1 b R (by omega)
  have inner : FoamEq k n o₃ [] []
      (pieceCell k (L ++ [a]) (.zip 1 b) R *
        whisk k [] (splitWord (L ++ [a]) 1 b ++ mergeWord (L ++ [a]) 1 b) (x ^ m) *
        pieceCell k (L ++ [a]) (.unzip 1 b) R)
      (∑ j : Fin (b + 1), ((-1 : k) ^ (b - (j : ℕ))) • (x ^ (m + (b - (j : ℕ))) * E j)) := by
    have e₁ : FoamEq k n o₃ [] (splitWord (L ++ [a]) 1 b ++ mergeWord (L ++ [a]) 1 b)
        (x ^ m * pieceCell k (L ++ [a]) (.zip 1 b) R)
        (pieceCell k (L ++ [a]) (.zip 1 b) R *
          whisk k [] (splitWord (L ++ [a]) 1 b ++ mergeWord (L ++ [a]) 1 b) (x ^ m)) := by
      simpa using FoamEq.exchange hz (wordAct_nil _) (pow_mem_cells hx m)
    have e₂ : FoamEq k n o₃ [] []
        (pieceCell k (L ++ [a]) (.zip 1 b) R * pieceCell k (L ++ [a]) (.unzip 1 b) R)
        (∑ j : Fin (b + 1), ((-1 : k) ^ (b - (j : ℕ))) • (E j * x ^ (b - (j : ℕ)))) := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [pieceCell, FoamPiece.labels, E, elemSymm, FoamEq.refl]
      · have e := zip_mul_unzip (k := k) (n := n) (L ++ [a]) 1 b R hb Nat.one_pos (by omega)
        rw [boxSum_one_right] at e
        simpa [o₃, E, x, facetDecor_X_pow] using e
    have e₃ := (e₁.symm.mul_right hu).trans ((FoamEq.of_eq (mul_assoc _ _ _)).trans
      (FoamEq.mul_left (pow_mem_cells hx m) e₂))
    refine e₃.trans ?_
    rw [Finset.mul_sum]
    refine FoamEq.sum _ fun j _ => ?_
    rw [mul_smul_comm]
    refine FoamEq.smul _ ?_
    rw [pow_add, mul_assoc]
    exact FoamEq.mul_left (pow_mem_cells hx m)
      (FoamEq.decor_comm (hE j) (pow_mem_cells hx _))
  have key := FoamEq.blisterFoam (L := L) (R := b :: R) (a := a) (b := 1) (n := n) ha
    (by simpa [o₃] using inner)
  refine FoamEq.trans ?_ (((by simpa using key : FoamEq k n
    (some (eraseZeros (L ++ [a + 1, b] ++ R))) [] [] _ _)).trans ?_)
  · refine FoamEq.of_eq ?_
    simp [cupEFFoam, capEFFoam, dotFoam, fRung, placed, blisterFoam, whisk_whisk, map_pow,
      x, mul_assoc]
  rw [blisterFoam_sum]
  have value : ∀ j : Fin (b + 1), FoamEq k n (some (eraseZeros (L ++ [a + 1, b] ++ R))) [] []
      (blisterFoam L a 1 (b :: R)
        (((-1 : k) ^ (b - (j : ℕ))) • (x ^ (m + (b - (j : ℕ))) * E j)))
      (if (j : ℕ) = 0 ∧ m + b = a then ((-1 : k) ^ b) • 1 else 0) := by
    intro j
    rw [blisterFoam_smul]
    have out := blisterFoam_mul_out (L := L) (R := b :: R) (a := a) (b := 1) (n := n) ha
      (X := x ^ (m + (b - (j : ℕ)))) (E := E' j) (E' := E j)
      (by simpa [o₃] using pow_mem_cells hx (m + (b - (j : ℕ)))) (hE' j)
      (elemSymm_past_split (k := k) L a 1 b _ R)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at out ⊢
    refine (out.smul _).trans ?_
    rcases Decidable.em ((j : ℕ) = 0 ∧ m + b = a) with ⟨hj, rfl⟩ | hne
    · rw [if_pos ⟨hj, rfl⟩, hj, Nat.sub_zero]
      have top := (blisterFoam_top_front (k := k) L (m + b) (b :: R) ha).mul_right (hE' 0)
      have he : E' 0 = 1 := by simp [E', elemSymm]
      simpa [x, he] using top.smul ((-1 : k) ^ b)
    · rw [if_neg hne]
      have hp : m + (b - (j : ℕ)) < a := by omega
      have low := (blisterFoam_low_front (k := k) a L (b :: R) _ ha hp).mul_right (hE' j)
      simpa [x] using low.smul ((-1 : k) ^ (b - (j : ℕ)))
  refine (FoamEq.sum _ fun j _ => value j).trans (FoamEq.of_eq ?_)
  rw [Finset.sum_eq_single_of_mem (0 : Fin (b + 1)) (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    rw [if_neg fun h => hj (Fin.ext h.1)]

/-- A counterclockwise bubble of a rung with at most `b - a` dots. -/
theorem cupFE_dot_capFE (m : ℕ) (hb : b + 1 ≤ n) (hm : m + a ≤ b) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ R))) [] []
      (cupFEFoam k L a b R * whisk k (fRung L a b 1) [] (dotFoam k L a b R) ^ m *
        capFEFoam k L a b R)
      (if m + a = b then ((-1 : k) ^ b) • 1 else 0) := by
  let o₃ := some (eraseZeros (L ++ [a, 1, b] ++ R))
  let x : FoamCell k := pieceCell k (L ++ [a]) (.dot 1 0) (b :: R)
  let E : ℕ → FoamCell k := fun j => facetDecor k L a (1 :: b :: R) (elemSymm k a (j : ℤ))
  let E' : ℕ → FoamCell k := fun j => facetDecor k L a ((1 + b) :: R) (elemSymm k a (j : ℤ))
  have hx : x ∈ foamCells k n o₃ [] [] := by
    simpa [x, o₃] using pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 (b :: R)
  have hE : ∀ j, E j ∈ foamCells k n o₃ [] [] := fun j => by
    simpa [E, o₃] using facetDecor_mem (k := k) (n := n) L a (1 :: b :: R) (elemSymm k a (j : ℤ))
  have hE' : ∀ j, E' j ∈ foamCells k n (some (eraseZeros (L ++ [a] ++ [1 + b] ++ R))) [] [] :=
    fun j => by
      simpa [E'] using facetDecor_mem (k := k) (n := n) L a ((1 + b) :: R) (elemSymm k a (j : ℤ))
  have hz : pieceCell k L (.zip a 1) (b :: R) ∈ foamCells k n o₃ []
      (splitWord L a 1 ++ mergeWord L a 1) := by
    simpa [o₃] using pieceCell_zip_mem (k := k) (n := n) L a 1 (b :: R) (by omega)
  have hu : pieceCell k L (.unzip a 1) (b :: R) ∈ foamCells k n o₃
      (splitWord L a 1 ++ mergeWord L a 1) [] := by
    simpa [o₃] using pieceCell_unzip_mem (k := k) (n := n) L a 1 (b :: R) (by omega)
  have inner : FoamEq k n o₃ [] []
      (pieceCell k L (.zip a 1) (b :: R) *
        whisk k (splitWord L a 1 ++ mergeWord L a 1) [] (x ^ m) *
        pieceCell k L (.unzip a 1) (b :: R))
      (∑ j : Fin (a + 1), ((-1 : k) ^ (a - (j : ℕ))) • (x ^ (m + (j : ℕ)) * E (a - (j : ℕ)))) := by
    have hact : wordAct (webAct n) [] o₃ = o₃ := rfl
    have e₁ : FoamEq k n o₃ [] (splitWord L a 1 ++ mergeWord L a 1)
        (pieceCell k L (.zip a 1) (b :: R) *
          whisk k (splitWord L a 1 ++ mergeWord L a 1) [] (x ^ m))
        (x ^ m * pieceCell k L (.zip a 1) (b :: R)) := by
      simpa using FoamEq.exchange (pow_mem_cells hx m) hact hz
    have e₂ : FoamEq k n o₃ [] []
        (pieceCell k L (.zip a 1) (b :: R) * pieceCell k L (.unzip a 1) (b :: R))
        (∑ j : Fin (a + 1), ((-1 : k) ^ (a - (j : ℕ))) • (x ^ (j : ℕ) * E (a - (j : ℕ)))) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [pieceCell, FoamPiece.labels, E, elemSymm, FoamEq.refl]
      · have e := zip_mul_unzip (k := k) (n := n) L a 1 (b :: R) Nat.one_pos ha (by omega)
        rw [boxSum_one_left] at e
        simpa [o₃, E, x, facetDecor_X_pow] using e
    have e₃ := (e₁.mul_right hu).trans ((FoamEq.of_eq (mul_assoc _ _ _)).trans
      (FoamEq.mul_left (pow_mem_cells hx m) e₂))
    refine e₃.trans (FoamEq.of_eq ?_)
    simp [Finset.mul_sum, pow_add, mul_assoc]
  have key := FoamEq.blisterFoam (L := L ++ [a]) (R := R) (a := 1) (b := b) (n := n) (by omega)
    (by simpa [o₃] using inner)
  refine FoamEq.trans ?_ (((by simpa [Nat.add_comm 1 b] using key : FoamEq k n
    (some (eraseZeros (L ++ [a, b + 1] ++ R))) [] [] _ _)).trans ?_)
  · refine FoamEq.of_eq ?_
    simp [cupFEFoam, capFEFoam, dotFoam, fRung, placed, blisterFoam, whisk_whisk, map_pow,
      x, mul_assoc]
  rw [blisterFoam_sum]
  have value : ∀ j : Fin (a + 1), FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ R))) [] []
      (blisterFoam (L ++ [a]) 1 b R
        (((-1 : k) ^ (a - (j : ℕ))) • (x ^ (m + (j : ℕ)) * E (a - (j : ℕ)))))
      (if (j : ℕ) = a ∧ m + a = b then ((-1 : k) ^ b) • 1 else 0) := by
    intro j
    rw [blisterFoam_smul]
    have out := blisterFoam_mul_out (L := L ++ [a]) (R := R) (a := 1) (b := b) (n := n) (by omega)
      (X := x ^ (m + (j : ℕ))) (E := E' (a - (j : ℕ))) (E' := E (a - (j : ℕ)))
      (by simpa [o₃] using pow_mem_cells hx (m + (j : ℕ))) (hE' _)
      (elemSymm_past_split_right (k := k) L a 1 b _ R)
    simp only [Nat.add_comm b 1, List.append_assoc, List.cons_append, List.nil_append] at out ⊢
    refine (out.smul _).trans ?_
    rcases Decidable.em ((j : ℕ) = a ∧ m + a = b) with ⟨hj, rfl⟩ | hne
    · rw [if_pos ⟨hj, rfl⟩, hj, Nat.sub_self]
      have top := (blisterFoam_top_back (k := k) (L ++ [a]) (m + a) R (n := n) (by omega)).mul_right
        (hE' 0)
      have he : E' 0 = 1 := by simp [E', elemSymm]
      simpa [x, he] using top
    · rw [if_neg hne]
      have hp : m + (j : ℕ) < b := by omega
      have low := (blisterFoam_low_back (k := k) (L ++ [a]) b R _ (n := n) (by omega) hp).mul_right
        (hE' (a - (j : ℕ)))
      simpa [x] using low.smul ((-1 : k) ^ (a - (j : ℕ)))
  refine (FoamEq.sum _ fun j _ => value j).trans (FoamEq.of_eq ?_)
  rw [Finset.sum_eq_single_of_mem (Fin.last a) (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    rw [if_neg fun h => hj (Fin.ext h.1)]

end FoamCat
