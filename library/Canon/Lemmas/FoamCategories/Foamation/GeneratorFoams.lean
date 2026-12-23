/-
The foams of the generators of the categorified quantum group join their ladders.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.Crossings
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.Crossing
import Canon.Lemmas.FoamCategories.Sideways.RungAdjoint

/-!
# The foams of the generators join their ladders

* `FoamCat.generatorFoam`: the foam of a generating diagram.
* `FoamCat.dotFoam_mem`, `FoamCat.crossSameFoam_mem`, `FoamCat.crossUpFoam_mem`,
  `FoamCat.crossDownFoam_mem`, `FoamCat.crossFar_mem`,
  `FoamCat.cupEFFoam_mem`, `FoamCat.capEFFoam_mem`, `FoamCat.cupFEFoam_mem`,
  `FoamCat.capFEFoam_mem`: each composite is a foam between the ladders of its words.
* `FoamCat.isDeg_dotFoam` and the like: their degrees.
-/

universe u

open PresentedBicategory KacMoody

namespace FoamCat

open FoamHomogeneous

variable (k : Type u) [CommRing k] {m : ℕ} in
/-- The combination of foams drawn for a generating diagram at the weight `λ` of its right
region, with `b = λ_{i+1}`: a dot gives a dot on the rung, crossings the seam crossings and
exchanges of the sheets, the cup `1 ⇒ F_i E_i` `(-1)^(b+1)` times `cupFE`, the cap `E_i F_i ⇒ 1`
`(-1)^b` times `capEF`, and the other cup and cap `cupEF` and `capFE` times the sign `glBubble`.
It is read only between the ladders of the two sides. -/
noncomputable def generatorFoam :
    Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)) → FoamCell k
  | Sum.inl (i, lam) =>
    dotFoam k ((labels lam).take i) (lam (leftUpright i)).toNat
      ((lam (rightUpright i)).toNat - 1) ((labels lam).drop (i + 2))
  | Sum.inr (Sum.inl (i, j, lam)) => crossFoam k i j lam
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) =>
    (-1 : k) ^ ((lam (rightUpright i)).toNat + 1) •
      cupFEFoam k ((labels lam).take i) (lam (leftUpright i)).toNat
        ((lam (rightUpright i)).toNat - 1) ((labels lam).drop (i + 2))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) =>
    (-1 : k) ^ (lam (rightUpright i)).toNat •
      capEFFoam k ((labels lam).take i) ((lam (leftUpright i)).toNat - 1)
        (lam (rightUpright i)).toNat ((labels lam).drop (i + 2))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) =>
    (glBubble k m lam i : k) •
      cupEFFoam k ((labels lam).take i) ((lam (leftUpright i)).toNat - 1)
        (lam (rightUpright i)).toNat ((labels lam).drop (i + 2))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) =>
    (glBubble k m lam i : k) •
      capFEFoam k ((labels lam).take i) (lam (leftUpright i)).toNat
        ((lam (rightUpright i)).toNat - 1) ((labels lam).drop (i + 2))

variable {k : Type u} [CommRing k] {n : ℕ} (L : List ℕ) (a b c d : ℕ) (K R : List ℕ)

/-- A dot on a rung of `E` is a foam on it. -/
theorem dotFoam_mem :
    dotFoam k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ R)))
      (eRung L a b 1) (eRung L a b 1) :=
  placed_mem _ _ (pieceCell_dot_mem (L ++ [a]) 1 0 (b :: R))
    (by rw [wordAct_splitWord' (L ++ [a]) 1 b R (by simp [add_comm 1 b])]; simp)
    (by simp [eRung]) (by simp [eRung])

/-- The crossing of one colour is the crossing of two rungs. -/
theorem crossSameFoam_eq : crossSameFoam k L a b R = eeCrossing k L a b R := by
  simp [crossSameFoam, eeCrossing, eeToDigon, eeFromDigon, digonCapCup, placed, mul_assoc]

/-- The crossing of one colour is a foam on two rungs. -/
theorem crossSameFoam_mem (h : a + 2 ≤ n) :
    crossSameFoam k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 2] ++ R)))
      (eeWeb L a b) (eeWeb L a b) :=
  crossSameFoam_eq (k := k) L a b R ▸ eeCrossing_mem h

/-- The crossing to a larger neighbour is a foam between the two orders of the rungs. -/
theorem crossUpFoam_mem (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    crossUpFoam k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
      (upWeb L a b c) (downWeb L a b c) :=
  mul_mem_cells (mul_mem_cells (mul_mem_cells (upSquare_mem hb).1 exchangeSplits_mem.1)
    (exchangeMerges_mem ha (by omega)).1) (exchangeMergeSplit_mem ha).1

/-- The crossing back is a foam between the two orders of the rungs. -/
theorem crossDownFoam_mem (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    crossDownFoam k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
      (downWeb L a b c) (upWeb L a b c) :=
  mul_mem_cells (mul_mem_cells (mul_mem_cells (exchangeMergeSplit_mem ha).2
    (exchangeMerges_mem ha (by omega)).2) exchangeSplits_mem.2) (upSquare_mem hb).2

/-- The ladder of `E_i E_j` for distant `i < j`. -/
abbrev farWeb : List WebStep :=
  eRung L a b 1 ++ eRung (L ++ [a, b + 1] ++ K) c d 1

/-- The ladder of `E_j E_i` for distant `i < j`. -/
abbrev farWeb' : List WebStep :=
  eRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1

/-- The crossings of distant rungs are foams between the two orders of the rungs. -/
theorem crossFar_mem (ha : a + 1 ≤ n) (hc : c + 1 ≤ n) :
    crossFarFoam k L a b c d R K ∈
        foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
          (farWeb L a b c d K) (farWeb' L a b c d K) ∧
      crossFarInvFoam k L a b c d R K ∈
        foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
          (farWeb' L a b c d K) (farWeb L a b c d K) := by
  have i₁ := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) K (.merge c 1)
    (d :: R) trivial hc
  have i₂ := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) (K ++ [c])
    (.split 1 d) R trivial trivial
  have i₃ := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: K) (.merge c 1)
    (d :: R) ha hc
  have i₄ := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: K ++ [c])
    (.split 1 d) R ha trivial
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_assoc, List.cons_append,
    List.nil_append] at i₁ i₂ i₃ i₄
  have hA : wordAct (webAct n) (splitWord (L ++ [a]) 1 b)
      (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R))) =
        some (eraseZeros (L ++ [a, 1, b] ++ K ++ [c, d + 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [a]) 1 b (K ++ [c, d + 1] ++ R) (by simp [add_comm 1 b])]
    simp
  have hB : wordAct (webAct n) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d)
      (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R))) =
        some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, 1, d] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [a, b + 1] ++ K ++ [c]) 1 d R (by simp [add_comm 1 d])]
    simp
  have hC : wordAct (webAct n)
      (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b)
      (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R))) =
        some (eraseZeros (L ++ [a, 1, b] ++ K ++ [c, 1, d] ++ R)) := by
    rw [wordAct_append, hA,
      wordAct_splitWord' (L ++ [a, 1, b] ++ K ++ [c]) 1 d R (by simp [add_comm 1 d])]
    simp
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hA hB hC
  constructor
  · refine mul_mem_cells (mul_mem_cells (mul_mem_cells
      (placed_mem (mergeWord L a 1) _ i₁.1 ?_ ?_ rfl) (placed_mem _ [] i₂.1 ?_ ?_ rfl))
      (placed_mem [] _ i₃.1 ?_ ?_ rfl)) (placed_mem _ _ i₄.1 ?_ ?_ ?_)
    all_goals simp_all [farWeb, farWeb', eRung, add_comm 1 b, add_comm 1 d, eraseZeros_append]
  · refine mul_mem_cells (mul_mem_cells (mul_mem_cells
      (placed_mem _ _ i₄.2 ?_ ?_ rfl) (placed_mem [] _ i₃.2 ?_ ?_ rfl))
      (placed_mem _ [] i₂.2 ?_ ?_ rfl)) (placed_mem (mergeWord L a 1) _ i₁.2 ?_ ?_ ?_)
    all_goals simp_all [farWeb, farWeb', eRung, add_comm 1 b, add_comm 1 d, eraseZeros_append]

/-- `cupFE` goes from the identity to `F_i E_i`. -/
theorem cupFEFoam_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    cupFEFoam k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ R)))
      [] (fRung L a b 1 ++ eRung L a b 1) :=
  (isWebAdjoint_rung L a b R ha hb).unit_mem

/-- `capEF` goes from `E_i F_i` to the identity. -/
theorem capEFFoam_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    capEFFoam k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a + 1, b] ++ R)))
      (eRung L a b 1 ++ fRung L a b 1) [] :=
  (isWebAdjoint_rung L a b R ha hb).counit_mem

/-- `cupEF` goes from the identity to `E_i F_i`. -/
theorem cupEFFoam_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    cupEFFoam k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a + 1, b] ++ R)))
      [] (eRung L a b 1 ++ fRung L a b 1) := by
  refine mul_mem_cells (placed_mem [] [] (pieceCell_cup_mem L a 1 (b :: R) ha) ?_ rfl rfl)
    (placed_mem _ _ (pieceCell_zip_mem (L ++ [a]) 1 b R (by omega)) ?_ ?_ ?_)
  · simp
  · rw [wordAct_splitWord' L a 1 (b :: R) (by simp)]; simp
  · simp
  · simp [eRung, fRung]

/-- `capFE` goes from `F_i E_i` to the identity. -/
theorem capFEFoam_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    capFEFoam k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ R)))
      (fRung L a b 1 ++ eRung L a b 1) [] := by
  refine mul_mem_cells (placed_mem _ _ (pieceCell_unzip_mem L a 1 (b :: R) ha) ?_ ?_ rfl)
    (placed_mem [] [] (pieceCell_cap_mem (L ++ [a]) 1 b R (by omega)) ?_ ?_ ?_)
  · rw [wordAct_splitWord' (L ++ [a]) 1 b R (by simp [add_comm 1 b])]; simp
  · simp [eRung, fRung]
  · simp [add_comm 1 b]
  · simp
  · simp

/-- A dot has degree `2`. -/
theorem isDeg_dotFoam : IsDeg (dotFoam k L a b R) 2 :=
  of_eq (isDeg_placed ..) (by simp [FoamGen.degree])

/-- The crossing of one colour has degree `-2`. -/
theorem isDeg_crossSameFoam : IsDeg (crossSameFoam k L a b R) (-2) :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..)
      (isDeg_whisk _ _ (isDeg_mergeCoassoc ..))) (isDeg_placed ..))
    (isDeg_whisk _ _ (isDeg_mul (isDeg_pieceCell ..) (isDeg_pieceCell ..))))
    (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_whisk _ _ (isDeg_mergeAssoc ..)))
      (isDeg_placed ..))) (by simp [FoamGen.degree])

/-- The crossing to a larger neighbour has degree `1`. -/
theorem isDeg_crossUpFoam : IsDeg (crossUpFoam k L a b c R) 1 :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_squareToN ..))
    (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..)) (by simp [FoamGen.degree])

/-- The crossing back has degree `1`. -/
theorem isDeg_crossDownFoam : IsDeg (crossDownFoam k L a b c R) 1 :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
    (isDeg_placed ..)) (isDeg_whisk _ _ (isDeg_squareToI ..))) (by simp [FoamGen.degree])

/-- Exchanging distant rungs has degree `0`. -/
theorem isDeg_crossFar : IsDeg (crossFarFoam k L a b c d R K) 0 ∧
    IsDeg (crossFarInvFoam k L a b c d R K) 0 :=
  ⟨of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
      (isDeg_placed ..)) (isDeg_placed ..)) (by simp [FoamGen.degree]),
    of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
      (isDeg_placed ..)) (isDeg_placed ..)) (by simp [FoamGen.degree])⟩

/-- The degrees of the cups and caps. -/
theorem isDeg_cupsCaps :
    IsDeg (cupEFFoam k L a b R) ((b : ℤ) - a) ∧ IsDeg (capEFFoam k L a b R) ((b : ℤ) - a) ∧
      IsDeg (cupFEFoam k L a b R) ((a : ℤ) - b) ∧
      IsDeg (capFEFoam k L a b R) ((a : ℤ) - b) :=
  ⟨of_eq (isDeg_mul (isDeg_placed ..) (isDeg_placed ..)) (by simp [FoamGen.degree]; ring),
    of_eq (isDeg_mul (isDeg_placed ..) (isDeg_placed ..)) (by simp [FoamGen.degree]; ring),
    of_eq (isDeg_mul (isDeg_placed ..) (isDeg_placed ..)) (by simp [FoamGen.degree]; ring),
    of_eq (isDeg_mul (isDeg_placed ..) (isDeg_placed ..)) (by simp [FoamGen.degree]; ring)⟩

end FoamCat
