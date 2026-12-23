/-
Blisters on a 2-facet.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Composites
import Canon.Lemmas.FoamCategories.FoamCalculus.Congruence

/-!
# Blisters on a 2-facet

The blister and nilHecke relations for two 1-facets: a blister with a dot in front is `1`, with a
dot at the back `-1`, the identity of the digon is the difference of the two dotted composites of
cap and cup, and a blister without dots is zero over any ring.

* `FoamCat.digonDot`, `FoamCat.digonDotBack`: a dot on the front or back edge of a digon.
* `FoamCat.blister_dot`, `FoamCat.blister_dotBack`, `FoamCat.digon_eq`, `FoamCat.blister_eq_zero`.
* `FoamCat.digonCapCup_comm`, `FoamCat.digon_eq'`: the two dots together commute with cap and
  cup, and the identity of the digon with the dots on the other side.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

section Polynomials

variable (L : List ℕ) (a : ℕ) (R : List ℕ)

/-- The undecorated facet is the identity foam. -/
@[simp]
theorem facetDecor_one : facetDecor k L a R 1 = 1 := by
  rcases subsingleton_or_nontrivial k with h | h
  · have : Subsingleton (FoamCell k) := Module.subsingleton k _
    exact Subsingleton.elim _ _
  classical
  simp [facetDecor, MvPolynomial.support_one]

/-- The decoration `e_1` of a `1`-facet is a dot. -/
theorem facetDecor_X_zero :
    facetDecor k L 1 R (MvPolynomial.X 0) = pieceCell k L (.dot 1 0) R := by
  rcases subsingleton_or_nontrivial k with h | h
  · have : Subsingleton (FoamCell k) := Module.subsingleton k _
    exact Subsingleton.elim _ _
  classical
  simp [facetDecor, MvPolynomial.X, List.finRange_succ]

/-- The Schur function of no columns is `1`. -/
@[simp]
theorem columnSchur_of_isEmpty (c : Fin 0 → ℕ) : columnSchur k a c = 1 := by
  simp [columnSchur]

/-- The Schur function of one column is an elementary symmetric function. -/
theorem columnSchur_one (c : Fin 1 → ℕ) : columnSchur k a c = elemSymm k a (c 0) := by
  simp [columnSchur]

end Polynomials

variable (L R : List ℕ)

/-- A dot on the front edge of a digon of two 1-facets. -/
noncomputable def digonDot (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (mergeWord L 1 1) (splitWord L 1 1) (pieceCell k (L ++ [1]) (.dot 1 0) R)

/-- A dot on the back edge of a digon of two 1-facets. -/
noncomputable def digonDotBack (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (mergeWord L 1 1) (splitWord L 1 1) (pieceCell k L (.dot 1 0) (1 :: R))

/-- A dot on the front edge of a digon is a foam. -/
theorem digonDot_mem :
    digonDot L R k ∈ foamCells k n (some (eraseZeros (L ++ [2] ++ R)))
      (mergeWord L 1 1 ++ splitWord L 1 1) (mergeWord L 1 1 ++ splitWord L 1 1) :=
  whisk_mem _ _ (pieceCell_dot_mem (L ++ [1]) 1 0 R)
    ((wordAct_splitWord L 1 1 R).trans (by simp)) (by simp) (by simp)

/-- A dot on the back edge of a digon is a foam. -/
theorem digonDotBack_mem :
    digonDotBack L R k ∈ foamCells k n (some (eraseZeros (L ++ [2] ++ R)))
      (mergeWord L 1 1 ++ splitWord L 1 1) (mergeWord L 1 1 ++ splitWord L 1 1) :=
  whisk_mem _ _ (pieceCell_dot_mem L 1 0 (1 :: R))
    ((wordAct_splitWord L 1 1 R).trans (by simp)) (by simp) (by simp)

/-- A blister with a dot in front is the identity. -/
theorem blister_dot (h : 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) [] []
      (pieceCell k L (.cup 1 1) R * digonDot L R k * pieceCell k L (.cap 1 1) R) 1 := by
  have hm : pieceCell k L (.cup 1 1) R * digonDot L R k * pieceCell k L (.cap 1 1) R ∈
      foamCells k n (some (eraseZeros (L ++ [2] ++ R))) [] [] :=
    mul_mem_cells (mul_mem_cells (pieceCell_cup_mem L 1 1 R h) (digonDot_mem L R))
      (pieceCell_cap_mem L 1 1 R h)
  refine (FoamEq.of_rel_sub ?_ (one_mem_cells _ _) hm).symm
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inr (.inl (.inr (.inl ⟨L, 1, R, fun _ => 0, antitone_const, rfl, rfl, rfl, ?_⟩)))))
  simp [placed, digonDot, facetDecor_X_zero]

/-- A blister with a dot at the back is minus the identity. -/
theorem blister_dotBack (h : 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) [] []
      (pieceCell k L (.cup 1 1) R * digonDotBack L R k * pieceCell k L (.cap 1 1) R) (-1) := by
  have hcup := pieceCell_cup_mem (k := k) L 1 1 R h
  have hcap := pieceCell_cap_mem (k := k) L 1 1 R h
  have hf : pieceCell k L (.cup 1 1) R * digonDot L R k * pieceCell k L (.cap 1 1) R ∈
      foamCells k n (some (eraseZeros (L ++ [2] ++ R))) [] [] :=
    mul_mem_cells (mul_mem_cells hcup (digonDot_mem L R)) hcap
  have hb : pieceCell k L (.cup 1 1) R * digonDotBack L R k * pieceCell k L (.cap 1 1) R ∈
      foamCells k n (some (eraseZeros (L ++ [2] ++ R))) [] [] :=
    mul_mem_cells (mul_mem_cells hcup (digonDotBack_mem L R)) hcap
  have hrel : FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) [] []
      (pieceCell k L (.cup 1 1) R * digonDotBack L R k * pieceCell k L (.cap 1 1) R)
      ((-1 : k) ^ (1 * 1) •
        (pieceCell k L (.cup 1 1) R * digonDot L R k * pieceCell k L (.cap 1 1) R)) := by
    refine FoamEq.of_rel_sub ?_ hb (Submodule.smul_mem _ _ hf)
    simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inr (.inl (.inr (.inr ⟨L, 1, 1, R, 1, MvPolynomial.X 0, ⟨0, rfl⟩,
      ⟨Finsupp.single 0 1, rfl⟩, rfl, rfl, rfl, ?_⟩)))))
    simp [placed, digonDot, digonDotBack, facetDecor_X_zero]
  refine hrel.trans ?_
  simpa using (blister_dot (k := k) L R h).smul (-1 : k)

/-- The partitions in the box with one row and one column. -/
theorem boxSum_one (f : MvPolynomial (Fin 1) k → MvPolynomial (Fin 1) k → FoamCell k) :
    boxSum k 1 1 f = f (MvPolynomial.X 0) 1 - f 1 (MvPolynomial.X 0) := by
  have hbox : boxPartitions 1 1 = {fun _ => 0, fun _ => 1} := by decide
  have h10 : (fun _ : Fin 1 => (0 : Fin (1 + 1))) ≠ fun _ => 1 := by decide
  rw [boxSum, hbox, Finset.sum_pair h10]
  simp [columnSchur_one, elemSymm, colLengths, sub_eq_neg_add]

/-- The identity of the digon. -/
theorem digon_eq (h : 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R)))
      (mergeWord L 1 1 ++ splitWord L 1 1) (mergeWord L 1 1 ++ splitWord L 1 1) 1
      (digonDot L R k * pieceCell k L (.cap 1 1) R * pieceCell k L (.cup 1 1) R -
        pieceCell k L (.cap 1 1) R * pieceCell k L (.cup 1 1) R * digonDotBack L R k) := by
  have hcup := pieceCell_cup_mem (k := k) L 1 1 R h
  have hcap := pieceCell_cap_mem (k := k) L 1 1 R h
  refine FoamEq.of_rel_sub ?_ (one_mem_cells _ _) (sub_mem
    (mul_mem_cells (mul_mem_cells (digonDot_mem L R) hcap) hcup)
    (mul_mem_cells (mul_mem_cells hcap hcup) (digonDotBack_mem L R)))
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inr (.inr (.inl ⟨L, 1, 1, R, rfl, rfl, rfl, ?_⟩))))
  simp [boxSum_one, placed, digonDot, digonDotBack, facetDecor_X_zero]

/-- A blister without dots is zero. -/
theorem blister_eq_zero (h : 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) [] []
      (pieceCell k L (.cup 1 1) R * pieceCell k L (.cap 1 1) R) 0 := by
  have hcup := pieceCell_cup_mem (k := k) L 1 1 R h
  have hcap := pieceCell_cap_mem (k := k) L 1 1 R h
  have e := (FoamEq.mul_left hcup (digon_eq (k := k) L R h)).mul_right hcap
  have hB := mul_mem_cells hcup hcap
  have e₁ := (blister_dot (k := k) L R h).mul_right hB
  have e₂ := FoamEq.mul_left hB (blister_dotBack (k := k) L R h)
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_neg, mul_assoc] at e e₁ e₂
  have e₃ := e.trans (e₁.sub e₂)
  simpa [FoamEq] using e₃

/-- Dot migration: an elementary symmetric function on a facet passes to the two facets it
splits into. -/
theorem dot_migration (a b : ℕ) (j : Fin (a + b)) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b) (splitWord L a b)
      (whisk k (splitWord L a b) [] (facetDecor k L (a + b) R (MvPolynomial.X j)))
      (∑ i ∈ Finset.range ((j : ℕ) + 2), whisk k [] (splitWord L a b)
        (facetDecor k L a (b :: R) (elemSymm k a i) *
          facetDecor k (L ++ [a]) b R (elemSymm k b ((j : ℕ) + 1 - (i : ℤ))))) := by
  refine FoamEq.of_rel_sub ?_ (whisk_mem _ _ (facetDecor_mem L (a + b) R _) rfl (by simp) (by simp))
    (Submodule.sum_mem _ fun i _ => whisk_mem _ _ (x := []) (y := [])
      (o' := some (eraseZeros (L ++ [a, b] ++ R))) (mul_mem_cells (y := []) ?_ ?_)
      (wordAct_splitWord L a b R) (by simp) (by simp))
  · simp only [foamRel, Set.mem_union]
    exact .inl (.inl (.inr (.inl (.inl ⟨L, a, b, R, j, rfl, rfl, rfl, rfl⟩))))
  · simpa using facetDecor_mem (k := k) (n := n) L a (b :: R) (elemSymm k a i)
  · simpa using facetDecor_mem (k := k) (n := n) (L ++ [a]) b R
      (elemSymm k b ((j : ℕ) + 1 - (i : ℤ)))

/-- The dots of the two edges of a digon sum to the dot of the 2-facet. -/
theorem digonDot_add_digonDotBack :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R)))
      (mergeWord L 1 1 ++ splitWord L 1 1) (mergeWord L 1 1 ++ splitWord L 1 1)
      (digonDot L R k + digonDotBack L R k)
      (whisk k (mergeWord L 1 1 ++ splitWord L 1 1) []
        (facetDecor k L 2 R (MvPolynomial.X 0))) := by
  have key := dot_migration (k := k) (n := n) L R 1 1 (0 : Fin (1 + 1))
  have e := key.whisk (o := some (eraseZeros (L ++ [2] ++ R))) (mergeWord L 1 1) [] rfl
    (X := mergeWord L 1 1 ++ splitWord L 1 1) (Y := mergeWord L 1 1 ++ splitWord L 1 1)
    (by simp) (by simp)
  simp only [Finset.sum_range_succ, map_add, whisk_whisk, List.append_nil] at e
  simp [elemSymm, facetDecor_X_zero] at e
  simp [digonDot, digonDotBack]
  exact e.symm

/-- The two dots together pass the cap followed by the cup. -/
theorem digonCapCup_comm (h : 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R)))
      (mergeWord L 1 1 ++ splitWord L 1 1) (mergeWord L 1 1 ++ splitWord L 1 1)
      ((digonDot L R k + digonDotBack L R k) *
        (pieceCell k L (.cap 1 1) R * pieceCell k L (.cup 1 1) R))
      (pieceCell k L (.cap 1 1) R * pieceCell k L (.cup 1 1) R *
        (digonDot L R k + digonDotBack L R k)) := by
  have hX := mul_mem_cells (pieceCell_cap_mem (k := k) L 1 1 R h)
    (pieceCell_cup_mem (k := k) L 1 1 R h)
  have hE := facetDecor_mem (k := k) (n := n) L 2 R (MvPolynomial.X 0)
  have e₁ := (digonDot_add_digonDotBack (k := k) L R).mul_right hX
  have e₂ := FoamEq.mul_left hX (digonDot_add_digonDotBack (k := k) L R)
  have e₃ := FoamEq.exchange hE (wordAct_nil _) hX
  simp only [whisk_nil, List.append_nil] at e₃
  exact e₁.trans (e₃.symm.trans e₂.symm)

/-- The identity of the digon, with the dots on the other side. -/
theorem digon_eq' (h : 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R)))
      (mergeWord L 1 1 ++ splitWord L 1 1) (mergeWord L 1 1 ++ splitWord L 1 1) 1
      (pieceCell k L (.cap 1 1) R * pieceCell k L (.cup 1 1) R * digonDot L R k -
        digonDotBack L R k * (pieceCell k L (.cap 1 1) R * pieceCell k L (.cup 1 1) R)) := by
  have e₁ := (digon_eq (k := k) L R h).add (digonCapCup_comm (k := k) L R h)
  unfold FoamEq at e₁ ⊢
  convert e₁ using 1
  noncomm_ring

end FoamCat
