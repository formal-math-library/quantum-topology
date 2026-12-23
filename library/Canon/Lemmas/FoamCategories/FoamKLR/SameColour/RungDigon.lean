/-
The rung with a digon of a thick and a thin edge.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.NilHecke
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungMerge

/-!
# The rung with a digon

* `FoamCat.rungsToDigon`, `FoamCat.rungsFromDigon`: between two rungs `r`, `1` and the rung
  `r + 1` with a digon; `FoamCat.rungsToDigon_mul_rungsFromDigon` makes the second a right
  inverse of the first.
* `FoamCat.rungDot_mul_rungsToDigon`: the dot of the thin rung is the dot in front on the digon.
* `FoamCat.twoOne_eq`: the identity of two rungs `2`, `1` is a combination of their merge under
  at most two dots.
* `FoamCat.eeCrossing_eq_rungsMerge`: the crossing is the merge followed by the split.
* `FoamCat.eeSplit_mul_rungsMerge`, `FoamCat.eeSplit_mul_dot_mul_rungsMerge`: the split followed
  by the merge, without and with a dot.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] {n : ℕ}

/-- From the two rungs `r` and `1` to the rung `r + 1` with a digon. -/
noncomputable def rungsToDigon (L : List ℕ) (A r f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord L (A + r) 1) (splitWord (L ++ [A]) r (1 + f))
      (swapUp k L (.merge A r) [] (.split 1 f) R) *
    whisk k [] (splitRight (L ++ [A]) r 1 f) (mergeCoassoc k L A r 1 (f :: R)) *
    whisk k (mergeRight L A r 1) [] (pieceCell k (L ++ [A]) (.coassoc r 1 f) R)

/-- From the rung `r + 1` with a digon to the two rungs `r` and `1`. -/
noncomputable def rungsFromDigon (L : List ℕ) (A r f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeRight L A r 1) [] (pieceCell k (L ++ [A]) (.assoc r 1 f) R) *
    whisk k [] (splitRight (L ++ [A]) r 1 f) (mergeAssoc k L A r 1 (f :: R)) *
    whisk k (mergeWord L (A + r) 1) (splitWord (L ++ [A]) r (1 + f))
      (swapDown k L (.merge A r) [] (.split 1 f) R)

/-- A dot on the thin one of two rungs `r` and `1`, the one met last. -/
noncomputable def rungDot (L : List ℕ) (A r f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord L (A + r) 1) (splitWord (L ++ [A + r]) 1 f ++ eRung L A (1 + f) r)
    (pieceCell k (L ++ [A + r]) (.dot 1 0) (f :: R))

/-- The foam splitting the rung `2` into two rungs. -/
noncomputable def eeSplit (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
      (pieceCell k (L ++ [A]) (.cup 1 1) (f :: R)) *
    eeFromDigon k L A f R

variable {k} {L : List ℕ} {A r f : ℕ} {R : List ℕ}

/-- The labels under the seam crossing of merges. -/
theorem wordAct_splitRight_rungs :
    wordAct (webAct n) (splitRight (L ++ [A]) r 1 f)
        (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) =
      some (eraseZeros (L ++ A :: r :: 1 :: f :: R)) := by
  simpa [Nat.add_assoc] using wordAct_splitRight (n := n) (L ++ [A]) r 1 f R

/-- The foam to the digon goes between its webs. -/
theorem rungsToDigon_mem (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    rungsToDigon k L A r f R ∈ foamCells k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f) := by
  refine mul_mem_cells (y := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f) (mul_mem_cells
    (y := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f) ?_ ?_) ?_
  · exact whisk_mem _ _ (swapUp_mem L (.merge A r) [] (.split 1 f) R (by simp [Vertex.input]; omega)
      (by simp [Vertex.input]; omega)) ((wordAct_splitWord' (L ++ [A]) r (1 + f) R (by simp)).trans
        (by simp [Vertex.input]))
      (by simp [eRung, Vertex.output]) (by simp [mergeLeft, splitRight, Vertex.input])
  · exact whisk_mem _ _ (mergeCoassoc_mem L A r 1 (f :: R) h)
      (wordAct_splitRight_rungs.trans (by simp)) (by simp) (by simp)
  · exact whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) r 1 f R) (by simp [Nat.add_assoc])
      (by simp) (by simp)

/-- The dot on the thin rung is a foam. -/
theorem rungDot_mem (h : A + r ≤ n) :
    rungDot k L A r f R ∈ foamCells k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) := by
  refine whisk_mem _ _ (pieceCell_dot_mem (L ++ [A + r]) 1 0 (f :: R)) ?_
    (by simp [eRung]) (by simp [eRung])
  rw [wordAct_append, wordAct_eRung (n := n) L A (1 + f) r R h,
    wordAct_splitWord' (L ++ [A + r]) 1 f R (by simp)]
  simp

/-- The foam from the digon goes between its webs. -/
theorem rungsFromDigon_mem (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    rungsFromDigon k L A r f R ∈ foamCells k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) := by
  refine mul_mem_cells (y := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f) (mul_mem_cells
    (y := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f) ?_ ?_) ?_
  · exact whisk_mem _ _ (pieceCell_assoc_mem (L ++ [A]) r 1 f R) (by simp [Nat.add_assoc])
      (by simp) (by simp)
  · exact whisk_mem _ _ (mergeAssoc_mem L A r 1 (f :: R) h)
      (wordAct_splitRight_rungs.trans (by simp)) (by simp) (by simp)
  · exact whisk_mem _ _ (swapDown_mem L (.merge A r) [] (.split 1 f) R
      (by simp [Vertex.input]; omega)
      (by simp [Vertex.input]; omega)) ((wordAct_splitWord' (L ++ [A]) r (1 + f) R (by simp)).trans
        (by simp [Vertex.input]))
      (by simp [mergeLeft, splitRight, Vertex.input]) (by simp [eRung, Vertex.output])

/-- The foam to the digon followed by the one back is the identity of the two rungs. -/
theorem rungsToDigon_mul_rungsFromDigon (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) (eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
      (rungsToDigon k L A r f R * rungsFromDigon k L A r f R) 1 := by
  have hu : (Vertex.merge A r).input.sum ≤ n := by simp [Vertex.input]; omega
  have hv : (Vertex.split 1 f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hS : wordAct (webAct n) (splitWord (L ++ [A]) r (1 + f))
      (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) =
      some (eraseZeros (L ++ A :: r :: (1 + f) :: R)) := by
    simpa using wordAct_splitWord (n := n) (L ++ [A]) r (1 + f) R
  have hU := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 f) R hu hv
  have hD := swapDown_mem (k := k) (n := n) L (.merge A r) [] (.split 1 f) R hu hv
  have i₁ := (swapUp_mul_swapDown (k := k) L (.merge A r) [] (.split 1 f) R hu hv).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (mergeWord L (A + r) 1)
    (splitWord (L ++ [A]) r (1 + f)) (hS.trans (by simp [Vertex.input]))
    (X := eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
    (Y := eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
    (by simp [eRung, Vertex.output]) (by simp [eRung, Vertex.output])
  have i₂ := (mergeCoassoc_mul_mergeAssoc (k := k) (n := n) L A r 1 (f :: R) h).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) [] (splitRight (L ++ [A]) r 1 f)
    (wordAct_splitRight_rungs.trans (by simp))
    (X := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f) (by simp) (by simp)
  have i₃ := (coassoc_mul_assoc (k := k) (n := n) (L ++ [A]) r 1 f R hf).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (mergeRight L A r 1) []
    (by simp [Nat.add_assoc]) (X := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f) (by simp) (by simp)
  rw [map_mul, map_one] at i₁ i₂ i₃
  exact mul_three_inverse
    (whisk_mem _ _ hU (hS.trans (by simp [Vertex.input])) (by simp [eRung, Vertex.output])
      (by simp [mergeLeft, splitRight, Vertex.input]))
    (whisk_mem _ _ (mergeCoassoc_mem L A r 1 (f :: R) h) (wordAct_splitRight_rungs.trans (by simp))
      (by simp) (by simp))
    (whisk_mem _ _ hD (hS.trans (by simp [Vertex.input]))
      (by simp [mergeLeft, splitRight, Vertex.input]) (by simp [eRung, Vertex.output]))
    (whisk_mem _ _ (mergeAssoc_mem L A r 1 (f :: R) h) (wordAct_splitRight_rungs.trans (by simp))
      (by simp) (by simp)) i₁ i₂ i₃

/-- The dot of the thin rung is the dot in front on the digon. -/
theorem rungDot_mul_rungsToDigon (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
      (rungDot k L A r f R * rungsToDigon k L A r f R)
      (rungsToDigon k L A r f R * whisk k (mergeRight L A r 1) (splitLeft (L ++ [A]) r 1 f)
        (pieceCell k (L ++ [A, r]) (.dot 1 0) (f :: R))) := by
  let o : Option (List ℕ) := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))
  have hu : (Vertex.merge A r).input.sum ≤ n := by simp [Vertex.input]; omega
  have hv : (Vertex.split 1 f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hS : wordAct (webAct n) (splitWord (L ++ [A]) r (1 + f)) o =
      some (eraseZeros (L ++ [A, r, 1 + f] ++ R)) := by
    simpa [o] using wordAct_splitWord (n := n) (L ++ [A]) r (1 + f) R
  have hI := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 f) R hu hv
  have hW : wordAct (webAct n) (splitWord (L ++ [A + r]) 1 f ++ mergeWord L A r)
      (some (eraseZeros (L ++ [A, r, 1 + f] ++ R))) =
        some (eraseZeros (L ++ [A + r] ++ [1] ++ f :: R)) := by
    rw [wordAct_append, wordAct_mergeWord' L A r ((1 + f) :: R) (by simp) (by omega),
      wordAct_splitWord' (L ++ [A + r]) 1 f R (by simp)]
    simp
  have hD := pieceCell_dot_mem (k := k) (n := n) (L ++ [A + r]) 1 0 (f :: R)
  have hm : pieceCell k (L ++ [A, r]) (.dot 1 0) (f :: R) ∈
      foamCells k n (some (eraseZeros (L ++ A :: r :: 1 :: f :: R))) [] [] := by
    simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [A, r]) 1 0 (f :: R)
  have hSR : wordAct (webAct n) (splitRight (L ++ [A]) r 1 f) o =
      some (eraseZeros (L ++ A :: r :: 1 :: f :: R)) := wordAct_splitRight_rungs
  have hSL : wordAct (webAct n) (splitLeft (L ++ [A]) r 1 f) o =
      some (eraseZeros (L ++ A :: r :: 1 :: f :: R)) := by
    simpa [o, Nat.add_assoc] using wordAct_splitLeft (n := n) (L ++ [A]) r 1 f R
  simp only [Vertex.input, Vertex.output, Vertex.word_merge, Vertex.word_split,
    List.append_assoc, List.cons_append, List.nil_append] at hI hW hD hS
  have e₁ := (FoamEq.exchange hI hW hD).whisk (o := o) (mergeWord L (A + r) 1)
    (splitWord (L ++ [A]) r (1 + f)) hS (X := eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
    (Y := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (by simp [eRung]) (by simp [mergeLeft, splitRight])
  have e₂ := (dot_past_mergeWord (k := k) (n := n) L A r [] 1 0 (f :: R) (by omega)).whisk
    (o := o) (mergeWord L (A + r) 1) (splitRight (L ++ [A]) r 1 f) (hSR.trans (by simp))
    (X := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (by simp [mergeLeft]) (by simp [mergeLeft])
  have hM := mergeCoassoc_mem (k := k) (n := n) L A r 1 (f :: R) h
  have hC := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) r 1 f R
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hM
  have e₃ := (FoamEq.exchange hm (wordAct_nil _) hM).whisk (o := o) []
    (splitRight (L ++ [A]) r 1 f) hSR
    (X := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f) (by simp) (by simp)
  have e₄ := (FoamEq.exchange (m := pieceCell k (L ++ [A]) (.coassoc r 1 f) R) (o := o)
      (o' := some (eraseZeros (L ++ A :: r :: 1 :: f :: R)))
      (x := splitRight (L ++ [A]) r 1 f) (y := splitLeft (L ++ [A]) r 1 f)
      (by simpa [o, Nat.add_assoc] using hC) hSR hm).whisk (mergeRight L A r 1) [] rfl
    (X := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f) (by simp) (by simp)
  have mI : whisk k (mergeWord L (A + r) 1) (splitWord (L ++ [A]) r (1 + f))
      (swapUp k L (.merge A r) [] (.split 1 f) R) ∈ foamCells k n o
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
      (mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f) :=
    whisk_mem _ _ hI hS (by simp [eRung]) (by simp [mergeLeft, splitRight])
  have mM : whisk k [] (splitRight (L ++ [A]) r 1 f) (mergeCoassoc k L A r 1 (f :: R)) ∈
      foamCells k n o (mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
      (mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f) :=
    whisk_mem _ _ hM hSR (by simp) (by simp)
  have mC : whisk k (mergeRight L A r 1) [] (pieceCell k (L ++ [A]) (.coassoc r 1 f) R) ∈
      foamCells k n o (mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f)
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f) :=
    whisk_mem _ _ hC (by simp [o, Nat.add_assoc]) (by simp) (by simp)
  have s₁ := e₁.mul_right (mul_mem_cells mM mC)
  have s₂ := (FoamEq.mul_left mI e₂.symm).mul_right (mul_mem_cells mM mC)
  have s₃ := (FoamEq.mul_left mI e₃.symm).mul_right mC
  have s₄ := FoamEq.mul_left (mul_mem_cells mI mM) e₄
  simp only [rungDot, rungsToDigon, eRung, splitRight, mergeLeft, map_mul, whisk_whisk,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc, o]
    at s₁ s₂ s₃ s₄ ⊢
  exact s₁.trans (s₂.trans (s₃.trans s₄))

/-- A decoration by the square of the dot. -/
theorem facetDecor_X_sq (L R : List ℕ) :
    facetDecor k L 1 R (MvPolynomial.X 0 * MvPolynomial.X 0) =
      pieceCell k L (.dot 1 0) R * pieceCell k L (.dot 1 0) R := by
  rcases subsingleton_or_nontrivial k with h | h
  · have : Subsingleton (FoamCell k) := Module.subsingleton k _
    exact Subsingleton.elim _ _
  classical
  rw [← pow_two, MvPolynomial.X_pow_eq_monomial]
  simp [facetDecor, MvPolynomial.support_monomial, pow_two, List.finRange_succ]

/-- The identity of a digon of a 2-edge and a 1-edge is a combination of cap and cup under at
most two dots. -/
theorem digon_two_one_eq (L R : List ℕ) (h : 3 ≤ n) :
    ∃ r₀ r₁ r₂ : FoamCell k,
      r₀ ∈ foamCells k n (some (eraseZeros (L ++ [3] ++ R))) []
        (mergeWord L 2 1 ++ splitWord L 2 1) ∧
      r₁ ∈ foamCells k n (some (eraseZeros (L ++ [3] ++ R))) []
        (mergeWord L 2 1 ++ splitWord L 2 1) ∧
      r₂ ∈ foamCells k n (some (eraseZeros (L ++ [3] ++ R))) []
        (mergeWord L 2 1 ++ splitWord L 2 1) ∧
      FoamEq k n (some (eraseZeros (L ++ [3] ++ R)))
        (mergeWord L 2 1 ++ splitWord L 2 1) (mergeWord L 2 1 ++ splitWord L 2 1) 1
        (pieceCell k L (.cap 2 1) R * r₀ +
          whisk k (mergeWord L 2 1) (splitWord L 2 1) (pieceCell k (L ++ [2]) (.dot 1 0) R) *
            (pieceCell k L (.cap 2 1) R * r₁) +
          whisk k (mergeWord L 2 1) (splitWord L 2 1) (pieceCell k (L ++ [2]) (.dot 1 0) R) *
            (whisk k (mergeWord L 2 1) (splitWord L 2 1) (pieceCell k (L ++ [2]) (.dot 1 0) R) *
              (pieceCell k L (.cap 2 1) R * r₂))) := by
  have hcap := pieceCell_cap_mem (k := k) L 2 1 R (n := n) (by omega)
  have hcup := pieceCell_cup_mem (k := k) L 2 1 R (n := n) (by omega)
  have hS : wordAct (webAct n) (splitWord L 2 1) (some (eraseZeros (L ++ [3] ++ R))) =
      some (eraseZeros (L ++ [2, 1] ++ R)) := by
    simpa using wordAct_splitWord (n := n) L 2 1 R
  have hB : ∀ Q, whisk k (mergeWord L 2 1) (splitWord L 2 1) (facetDecor k L 2 (1 :: R) Q) ∈
      foamCells k n (some (eraseZeros (L ++ [3] ++ R))) (mergeWord L 2 1 ++ splitWord L 2 1)
        (mergeWord L 2 1 ++ splitWord L 2 1) := fun Q =>
    whisk_mem _ _ (facetDecor_mem L 2 (1 :: R) Q) (hS.trans (by simp)) (by simp) (by simp)
  have hF : ∀ P, whisk k (mergeWord L 2 1) (splitWord L 2 1) (facetDecor k (L ++ [2]) 1 R P) ∈
      foamCells k n (some (eraseZeros (L ++ [3] ++ R))) (mergeWord L 2 1 ++ splitWord L 2 1)
        (mergeWord L 2 1 ++ splitWord L 2 1) := fun P =>
    whisk_mem _ _ (facetDecor_mem (L ++ [2]) 1 R P) (hS.trans (by simp)) (by simp) (by simp)
  let Q : ℕ → MvPolynomial (Fin 2) k := fun i => columnSchur k 2 fun _ : Fin 1 => 2 - i
  let r : ℕ → FoamCell k := fun i => (-1 : k) ^ (2 - i) • (pieceCell k L (.cup 2 1) R *
    whisk k (mergeWord L 2 1) (splitWord L 2 1) (facetDecor k L 2 (1 :: R) (Q i)))
  have hr : ∀ i, r i ∈ foamCells k n (some (eraseZeros (L ++ [3] ++ R))) []
      (mergeWord L 2 1 ++ splitWord L 2 1) := fun i =>
    Submodule.smul_mem _ _ (mul_mem_cells hcup (hB _))
  refine ⟨r 0, r 1, r 2, hr 0, hr 1, hr 2, ?_⟩
  refine FoamEq.of_rel_sub ?_ (one_mem_cells _ _) ?_
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inr (.inr (.inl ⟨L, 2, 1, R, rfl, rfl, rfl, ?_⟩))))
    have hbox : boxPartitions 1 2 = {fun _ => 0, fun _ => 1, fun _ => 2} := by decide
    have n₀₁ : (fun _ : Fin 1 => (0 : Fin (2 + 1))) ∉
        ({fun _ => 1, fun _ => 2} : Finset (Fin 1 → Fin (2 + 1))) := by decide
    have n₁₂ : (fun _ : Fin 1 => (1 : Fin (2 + 1))) ∉
        ({fun _ => 2} : Finset (Fin 1 → Fin (2 + 1))) := by decide
    rw [boxSum, hbox, Finset.sum_insert n₀₁, Finset.sum_insert n₁₂, Finset.sum_singleton]
    simp [r, Q, placed, columnSchur, colLengths, Matrix.det_fin_two, elemSymm, facetDecor_X_sq,
      facetDecor_X_zero, mul_assoc, sub_eq_add_neg, add_assoc]
  · have hd : whisk k (mergeWord L 2 1) (splitWord L 2 1) (pieceCell k (L ++ [2]) (.dot 1 0) R) ∈
        foamCells k n (some (eraseZeros (L ++ [3] ++ R))) (mergeWord L 2 1 ++ splitWord L 2 1)
          (mergeWord L 2 1 ++ splitWord L 2 1) := by
      simpa [facetDecor_X_zero] using hF (MvPolynomial.X 0)
    exact add_mem (add_mem (mul_mem_cells hcap (hr 0))
      (mul_mem_cells hd (mul_mem_cells hcap (hr 1))))
      (mul_mem_cells hd (mul_mem_cells hd (mul_mem_cells hcap (hr 2))))

/-- A merge of two rungs is the foam to the digon followed by the cap. -/
theorem rungsToDigon_mul_cap :
    rungsToDigon k L A r f R * whisk k (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
      (pieceCell k (L ++ [A]) (.cap r 1) (f :: R)) = rungsMerge k L A r 1 f R :=
  rfl

/-- The identity of the rungs `2` and `1` is a combination of their merge under at most two dots
of the rung `1`. -/
theorem twoOne_eq (h : A + 3 ≤ n) (hf : f + 3 ≤ n) :
    ∃ r₀ r₁ r₂ : FoamCell k,
      r₀ ∈ foamCells k n (some (eraseZeros (L ++ [A, 2 + (1 + f)] ++ R))) (eRung L A f 3)
        (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) ∧
      r₁ ∈ foamCells k n (some (eraseZeros (L ++ [A, 2 + (1 + f)] ++ R))) (eRung L A f 3)
        (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) ∧
      r₂ ∈ foamCells k n (some (eraseZeros (L ++ [A, 2 + (1 + f)] ++ R))) (eRung L A f 3)
        (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) ∧
      FoamEq k n (some (eraseZeros (L ++ [A, 2 + (1 + f)] ++ R)))
        (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) 1
        (rungsMerge k L A 2 1 f R * r₀ +
          rungDot k L A 2 f R * (rungsMerge k L A 2 1 f R * r₁) +
          rungDot k L A 2 f R * (rungDot k L A 2 f R * (rungsMerge k L A 2 1 f R * r₂))) := by
  let o : Option (List ℕ) := some (eraseZeros (L ++ [A, 2 + (1 + f)] ++ R))
  obtain ⟨q₀, q₁, q₂, h₀, h₁, h₂, hq⟩ :=
    digon_two_one_eq (k := k) (n := n) (L ++ [A]) (f :: R) (by omega)
  have hS : wordAct (webAct n) (splitWord (L ++ [A]) 3 f) o =
      some (eraseZeros (L ++ [A] ++ [3] ++ f :: R)) :=
    (wordAct_splitWord' (L ++ [A]) 3 f R (by simp [o, show 2 + (1 + f) = 3 + f by omega])).trans
      (by simp)
  have hP := rungsToDigon_mem (k := k) (n := n) (L := L) (A := A) (r := 2) (f := f) (R := R)
    (by omega) (by omega)
  have hQ : rungsFromDigon k L A 2 f R ∈ foamCells k n o
      (mergeRight L A 2 1 ++ splitLeft (L ++ [A]) 2 1 f)
      (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) :=
    rungsFromDigon_mem (by omega) (by omega)
  have hr : ∀ {q : FoamCell k}, q ∈ foamCells k n (some (eraseZeros (L ++ [A] ++ [3] ++ f :: R))) []
      (mergeWord (L ++ [A]) 2 1 ++ splitWord (L ++ [A]) 2 1) →
      whisk k (mergeWord L A 3) (splitWord (L ++ [A]) 3 f) q * rungsFromDigon k L A 2 f R ∈
        foamCells k n o (eRung L A f 3) (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) :=
    fun hq => mul_mem_cells (whisk_mem _ _ hq hS (by simp [eRung])
      (by simp [mergeRight, splitLeft])) hQ
  refine ⟨_, _, _, hr h₀, hr h₁, hr h₂, ?_⟩
  have hd := rungDot_mul_rungsToDigon (k := k) (n := n) (L := L) (A := A) (r := 2) (f := f)
    (R := R) (by omega) (by omega)
  have hx := rungDot_mem (k := k) (n := n) (L := L) (A := A) (r := 2) (f := f) (R := R) (by omega)
  have eW := ((hq.whisk (o := o) (mergeWord L A 3) (splitWord (L ++ [A]) 3 f) hS
    (X := mergeRight L A 2 1 ++ splitLeft (L ++ [A]) 2 1 f)
    (Y := mergeRight L A 2 1 ++ splitLeft (L ++ [A]) 2 1 f) (by simp [mergeRight, splitLeft])
    (by simp [mergeRight, splitLeft])))
  have s₀ := (rungsToDigon_mul_rungsFromDigon (k := k) (n := n) (L := L) (A := A) (r := 2)
    (f := f) (R := R) (by omega) (by omega)).symm.trans
      (.of_eq (by rw [mul_one] : _ = rungsToDigon k L A 2 f R * 1 * rungsFromDigon k L A 2 f R))
  have s₁ := (FoamEq.mul_left hP ((FoamEq.of_eq (map_one _).symm).trans eW)).mul_right hQ
  have hcap : ∀ {q : FoamCell k}, q ∈ foamCells k n
      (some (eraseZeros (L ++ [A] ++ [3] ++ f :: R))) []
      (mergeWord (L ++ [A]) 2 1 ++ splitWord (L ++ [A]) 2 1) →
      whisk k (mergeWord L A 3) (splitWord (L ++ [A]) 3 f)
        (pieceCell k (L ++ [A]) (.cap 2 1) (f :: R) * q) * rungsFromDigon k L A 2 f R ∈
      foamCells k n o (mergeRight L A 2 1 ++ splitLeft (L ++ [A]) 2 1 f)
        (eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2) := fun hq => mul_mem_cells
    (whisk_mem _ _ (mul_mem_cells (pieceCell_cap_mem (L ++ [A]) 2 1 (f :: R) (by omega)) hq) hS
      (by simp [mergeRight, splitLeft]) (by simp [mergeRight, splitLeft])) hQ
  have mD : whisk k (mergeRight L A 2 1) (splitLeft (L ++ [A]) 2 1 f)
      (pieceCell k (L ++ [A, 2]) (.dot 1 0) (f :: R)) ∈ foamCells k n o
      (mergeRight L A 2 1 ++ splitLeft (L ++ [A]) 2 1 f)
      (mergeRight L A 2 1 ++ splitLeft (L ++ [A]) 2 1 f) :=
    whisk_mem _ _ (pieceCell_dot_mem (L ++ [A, 2]) 1 0 (f :: R))
      (by simpa [o, show 2 + (1 + f) = 3 + f by omega] using
        wordAct_splitLeft (n := n) (L ++ [A]) 2 1 f R)
      (by simp) (by simp)
  have t₁ := hd.symm.mul_right (hcap h₁)
  have t₂ := hd.symm.mul_right (mul_mem_cells mD (hcap h₂))
  have t₃ := FoamEq.mul_left hx (hd.symm.mul_right (hcap h₂))
  simp only [← rungsToDigon_mul_cap, mergeRight, splitLeft, map_add, map_mul, whisk_whisk,
    List.append_assoc, List.cons_append, List.nil_append, mul_add, add_mul, mul_assoc]
    at s₀ s₁ t₁ t₂ t₃ ⊢
  exact s₀.trans (s₁.trans (((FoamEq.refl _).add t₁).add (t₂.trans t₃)))

/-- The split of the rung `2` is a foam. -/
theorem eeSplit_mem (h : A + 2 ≤ n) :
    eeSplit k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eRung L A f 2)
      (eeWeb L A f) :=
  mul_mem_cells (whisk_mem _ _ (pieceCell_cup_mem (L ++ [A]) 1 1 (f :: R) (by omega))
    ((wordAct_splitWord' (L ++ [A]) 2 f R (by simp [Nat.add_comm 2 f])).trans (by simp))
    (by simp [eRung]) rfl) (eeFromDigon_mem h)

/-- The crossing is the merge followed by the split. -/
theorem eeCrossing_eq_rungsMerge :
    eeCrossing k L A f R = rungsMerge k L A 1 1 f R * eeSplit k L A f R := by
  simp [eeCrossing, digonCapCup, eeSplit, rungsMerge, eeToDigon, placed, swapUp, eraseZeros,
    mul_assoc]

/-- A split followed by a merge of two rungs `1` is zero. -/
theorem eeSplit_mul_rungsMerge (h : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eRung L A f 2) (eRung L A f 2)
      (eeSplit k L A f R * rungsMerge k L A 1 1 f R) 0 := by
  have hS : wordAct (webAct n) (splitWord (L ++ [A]) 2 f)
      (some (eraseZeros (L ++ [A, f + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [2] ++ f :: R)) :=
    (wordAct_splitWord' (L ++ [A]) 2 f R (by simp [Nat.add_comm 2 f])).trans (by simp)
  have hcap := whisk_mem (k := k) (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    (pieceCell_cap_mem (L ++ [A]) 1 1 (f :: R) (n := n) (by omega)) hS
    (X := digonWeb L A f) (Y := eRung L A f 2) rfl (by simp [eRung])
  have hcup := whisk_mem (k := k) (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    (pieceCell_cup_mem (L ++ [A]) 1 1 (f :: R) (n := n) (by omega)) hS
    (X := eRung L A f 2) (Y := digonWeb L A f) (by simp [eRung]) rfl
  have s₁ := (FoamEq.mul_left hcup (eeFromDigon_mul_eeToDigon (k := k) (R := R) h hf)).mul_right
    hcap
  have s₂ := (blister_eq_zero (k := k) (n := n) (L ++ [A]) (f :: R) (by omega)).whisk
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    hS (X := eRung L A f 2) (Y := eRung L A f 2) (by simp [eRung]) (by simp [eRung])
  simp only [← rungsToDigon_mul_cap, eeSplit, eeToDigon, rungsToDigon, placed, swapUp, eraseZeros,
    List.filter_nil, map_mul, map_zero, mul_one, mul_assoc] at s₁ s₂ ⊢
  exact s₁.trans s₂

/-- A split, a dot on the rung met last and a merge: the identity of the rung `2`. -/
theorem eeSplit_mul_dot_mul_rungsMerge (h : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eRung L A f 2) (eRung L A f 2)
      (eeSplit k L A f R * eeLastDot k L A f R * rungsMerge k L A 1 1 f R) 1 := by
  have hS : wordAct (webAct n) (splitWord (L ++ [A]) 2 f)
      (some (eraseZeros (L ++ [A, f + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [2] ++ f :: R)) :=
    (wordAct_splitWord' (L ++ [A]) 2 f R (by simp [Nat.add_comm 2 f])).trans (by simp)
  have hcap := whisk_mem (k := k) (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    (pieceCell_cap_mem (L ++ [A]) 1 1 (f :: R) (n := n) (by omega)) hS
    (X := digonWeb L A f) (Y := eRung L A f 2) rfl (by simp [eRung])
  have hcup := whisk_mem (k := k) (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    (pieceCell_cup_mem (L ++ [A]) 1 1 (f :: R) (n := n) (by omega)) hS
    (X := eRung L A f 2) (Y := digonWeb L A f) (by simp [eRung]) rfl
  have hdot := whisk_mem (k := k) (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    (digonDot_mem (k := k) (n := n) (L ++ [A]) (f :: R)) hS
    (X := digonWeb L A f) (Y := digonWeb L A f) rfl rfl
  have hQ := eeFromDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have s₀ := (FoamEq.mul_left (mul_mem_cells hcup hQ)
    (lastDot_mul_eeToDigon (k := k) (f := f) (R := R) h)).mul_right hcap
  have s₁ := (FoamEq.mul_left hcup (eeFromDigon_mul_eeToDigon (k := k) (R := R) h hf)).mul_right
    (mul_mem_cells hdot hcap)
  have s₂ := (blister_dot (k := k) (n := n) (L ++ [A]) (f :: R) (by omega)).whisk
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    hS (X := eRung L A f 2) (Y := eRung L A f 2) (by simp [eRung]) (by simp [eRung])
  simp only [← rungsToDigon_mul_cap, eeSplit, eeToDigon, rungsToDigon, placed, swapUp, eraseZeros,
    List.filter_nil, map_mul, map_one, mul_one, mul_assoc] at s₀ s₁ s₂ ⊢
  exact s₀.trans (s₁.trans s₂)

end FoamCat
