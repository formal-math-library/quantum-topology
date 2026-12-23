/-
A merge with a thick front edge as a retract of merges with thin front edges.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.PieceExpansions
import Canon.Lemmas.FoamCategories.FoamCalculus.Pentagon

/-!
# A thick merge inside thinner vertices

The merge of `a`, `b + 1` is a retract of the split of `b`, `1` followed by the merges of `a`, `b`
and of `a + b`, `1`.

* `FoamCat.thinMergeWeb`, `FoamCat.thinMergeIncl`, `FoamCat.thinMergeProj`: the web and the two
  foams.
* `FoamCat.thinMergeIncl_mul_proj`: the retraction.
* `FoamCat.FoamEq.retract_square`: a square of invertible foams between retracts.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A foam that commutes with two inclusions of retracts is got from the foam between the larger
webs, and so is its inverse. -/
theorem FoamEq.retract_square {o : Option (List ℕ)} {x x' y y' : List WebStep}
    {S R S' R' A A' B B' : FoamCell k} (hS : S ∈ foamCells k n o x x')
    (hR : R ∈ foamCells k n o x' x) (hR' : R' ∈ foamCells k n o y' y)
    (hA : A ∈ foamCells k n o x y) (hA' : A' ∈ foamCells k n o y x)
    (hB : B ∈ foamCells k n o x' y') (hB' : B' ∈ foamCells k n o y' x')
    (iA : FoamEq k n o x x (A * A') 1) (iB : FoamEq k n o x' x' (B * B') 1)
    (iRS : FoamEq k n o x' x' (R * S) 1) (iS' : FoamEq k n o y y (S' * R') 1)
    (h : FoamEq k n o x y' (A * S') (S * B)) :
    FoamEq k n o x x' S (A * S' * B') ∧ FoamEq k n o x' x R (B * R' * A') := by
  constructor
  · have e₁ := FoamEq.mul_left hS iB
    have e₂ := h.mul_right hB'
    simp only [mul_one, mul_assoc] at e₁ e₂ ⊢
    exact e₁.symm.trans e₂.symm
  · have e₁ := FoamEq.mul_left hR iA
    have e₂ := (FoamEq.mul_left (mul_mem_cells hR hA) iS').mul_right hA'
    have e₃ := (FoamEq.mul_left hR h).mul_right (mul_mem_cells hR' hA')
    have e₄ := iRS.mul_right (mul_mem_cells hB (mul_mem_cells hR' hA'))
    simp only [mul_one, one_mul, mul_assoc] at e₁ e₂ e₃ e₄ ⊢
    exact (e₁.symm.trans e₂.symm).trans (e₃.trans e₄)

/-- The split of `b`, `1` followed by the merges of `a`, `b` and of `a + b`, `1`. -/
def thinMergeWeb (L : List ℕ) (a b : ℕ) : List WebStep :=
  mergeLeft L a b 1 ++ splitWord (L ++ [a]) b 1

variable (k) in
/-- From the merge of `a`, `b + 1` to the thinner vertices. -/
noncomputable def thinMergeIncl (L : List ℕ) (a b : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord L a (b + 1)) [] (pieceCell k (L ++ [a]) (.cup b 1) R) *
    whisk k [] (splitWord (L ++ [a]) b 1) (mergeAssoc k L a b 1 R)

variable (k) in
/-- From the thinner vertices back to the merge of `a`, `b + 1`. -/
noncomputable def thinMergeProj (L : List ℕ) (a b : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k [] (splitWord (L ++ [a]) b 1) (mergeCoassoc k L a b 1 R) *
    whisk k (mergeRight L a b 1) (splitWord (L ++ [a]) b 1)
      (pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ b) *
    whisk k (mergeWord L a (b + 1)) [] (pieceCell k (L ++ [a]) (.cap b 1) R)

/-- The two foams are foams. -/
theorem thinMerge_mem (L : List ℕ) (a b : ℕ) (R : List ℕ) (h : a + b + 1 ≤ n) :
    thinMergeIncl k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ R)))
        (mergeWord L a (b + 1)) (thinMergeWeb L a b) ∧
      thinMergeProj k L a b R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ R)))
        (thinMergeWeb L a b) (mergeWord L a (b + 1)) := by
  set o := some (eraseZeros (L ++ [a, b + 1] ++ R)) with ho
  have hS' : wordAct (webAct n) (splitWord (L ++ [a]) b 1) o =
      some (eraseZeros (L ++ [a, b, 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [a]) b 1 R (by simp)]
    simp
  refine ⟨mul_mem_cells (y := mergeRight L a b 1 ++ (splitWord (L ++ [a]) b 1))
    (whisk_mem _ _ (pieceCell_cup_mem (L ++ [a]) b 1 R (by omega)) (by simp [ho]) (by simp)
      (by simp [mergeRight]))
    (whisk_mem _ _ (mergeAssoc_mem L a b 1 R h) hS' (by simp) (by simp [thinMergeWeb])),
    mul_mem_cells (y := mergeRight L a b 1 ++ (splitWord (L ++ [a]) b 1)) (mul_mem_cells (y := mergeRight L a b 1 ++ (splitWord (L ++ [a]) b 1))
      (whisk_mem _ _ (mergeCoassoc_mem L a b 1 R h) hS' (by simp [thinMergeWeb]) (by simp))
      (whisk_mem _ _ (pow_mem_cells (by
        simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b]) 1 0 R) b) hS' (by simp)
        (by simp)))
      (whisk_mem _ _ (pieceCell_cap_mem (L ++ [a]) b 1 R (by omega)) (by simp [ho])
        (by simp [mergeRight]) (by simp))⟩

/-- **The merge of `a`, `b + 1` is a retract of the thinner vertices.** -/
theorem thinMergeIncl_mul_proj (L : List ℕ) (a b : ℕ) (R : List ℕ) (h : a + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ R))) (mergeWord L a (b + 1))
      (mergeWord L a (b + 1)) (thinMergeIncl k L a b R * thinMergeProj k L a b R) 1 := by
  set o := some (eraseZeros (L ++ [a, b + 1] ++ R)) with ho
  set S := splitWord (L ++ [a]) b 1 with hS
  set P := mergeWord L a (b + 1) with hP
  have hS' : wordAct (webAct n) S o = some (eraseZeros (L ++ [a, b, 1] ++ R)) := by
    rw [ho, hS, wordAct_splitWord' (L ++ [a]) b 1 R (by simp)]
    simp
  have mc : whisk k P [] (pieceCell k (L ++ [a]) (.cup b 1) R) ∈
      foamCells k n o P (mergeRight L a b 1 ++ S) :=
    whisk_mem _ _ (pieceCell_cup_mem (L ++ [a]) b 1 R (by omega)) (by simp [ho]) (by simp [hP])
      (by simp [mergeRight, hS, hP])
  have md : whisk k (mergeRight L a b 1) S (pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ b) *
      whisk k P [] (pieceCell k (L ++ [a]) (.cap b 1) R) ∈
      foamCells k n o (mergeRight L a b 1 ++ S) P :=
    mul_mem_cells (y := mergeRight L a b 1 ++ S)
      (whisk_mem _ _ (pow_mem_cells (by
        simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b]) 1 0 R) b) hS' (by simp)
        (by simp))
      (whisk_mem _ _ (pieceCell_cap_mem (L ++ [a]) b 1 R (by omega)) (by simp [ho])
        (by simp [mergeRight, hS, hP]) (by simp [hP]))
  have e₁ := (FoamEq.mul_left mc ((mergeAssoc_mul_mergeCoassoc (k := k) L a b 1 R h).whisk [] S
    hS' (X := mergeRight L a b 1 ++ S) (Y := mergeRight L a b 1 ++ S) (by simp)
    (by simp))).mul_right md
  have e₂ := (thinBlister_eq (k := k) (n := n) (L ++ [a]) b R (by omega)).whisk P [] (o := o)
    (by simp [ho]) (X := P) (Y := P) (by simp) (by simp)
  simp only [thinMergeIncl, thinMergeProj, thinBlister, mergeRight, hS, hP, ho, map_mul, map_one,
    mul_one, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil, mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

end FoamCat
