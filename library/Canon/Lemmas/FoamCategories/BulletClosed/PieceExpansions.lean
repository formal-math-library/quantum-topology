/-
Cups and unzips with a thick front edge through those with a thin front edge.
-/
import Canon.Lemmas.FoamCategories.Foamation.BlisterLow
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# Cups and unzips in terms of thinner ones

An edge of label `b + 1` carries a blister with edges `b`, `1` and `b` dots on the thin edge.
With the blister inserted, the seam crossings regroup a cup or an unzip.

* `FoamCat.thinBlister`, `FoamCat.thinBlister_eq`: the blister is the identity.
* `FoamCat.cup_succ_foamEq`, `FoamCat.unzip_succ_foamEq`: the cup and the unzip of `a`, `b + 1`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The blister with edges `r`, `1` and `r` dots on the thin edge in front. -/
noncomputable def thinBlister (k : Type u) [CommRing k] (L : List ℕ) (r : ℕ) (R : List ℕ) :
    FoamCell k :=
  pieceCell k L (.cup r 1) R *
    whisk k (mergeWord L r 1) (splitWord L r 1) (pieceCell k (L ++ [r]) (.dot 1 0) R ^ r) *
    pieceCell k L (.cap r 1) R

/-- The blister is the identity. -/
theorem thinBlister_eq (L : List ℕ) (r : ℕ) (R : List ℕ) (h : r + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1] ++ R))) [] [] (thinBlister k L r R) 1 :=
  blisterFoam_top_front L r R h

/-- **The cup with a thick front edge**: through cups with thinner front edges, seam crossings,
dots on the thin edge and a cap. -/
theorem cup_succ_foamEq (L : List ℕ) (a b : ℕ) (R : List ℕ) (h : a + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + 1] ++ R))) []
      (mergeWord L a (b + 1) ++ splitWord L a (b + 1))
      (pieceCell k L (.cup a (b + 1)) R)
      (splitLeftUnit L a b 1 R k *
        (whisk k (mergeLeft L a b 1) [] (pieceCell k L (.assoc a b 1) R) *
          whisk k [] (splitRight L a b 1) (mergeCoassoc k L a b 1 R)) *
        whisk k (mergeRight L a b 1) (splitRight L a b 1)
          (pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ b) *
        whisk k (mergeWord L a (b + 1)) (splitWord L a (b + 1))
          (pieceCell k (L ++ [a]) (.cap b 1) R)) := by
  set o := some (eraseZeros (L ++ [a + b + 1] ++ R)) with ho
  set P := mergeWord L a (b + 1)
  set Q := splitWord L a (b + 1)
  have hQ : wordAct (webAct n) Q o = some (eraseZeros (L ++ [a] ++ [b + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' L a (b + 1) R (by simp [add_assoc])]
    simp
  have hcup : pieceCell k L (.cup a (b + 1)) R ∈ foamCells k n o [] (P ++ Q) := by
    simpa [ho, P, Q, add_assoc] using pieceCell_cup_mem (k := k) L a (b + 1) R (n := n) h
  have e₁ := FoamEq.mul_left hcup (((thinBlister_eq (k := k) (L ++ [a]) b R (by omega)).symm).whisk
    P Q hQ (X := P ++ Q) (Y := P ++ Q) (by simp) (by simp))
  have hdot : pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ b ∈
      foamCells k n (some (eraseZeros (L ++ [a, b, 1] ++ R))) [] [] :=
    pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b]) 1 0 R) b
  have md : whisk k (mergeRight L a b 1) (splitRight L a b 1)
      (pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ b) ∈
      foamCells k n o (mergeRight L a b 1 ++ splitRight L a b 1)
        (mergeRight L a b 1 ++ splitRight L a b 1) :=
    whisk_mem _ _ hdot (isWebAdjoint_splitRight (k := k) L a b 1 R h).act_left (by simp)
      (by simp)
  have mc : whisk k P Q (pieceCell k (L ++ [a]) (.cap b 1) R) ∈
      foamCells k n o (mergeRight L a b 1 ++ splitRight L a b 1) (P ++ Q) :=
    whisk_mem _ _ (pieceCell_cap_mem (L ++ [a]) b 1 R (by omega)) hQ
      (by simp [P, Q, mergeRight, splitRight]) (by simp [P, Q])
  have e₂ := (splitLeftUnit_seams (k := k) (L := L) (R := R) h).symm.mul_right
    (mul_mem_cells md mc)
  simp only [thinBlister, splitRightUnit, mergeRight, splitRight, map_mul, map_one, mul_one,
    whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, mul_assoc, P, Q, ho]
    at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- The nested counit on the right edge goes to the one on the left edge by the seam
crossings. -/
theorem splitRightCounit_seams (L : List ℕ) (a b c : ℕ) (R : List ℕ) (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (splitRight L a b c ++ mergeRight L a b c) []
      (splitRightCounit L a b c R k)
      (whisk k [] (mergeRight L a b c) (pieceCell k L (.coassoc a b c) R) *
        (whisk k (splitLeft L a b c) [] (mergeAssoc k L a b c R) *
          splitLeftCounit L a b c R k)) := by
  have hl := isWebAdjoint_splitLeft (k := k) L a b c R h
  have hr := isWebAdjoint_splitRight (k := k) L a b c R h
  have e := whisk_foamMate_mul_counit hl hr (pieceCell_assoc_mem L a b c R)
  rw [← mergeAssoc_eq_foamMate] at e
  have mc : whisk k [] (mergeRight L a b c) (pieceCell k L (.coassoc a b c) R) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
        (splitRight L a b c ++ mergeRight L a b c) (splitLeft L a b c ++ mergeRight L a b c) :=
    whisk_mem _ _ (pieceCell_coassoc_mem L a b c R) hr.act_right (by simp) (by simp)
  have e₁ := FoamEq.mul_left mc e
  have e₂ := ((coassoc_mul_assoc (k := k) L a b c R h).whisk [] (mergeRight L a b c) hr.act_right
    (X := splitRight L a b c ++ mergeRight L a b c) (Y := splitRight L a b c ++ mergeRight L a b c)
    (by simp) (by simp)).mul_right hr.counit_mem
  simp only [map_mul, map_one, one_mul, mul_assoc] at e₁ e₂ ⊢
  exact (e₁.trans e₂).symm

/-- **The unzip with a thick front edge**: through cups of the thin edge, seam crossings, unzips
with thinner front edges, dots on the thin edge and a cap. -/
theorem unzip_succ_foamEq (L : List ℕ) (a b : ℕ) (R : List ℕ) (h : a + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ R)))
      (splitWord L a (b + 1) ++ mergeWord L a (b + 1)) []
      (pieceCell k L (.unzip a (b + 1)) R)
      (whisk k [] (splitWord L a (b + 1) ++ mergeWord L a (b + 1))
          (pieceCell k (L ++ [a]) (.cup b 1) R) *
        whisk k (mergeWord (L ++ [a]) b 1 ++ splitWord (L ++ [a]) b 1 ++
            (splitWord L a (b + 1) ++ mergeWord L a (b + 1))) []
          (pieceCell k (L ++ [a]) (.cup b 1) R) *
        whisk k (mergeWord (L ++ [a]) b 1) (splitWord (L ++ [a]) b 1)
          (whisk k [] (mergeRight L a b 1) (pieceCell k L (.coassoc a b 1) R) *
            (whisk k (splitLeft L a b 1) [] (mergeAssoc k L a b 1 R) *
              splitLeftCounit L a b 1 R k)) *
        whisk k (mergeWord (L ++ [a]) b 1) (splitWord (L ++ [a]) b 1)
          (pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ b) *
        pieceCell k (L ++ [a]) (.cap b 1) R) := by
  set o := some (eraseZeros (L ++ [a, b + 1] ++ R)) with ho
  set m := mergeWord (L ++ [a]) b 1 with hm
  set w := splitWord (L ++ [a]) b 1 with hw
  set Q := splitWord L a (b + 1) ++ mergeWord L a (b + 1) with hQ
  have hv := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) b 1 R (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  have hu : pieceCell k L (.unzip a (b + 1)) R ∈ foamCells k n o Q [] := by
    simpa [ho, hQ] using pieceCell_unzip_mem (k := k) L a (b + 1) R (n := n) h
  have hcup : pieceCell k (L ++ [a]) (.cup b 1) R ∈ foamCells k n o [] (m ++ w) := by
    simpa [ho, hm, hw] using hv.unit_mem
  have hQ' : wordAct (webAct n) Q o = o := by
    rw [hQ, wordAct_append, ho, wordAct_mergeWord L a (b + 1) R h, wordAct_splitWord]
  have hw' : wordAct (webAct n) w o = some (eraseZeros (L ++ [a, b, 1] ++ R)) := by
    simpa [ho, hw] using hv.act_left
  -- the unzip beside the blister
  have bl : FoamEq k n o [] [] 1 (thinBlister k (L ++ [a]) b R) := by
    simpa [ho] using (thinBlister_eq (k := k) (n := n) (L ++ [a]) b R (by omega)).symm
  have e₁ := FoamEq.mul_left hu bl
  have e₂ : FoamEq k n o ([] ++ Q) ((m ++ w) ++ [])
      (whisk k [] Q (pieceCell k (L ++ [a]) (.cup b 1) R) *
        whisk k (m ++ w) [] (pieceCell k L (.unzip a (b + 1)) R))
      (whisk k [] [] (pieceCell k L (.unzip a (b + 1)) R) *
        whisk k [] [] (pieceCell k (L ++ [a]) (.cup b 1) R)) :=
    FoamEq.exchange hu hQ' hcup
  -- the unzip under a split
  have mu : whisk k w [] (pieceCell k L (.unzip a (b + 1)) R) ∈ foamCells k n o (w ++ Q) w :=
    whisk_mem _ _ hu rfl (by simp) (by simp)
  have z₁ := FoamEq.mul_left mu (show FoamEq k n o w w _ 1 by
    simpa [ho, hw] using hv.zigzag_left)
  have z₂ : FoamEq k n o ((w ++ Q) ++ []) (w ++ (m ++ w))
      (whisk k [] [] (whisk k w [] (pieceCell k L (.unzip a (b + 1)) R)) *
        whisk k w [] (pieceCell k (L ++ [a]) (.cup b 1) R))
      (whisk k (w ++ Q) [] (pieceCell k (L ++ [a]) (.cup b 1) R) *
        whisk k [] (m ++ w) (whisk k w [] (pieceCell k L (.unzip a (b + 1)) R))) :=
    FoamEq.exchange hcup rfl mu
  have mv : whisk k [] w (pieceCell k (L ++ [a]) (.unzip b 1) R) ∈
      foamCells k n o (w ++ (m ++ w)) w :=
    whisk_mem _ _ hv.counit_mem (hw'.trans (by simp)) (by simp [hm, hw]) (by simp)
  have z₃ := z₂.mul_right mv
  have sd := (splitRightCounit_seams (k := k) (n := n) L a b 1 R h).whisk [] w hw'
    (X := w ++ Q ++ (m ++ w)) (Y := w) (by simp [hQ, hw, hm, splitRight, mergeRight]) (by simp)
  have mw : whisk k (w ++ Q) [] (pieceCell k (L ++ [a]) (.cup b 1) R) ∈
      foamCells k n o (w ++ Q) (w ++ Q ++ (m ++ w)) :=
    whisk_mem _ _ hcup rfl (by simp) (by simp)
  have z₄ := FoamEq.mul_left mw sd
  simp only [splitRightCounit, ho, hm, hw, hQ, map_mul, whisk_whisk,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc, mul_one]
    at z₁ z₃ z₄
  have z := (z₁.symm.trans (z₃.trans z₄)).whisk (o := o) m [] (by simp [ho])
    (X := m ++ w ++ Q) (Y := m ++ w) (by simp [hm, hw, hQ]) (by simp [hm, hw])
  have mc : whisk k [] Q (pieceCell k (L ++ [a]) (.cup b 1) R) ∈
      foamCells k n o Q (m ++ w ++ Q) :=
    whisk_mem _ _ hcup hQ' (by simp) (by simp)
  have md : whisk k m w (pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ b) ∈
      foamCells k n o (m ++ w) (m ++ w) :=
    whisk_mem _ _ (pow_mem_cells (by
      simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b]) 1 0 R) b) hw' (by simp)
      (by simp)
  have mp : pieceCell k (L ++ [a]) (.cap b 1) R ∈ foamCells k n o (m ++ w) [] := by
    simpa [ho, hm, hw] using pieceCell_cap_mem (k := k) (n := n) (L ++ [a]) b 1 R (by omega)
  have e₃ := (FoamEq.mul_left mc z).mul_right (mul_mem_cells md mp)
  have e₂' := e₂.symm.mul_right (by simpa using mul_mem_cells md mp)
  simp only [thinBlister, ho, hm, hw, hQ, map_mul, map_pow, mul_one, whisk_whisk, whisk_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc]
    at e₁ e₂' e₃ ⊢
  exact e₁.trans (e₂'.trans e₃)

end FoamCat
