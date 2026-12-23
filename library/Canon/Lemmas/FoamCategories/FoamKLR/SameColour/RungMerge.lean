/-
Two rungs merge into one.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.MergePasses
import Canon.Lemmas.FoamCategories.FoamCalculus.Pentagon

/-!
# Two rungs merge into one

* `FoamCat.rungsMerge`: from two rungs `r`, `s` between the same uprights to one rung `r + s`:
  an exchange of heights, two seam crossings and a cap.
* `FoamCat.split_passes_digonSeam`, `FoamCat.merge_passes_digonSeam`: how the inner part passes
  a third rung.
-/

universe u

open PresentedBicategory

namespace FoamCat

/-- From the two rungs `r` (met first) and `s` to the rung `r + s`. -/
noncomputable def rungsMerge (k : Type u) [CommRing k] (L : List ℕ) (A r s f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord L (A + r) s) (splitWord (L ++ [A]) r (s + f))
      (swapUp k L (.merge A r) [] (.split s f) R) *
    whisk k [] (splitRight (L ++ [A]) r s f) (mergeCoassoc k L A r s (f :: R)) *
    whisk k (mergeRight L A r s) [] (pieceCell k (L ++ [A]) (.coassoc r s f) R) *
    whisk k (mergeWord L A (r + s)) (splitWord (L ++ [A]) (r + s) f)
      (pieceCell k (L ++ [A]) (.cap r s) (f :: R))

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {R : List ℕ}

/-- Merging two rungs is a foam. -/
theorem rungsMerge_mem {A r s f : ℕ} (h : A + r + s ≤ n) (hf : r + s + f ≤ n) :
    rungsMerge k L A r s f R ∈ foamCells k n (some (eraseZeros (L ++ [A, r + s + f] ++ R)))
      (eRung L (A + r) f s ++ eRung L A (s + f) r) (eRung L A f (r + s)) := by
  have hI := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split s f) R
    (by simp [Vertex.input]; omega) (by simp [Vertex.input]; omega)
  refine mul_mem_cells (y := mergeRight L A r s ++ splitLeft (L ++ [A]) r s f) (mul_mem_cells
    (y := mergeRight L A r s ++ splitRight (L ++ [A]) r s f) (mul_mem_cells
      (y := mergeLeft L A r s ++ splitRight (L ++ [A]) r s f) ?_ ?_) ?_) ?_
  · exact whisk_mem _ _ hI ((wordAct_splitWord' (L ++ [A]) r (s + f) R
        (by simp [Nat.add_assoc])).trans (by simp [Vertex.input]))
      (by simp [eRung, Vertex.output]) (by simp [mergeLeft, splitRight, Vertex.input])
  · refine whisk_mem _ _ (mergeCoassoc_mem L A r s (f :: R) h) ?_ (by simp) (by simp)
    simpa using wordAct_splitRight (n := n) (L ++ [A]) r s f R
  · exact whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) r s f R) (by simp) (by simp) (by simp)
  · exact whisk_mem _ _ (pieceCell_cap_mem (L ++ [A]) r s (f :: R) (by omega))
      ((wordAct_splitWord' (L ++ [A]) (r + s) f R (by simp)).trans (by simp))
      (by simp [mergeRight, splitLeft]) (by simp [eRung])

/-- The inner part of a merge of two rungs below a split to its right. -/
theorem split_passes_digonSeam (P : List ℕ) (a b c f : ℕ) (h : a + b + c + f ≤ n) :
    FoamEq k n (some (eraseZeros (P ++ [a + b + (c + f)] ++ R)))
      (mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitRight P a b (c + f))
      (splitWord (P ++ [a + b]) c f ++ splitWord P (a + b) (c + f))
      (whisk k [] (splitRight P a b (c + f)) (swapDown k P (.merge a b) [] (.split c f) R) *
        whisk k (splitWord (P ++ [a + b]) c f ++ mergeWord P a b) []
          (pieceCell k P (.coassoc a b (c + f)) R) *
        whisk k (splitWord (P ++ [a + b]) c f) (splitWord P (a + b) (c + f))
          (pieceCell k P (.cap a b) ((c + f) :: R)))
      (whisk k (mergeWord P a b ++ splitWord (P ++ [a, b]) c f) []
          (pieceCell k P (.coassoc a b (c + f)) R) *
        whisk k (mergeWord P a b) (splitWord P (a + b) (c + f))
          (swapUp k P (.split a b) [] (.split c f) R) *
        whisk k [] (splitWord (P ++ [a + b]) c f ++ splitWord P (a + b) (c + f))
          (pieceCell k P (.cap a b) (c :: f :: R))) := by
  let o : Option (List ℕ) := some (eraseZeros (P ++ [a + b + (c + f)] ++ R))
  have hab : (Vertex.merge a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hab' : (Vertex.split a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hcf : (Vertex.split c f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hSR : wordAct (webAct n) (splitRight P a b (c + f)) o =
      some (eraseZeros (P ++ [a, b, c + f] ++ R)) := wordAct_splitRight P a b (c + f) R
  have hSL : wordAct (webAct n) (splitLeft P a b (c + f)) o =
      some (eraseZeros (P ++ [a, b, c + f] ++ R)) := wordAct_splitLeft P a b (c + f) R
  have hS : wordAct (webAct n) (splitWord P (a + b) (c + f)) o =
      some (eraseZeros (P ++ [a + b, c + f] ++ R)) :=
    wordAct_splitWord P (a + b) (c + f) R
  have mJ := swapDown_mem (k := k) (n := n) P (.merge a b) [] (.split c f) R hab hcf
  have mU := swapUp_mem (k := k) (n := n) P (.split a b) [] (.split c f) R hab' hcf
  have mN := pieceCell_coassoc_mem (k := k) (n := n) P a b (c + f) R
  have e₁ : FoamEq k n o
      (mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitRight P a b (c + f))
      (splitWord (P ++ [a + b]) c f ++ mergeWord P a b ++ splitLeft P a b (c + f))
      (whisk k [] (splitRight P a b (c + f)) (swapDown k P (.merge a b) [] (.split c f) R) *
        whisk k (splitWord (P ++ [a + b]) c f ++ mergeWord P a b) []
          (pieceCell k P (.coassoc a b (c + f)) R))
      (whisk k (mergeWord P a b ++ splitWord (P ++ [a, b]) c f) []
          (pieceCell k P (.coassoc a b (c + f)) R) *
        whisk k [] (splitLeft P a b (c + f)) (swapDown k P (.merge a b) [] (.split c f) R)) :=
    FoamEq.exchange mN hSR (by simpa [Vertex.input, Vertex.output] using mJ)
  have hcap := cap_passes_right (k := k) (n := n) P [] a b R (w := .split c f) (by omega) hcf
  have e₂ := FoamEq.whisk (o := o) [] (splitWord P (a + b) (c + f)) hcap
    (by simpa [Vertex.input] using hS)
    (X := splitWord (P ++ [a + b]) c f ++ mergeWord P a b ++ splitLeft P a b (c + f))
    (Y := splitWord (P ++ [a + b]) c f ++ splitWord P (a + b) (c + f))
    (by simp [splitLeft]) (by simp)
  have e₃ := (swapDown_mul_swapUp (k := k) P (.merge a b) [] (.split c f) R hab hcf).whisk
    (o := o) [] (splitLeft P a b (c + f)) (by simpa [Vertex.input] using hSL)
    (X := mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitLeft P a b (c + f))
    (Y := mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitLeft P a b (c + f))
    (by simp [Vertex.input]) (by simp [Vertex.input])
  have mN' : whisk k (mergeWord P a b ++ splitWord (P ++ [a, b]) c f) []
      (pieceCell k P (.coassoc a b (c + f)) R) ∈ foamCells k n o
      (mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitRight P a b (c + f))
      (mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitLeft P a b (c + f)) :=
    whisk_mem _ _ mN rfl (by simp) (by simp)
  have mJ' : whisk k [] (splitLeft P a b (c + f)) (swapDown k P (.merge a b) [] (.split c f) R) ∈
      foamCells k n o
      (mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitLeft P a b (c + f))
      (splitWord (P ++ [a + b]) c f ++ mergeWord P a b ++ splitLeft P a b (c + f)) :=
    whisk_mem _ _ mJ (hSL.trans (by simp [Vertex.input])) (by simp [Vertex.input])
      (by simp [Vertex.output])
  have mC : whisk k (splitWord (P ++ [a + b]) c f) (splitWord P (a + b) (c + f))
      (pieceCell k P (.cap a b) ((c + f) :: R)) ∈ foamCells k n o
      (splitWord (P ++ [a + b]) c f ++ mergeWord P a b ++ splitLeft P a b (c + f))
      (splitWord (P ++ [a + b]) c f ++ splitWord P (a + b) (c + f)) :=
    whisk_mem _ _ (pieceCell_cap_mem P a b ((c + f) :: R) (by omega)) (hS.trans (by simp))
      (by simp [splitLeft]) (by simp)
  have mR₂ : whisk k (mergeWord P a b) (splitWord P (a + b) (c + f))
      (swapUp k P (.split a b) [] (.split c f) R) *
      whisk k [] (splitWord (P ++ [a + b]) c f ++ splitWord P (a + b) (c + f))
        (pieceCell k P (.cap a b) (c :: f :: R)) ∈ foamCells k n o
      (mergeWord P a b ++ splitWord (P ++ [a, b]) c f ++ splitLeft P a b (c + f))
      (splitWord (P ++ [a + b]) c f ++ splitWord P (a + b) (c + f)) := by
    refine mul_mem_cells (y := mergeWord P a b ++ splitWord P a b ++
      (splitWord (P ++ [a + b]) c f ++ splitWord P (a + b) (c + f)))
      (whisk_mem _ _ mU (hS.trans (by simp [Vertex.input]))
        (by simp [splitLeft, Vertex.output]) (by simp [Vertex.input]))
      (whisk_mem _ _ (pieceCell_cap_mem P a b (c :: f :: R) (by omega)) ?_ rfl (by simp))
    rw [wordAct_append, hS, wordAct_splitWord' (P ++ [a + b]) c f R (by simp)]
    simp
  have s₁ := e₁.mul_right mC
  have s₂ := FoamEq.mul_left (mul_mem_cells mN' mJ') e₂
  have s₃ := FoamEq.mul_left mN' (e₃.mul_right mR₂)
  simp only [digonSwapUp, splitLeft, Vertex.input, Vertex.output, Vertex.word_split, map_mul,
    map_one, whisk_whisk, List.append_nil, List.nil_append, List.append_assoc, List.cons_append,
    mul_assoc, one_mul, mul_one, o] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

/-- The inner part of a merge of two rungs above a merge to its left. -/
theorem merge_passes_digonSeam (A a b c f : ℕ) (hA : A + a ≤ n) (h : b + c + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, a, b + c + f] ++ R)))
      (mergeWord (L ++ [A + a]) b c ++ splitRight (L ++ [A + a]) b c f ++ mergeWord L A a)
      (mergeWord L A a ++ splitWord (L ++ [A, a]) (b + c) f)
      (whisk k (mergeWord (L ++ [A + a]) b c) (mergeWord L A a)
          (pieceCell k (L ++ [A + a]) (.coassoc b c f) R) *
        whisk k [] (splitWord (L ++ [A + a]) (b + c) f ++ mergeWord L A a)
          (pieceCell k (L ++ [A + a]) (.cap b c) (f :: R)) *
        swapUp k L (.merge A a) [] (.split (b + c) f) R)
      (whisk k (mergeWord (L ++ [A + a]) b c ++ splitWord (L ++ [A + a, b]) c f) []
          (swapUp k L (.merge A a) [] (.split b (c + f)) R) *
        whisk k (mergeWord (L ++ [A + a]) b c) (splitWord (L ++ [A, a]) b (c + f))
          (swapUp k L (.merge A a) [b] (.split c f) R) *
        whisk k [] (splitRight (L ++ [A, a]) b c f)
          (swapUp k L (.merge A a) [] (.merge b c) (f :: R)) *
        whisk k (mergeWord L A a ++ mergeWord (L ++ [A, a]) b c) []
          (pieceCell k (L ++ [A, a]) (.coassoc b c f) R) *
        whisk k (mergeWord L A a) (splitWord (L ++ [A, a]) (b + c) f)
          (pieceCell k (L ++ [A, a]) (.cap b c) (f :: R))) := by
  let o : Option (List ℕ) := some (eraseZeros (L ++ A :: a :: (b + (c + f)) :: R))
  let M₁ := mergeWord L A a
  let Mo := mergeWord (L ++ [A + a]) b c
  let Mi := mergeWord (L ++ [A, a]) b c
  let Si := splitWord (L ++ [A, a]) b c
  let So := splitWord (L ++ [A + a]) b c
  let Ti := splitWord (L ++ [A, a]) (b + c) f
  let To := splitWord (L ++ [A + a]) (b + c) f
  have hw : (Vertex.merge A a).input.sum ≤ n := by simpa [Vertex.input] using hA
  have hbcm : (Vertex.merge b c).input.sum ≤ n := by simp [Vertex.input]; omega
  have hbc : (Vertex.split b c).input.sum ≤ n := by simp [Vertex.input]; omega
  have hbcf : (Vertex.split (b + c) f).input.sum ≤ n := by simpa [Vertex.input] using h
  have hcf : (Vertex.split c f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hb : (Vertex.split b (c + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hbc' : wordAct (webAct n) Ti o = some (eraseZeros (L ++ [A, a, b + c, f] ++ R)) := by
    simpa [o, Ti, Nat.add_assoc] using wordAct_splitWord (n := n) (L ++ [A, a]) (b + c) f R
  have hSR : wordAct (webAct n) (splitRight (L ++ [A, a]) b c f) o =
      some (eraseZeros (L ++ [A, a, b, c, f] ++ R)) := by
    simpa [o, Nat.add_assoc] using wordAct_splitRight (n := n) (L ++ [A, a]) b c f R
  have hSL : wordAct (webAct n) (splitLeft (L ++ [A, a]) b c f) o =
      some (eraseZeros (L ++ [A, a, b, c, f] ++ R)) := by
    simpa [o, Nat.add_assoc] using wordAct_splitLeft (n := n) (L ++ [A, a]) b c f R
  have hS : wordAct (webAct n) (splitWord (L ++ [A, a]) b (c + f)) o =
      some (eraseZeros (L ++ [A, a, b, c + f] ++ R)) := by
    simpa [o, Nat.add_assoc] using wordAct_splitWord (n := n) (L ++ [A, a]) b (c + f) R
  have hM : wordAct (webAct n) M₁ o = some (eraseZeros (L ++ [A + a, b + c + f] ++ R)) := by
    simpa [o, M₁, Nat.add_assoc] using wordAct_mergeWord (n := n) L A a ((b + c + f) :: R) hA
  have hTM : wordAct (webAct n) (To ++ M₁) o =
      some (eraseZeros (L ++ [A + a, b + c, f] ++ R)) := by
    rw [wordAct_append, hM]
    simpa [To, Nat.add_assoc] using wordAct_splitWord (n := n) (L ++ [A + a]) (b + c) f R
  have uA := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.split b (c + f)) R hw hb
  have uC := swapUp_mem (k := k) (n := n) L (.merge A a) [b] (.split c f) R hw hcf
  have uM := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.merge b c) (f :: R) hw hbcm
  have uS := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.split b c) (f :: R) hw hbc
  have uT := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.split (b + c) f) R hw hbcf
  have dS := swapDown_mem (k := k) (n := n) L (.merge A a) [] (.split b c) (f :: R) hw hbc
  have dT := swapDown_mem (k := k) (n := n) L (.merge A a) [] (.split (b + c) f) R hw hbcf
  have mci := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, a]) b c f R
  have mco := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A + a]) b c f R
  have mki := pieceCell_cap_mem (k := k) (n := n) (L ++ [A, a]) b c (f :: R) (by omega)
  have mko := pieceCell_cap_mem (k := k) (n := n) (L ++ [A + a]) b c (f :: R) (by omega)
  have iA := swapUp_mul_swapDown (k := k) L (.merge A a) [] (.split b (c + f)) R hw hb
  have iC := swapUp_mul_swapDown (k := k) L (.merge A a) [b] (.split c f) R hw hcf
  have iM := swapUp_mul_swapDown (k := k) L (.merge A a) [] (.merge b c) (f :: R) hw hbcm
  have iS := swapUp_mul_swapDown (k := k) L (.merge A a) [] (.split b c) (f :: R) hw hbc
  have iS' := swapDown_mul_swapUp (k := k) L (.merge A a) [] (.split b c) (f :: R) hw hbc
  have iT := swapDown_mul_swapUp (k := k) L (.merge A a) [] (.split (b + c) f) R hw hbcf
  have hν := coassoc_passes_left (k := k) (n := n) L [] b c f R (w := .merge A a) h hw
  have hκ := cap_passes_left (k := k) (n := n) L [] b c (f :: R) (w := .merge A a) (by omega) hw
  have im : (Vertex.merge A a).input = [A, a] := rfl
  have om : (Vertex.merge A a).output = [A + a] := rfl
  have is : ∀ p q, (Vertex.split p q).input = [p + q] := fun _ _ => rfl
  have im' : (Vertex.merge b c).input = [b, c] := rfl
  simp only [im, om, is, im', splitRightSwapDown, splitLeftSwapDown, digonSwapDown,
    FoamPasses, Vertex.word_merge, Vertex.word_split, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, Nat.add_assoc]
    at uA uC uM uS uT dS dT mci mco mki mko iA iC iM iS iS' iT hν hκ hbc' hSR hSL hS hM hTM ⊢
  let cR := whisk k (splitWord (L ++ [A + a, b]) c f) []
      (swapUp k L (.merge A a) [] (.split b (c + f)) R) *
    whisk k [] (splitWord (L ++ [A, a]) b (c + f)) (swapUp k L (.merge A a) [b] (.split c f) R)
  have mcR : cR ∈ foamCells k n o (splitRight (L ++ [A + a]) b c f ++ M₁)
      (M₁ ++ splitRight (L ++ [A, a]) b c f) :=
    mul_mem_cells (y := splitWord (L ++ [A + a, b]) c f ++ M₁ ++ splitWord (L ++ [A, a]) b (c + f))
      (whisk_mem _ _ uA (by simp [o]) (by simp [splitRight, M₁]) (by simp [M₁]))
      (whisk_mem _ _ uC (hS.trans (by simp)) (by simp [M₁]) (by simp [splitRight, M₁]))
  -- the seam crossing passes the merge
  have e₁ : FoamEq k n o (splitRight (L ++ [A + a]) b c f ++ M₁)
      (splitLeft (L ++ [A + a]) b c f ++ M₁)
      (whisk k [] M₁ (pieceCell k (L ++ [A + a]) (.coassoc b c f) R))
      (cR * whisk k M₁ [] (pieceCell k (L ++ [A, a]) (.coassoc b c f) R) *
        whisk k [] Ti (swapDown k L (.merge A a) [] (.split b c) (f :: R)) *
        whisk k So [] (swapDown k L (.merge A a) [] (.split (b + c) f) R)) := by
    have r₁ := iA.whisk (o := o) (splitWord (L ++ [A + a, b]) c f) []
      (by simp [o]) (X := splitRight (L ++ [A + a]) b c f ++ M₁)
      (Y := splitRight (L ++ [A + a]) b c f ++ M₁) (by simp [splitRight, M₁])
      (by simp [splitRight, M₁])
    have r₂ := iC.whisk (o := o) [] (splitWord (L ++ [A, a]) b (c + f)) (hS.trans (by simp))
      (X := splitWord (L ++ [A + a, b]) c f ++ M₁ ++ splitWord (L ++ [A, a]) b (c + f))
      (Y := splitWord (L ++ [A + a, b]) c f ++ M₁ ++ splitWord (L ++ [A, a]) b (c + f))
      (by simp [M₁]) (by simp [M₁])
    have mi := whisk_mem (k := k) (X := splitRight (L ++ [A + a]) b c f ++ M₁)
      (Y := splitWord (L ++ [A + a, b]) c f ++ M₁ ++ splitWord (L ++ [A, a]) b (c + f))
      (o := o) (splitWord (L ++ [A + a, b]) c f) [] uA (by simp [o])
      (by simp [splitRight, M₁]) (by simp [M₁])
    have mi' := whisk_mem (k := k)
      (X := splitWord (L ++ [A + a, b]) c f ++ M₁ ++ splitWord (L ++ [A, a]) b (c + f))
      (Y := splitRight (L ++ [A + a]) b c f ++ M₁)
      (o := o) (splitWord (L ++ [A + a, b]) c f) []
      (swapDown_mem (k := k) L (.merge A a) [] (.split b (c + f)) R hw hb |> fun m => by
        simpa [Vertex.input, Vertex.output] using m) (by simp [o]) (by simp [M₁])
      (by simp [splitRight, M₁])
    have mc : whisk k [] M₁ (pieceCell k (L ++ [A + a]) (.coassoc b c f) R) ∈ foamCells k n o
        (splitRight (L ++ [A + a]) b c f ++ M₁) (splitLeft (L ++ [A + a]) b c f ++ M₁) :=
      whisk_mem _ _ mco (hM.trans (by simp)) (by simp) (by simp)
    have s₁ := FoamEq.mul_left mi (r₂.mul_right mi')
    simp only [map_mul, map_one, one_mul] at s₁ r₁
    have s₂ := (s₁.trans r₁).mul_right mc
    have s₃ := FoamEq.mul_left mcR hν
    simp only [cR, splitRight, mul_assoc, one_mul,
      List.append_assoc, M₁, Ti, So, o] at s₂ s₃ ⊢
    exact (s₃.trans s₂).symm
  -- the cap passes the merge
  have e₂ : FoamEq k n o (Mo ++ So ++ (M₁ ++ Ti)) (M₁ ++ Ti)
      (whisk k [] (M₁ ++ Ti) (pieceCell k (L ++ [A + a]) (.cap b c) (f :: R)))
      (whisk k Mo Ti (swapUp k L (.merge A a) [] (.split b c) (f :: R)) *
        whisk k [] (Si ++ Ti) (swapUp k L (.merge A a) [] (.merge b c) (f :: R)) *
        whisk k M₁ Ti (pieceCell k (L ++ [A, a]) (.cap b c) (f :: R))) := by
    have hSi : wordAct (webAct n) (Si ++ Ti) o =
        some (eraseZeros (L ++ A :: a :: b :: c :: f :: R)) := by
      simpa [Si, Ti, splitLeft] using hSL
    have mS₁ : whisk k Mo Ti (swapUp k L (.merge A a) [] (.split b c) (f :: R)) ∈ foamCells k n o
        (Mo ++ So ++ (M₁ ++ Ti)) (Mo ++ (M₁ ++ (Si ++ Ti))) :=
      whisk_mem _ _ uS hbc' (by simp [So, M₁]) (by simp [Si, M₁])
    have mM₁ : whisk k [] (Si ++ Ti) (swapUp k L (.merge A a) [] (.merge b c) (f :: R)) ∈
        foamCells k n o (Mo ++ (M₁ ++ (Si ++ Ti))) (M₁ ++ (Mi ++ (Si ++ Ti))) :=
      whisk_mem _ _ uM hSi (by simp [Mo, M₁]) (by simp [Mi, M₁])
    have r₁ := FoamEq.whisk (o := o) [] Ti hκ hbc'
      (X := M₁ ++ (Mi ++ (Si ++ Ti))) (Y := M₁ ++ Ti) (by simp [M₁, Mi, Si]) (by simp [M₁])
    have r₂ := iM.whisk (o := o) [] (Si ++ Ti) hSi
      (X := Mo ++ (M₁ ++ (Si ++ Ti))) (Y := Mo ++ (M₁ ++ (Si ++ Ti))) (by simp [Mo, M₁])
      (by simp [Mo, M₁])
    have r₃ := iS.whisk (o := o) Mo Ti hbc'
      (X := Mo ++ So ++ (M₁ ++ Ti)) (Y := Mo ++ So ++ (M₁ ++ Ti)) (by simp [So, M₁])
      (by simp [So, M₁])
    have mk : whisk k [] (M₁ ++ Ti) (pieceCell k (L ++ [A + a]) (.cap b c) (f :: R)) ∈
        foamCells k n o (Mo ++ So ++ (M₁ ++ Ti)) (M₁ ++ Ti) := by
      refine whisk_mem _ _ mko ?_ (by simp [Mo, So]) (by simp)
      rw [wordAct_append, hbc']
      simpa [M₁] using wordAct_mergeWord (n := n) L A a ((b + c) :: f :: R) hA
    have s₁ := FoamEq.mul_left (mul_mem_cells mS₁ mM₁) r₁
    have mD : whisk k Mo Ti (swapDown k L (.merge A a) [] (.split b c) (f :: R)) ∈ foamCells k n o
        (Mo ++ (M₁ ++ (Si ++ Ti))) (Mo ++ So ++ (M₁ ++ Ti)) :=
      whisk_mem _ _ dS hbc' (by simp [M₁, Si]) (by simp [So, M₁])
    have s₂ := FoamEq.mul_left mS₁ (r₂.mul_right mD)
    simp only [map_mul, map_one, one_mul] at s₂ r₃
    have s₃ := (s₂.trans r₃).mul_right mk
    simp only [map_mul, whisk_whisk, mul_assoc, one_mul, mul_one, List.append_assoc,
      List.nil_append, List.append_nil, M₁, Ti, So, Mo, Si, o] at s₁ s₃ ⊢
    exact (s₁.trans s₃).symm
  have hoTM : wordAct (webAct n) (To ++ M₁) o =
      some (eraseZeros (L ++ (A + a) :: (b + c) :: f :: R)) := hTM
  have hMT : wordAct (webAct n) (M₁ ++ Ti) o =
      some (eraseZeros (L ++ (A + a) :: (b + c) :: f :: R)) := by
    rw [wordAct_append, hbc']
    simpa [M₁] using wordAct_mergeWord (n := n) L A a ((b + c) :: f :: R) hA
  have mDT : swapDown k L (.merge A a) [] (.split (b + c) f) R ∈
      foamCells k n o (M₁ ++ Ti) (To ++ M₁) := dT
  have mUT : swapUp k L (.merge A a) [] (.split (b + c) f) R ∈
      foamCells k n o (To ++ M₁) (M₁ ++ Ti) := uT
  have mcap : pieceCell k (L ++ [A + a]) (.cap b c) (f :: R) ∈
      foamCells k n (some (eraseZeros (L ++ (A + a) :: (b + c) :: f :: R))) (Mo ++ So) [] := by
    simpa [Mo, So] using mko
  have x₁ : FoamEq k n o (Mo ++ So ++ (M₁ ++ Ti)) ([] ++ (To ++ M₁))
      (whisk k [] (M₁ ++ Ti) (pieceCell k (L ++ [A + a]) (.cap b c) (f :: R)) *
        whisk k [] [] (swapDown k L (.merge A a) [] (.split (b + c) f) R))
      (whisk k (Mo ++ So) [] (swapDown k L (.merge A a) [] (.split (b + c) f) R) *
        whisk k [] (To ++ M₁) (pieceCell k (L ++ [A + a]) (.cap b c) (f :: R))) :=
    FoamEq.exchange mDT hMT mcap
  have mM₁ : whisk k Mo [] cR ∈ foamCells k n o (Mo ++ splitRight (L ++ [A + a]) b c f ++ M₁)
      (Mo ++ M₁ ++ splitRight (L ++ [A, a]) b c f) :=
    whisk_mem _ _ mcR rfl (by simp) (by simp)
  have mν : whisk k (Mo ++ M₁) [] (pieceCell k (L ++ [A, a]) (.coassoc b c f) R) ∈
      foamCells k n o (Mo ++ M₁ ++ splitRight (L ++ [A, a]) b c f) (Mo ++ M₁ ++ (Si ++ Ti)) :=
    whisk_mem _ _ mci (by simp [o]) (by simp) (by simp [Si, Ti, splitLeft])
  have mDS : whisk k Mo Ti (swapDown k L (.merge A a) [] (.split b c) (f :: R)) ∈
      foamCells k n o (Mo ++ M₁ ++ (Si ++ Ti)) (Mo ++ So ++ (M₁ ++ Ti)) :=
    whisk_mem _ _ dS hbc' (by simp [M₁, Si]) (by simp [So, M₁])
  have mrest : whisk k [] (To ++ M₁) (pieceCell k (L ++ [A + a]) (.cap b c) (f :: R)) *
      swapUp k L (.merge A a) [] (.split (b + c) f) R ∈
      foamCells k n o (Mo ++ So ++ (To ++ M₁)) (M₁ ++ Ti) :=
    mul_mem_cells (y := To ++ M₁) (whisk_mem _ _ mcap hoTM (by simp) (by simp)) mUT
  have mkS : whisk k [] (M₁ ++ Ti) (pieceCell k (L ++ [A + a]) (.cap b c) (f :: R)) ∈
      foamCells k n o (Mo ++ So ++ (M₁ ++ Ti)) (M₁ ++ Ti) :=
    whisk_mem _ _ mcap hMT (by simp) (by simp)
  have mrest₂ : whisk k [] (Si ++ Ti) (swapUp k L (.merge A a) [] (.merge b c) (f :: R)) *
      whisk k M₁ Ti (pieceCell k (L ++ [A, a]) (.cap b c) (f :: R)) ∈
      foamCells k n o (Mo ++ M₁ ++ (Si ++ Ti)) (M₁ ++ Ti) := by
    refine mul_mem_cells (y := M₁ ++ Mi ++ (Si ++ Ti))
      (whisk_mem _ _ uM (by simpa [Si, Ti, splitLeft] using hSL) (by simp [Mo, M₁])
        (by simp [Mi, M₁]))
      (whisk_mem _ _ mki (hbc'.trans (by simp)) (by simp [Mi, Si]) (by simp))
  have x₂ : FoamEq k n o (Mo ++ M₁ ++ splitRight (L ++ [A, a]) b c f)
      (M₁ ++ Mi ++ splitLeft (L ++ [A, a]) b c f)
      (whisk k [] (splitRight (L ++ [A, a]) b c f)
          (swapUp k L (.merge A a) [] (.merge b c) (f :: R)) *
        whisk k (M₁ ++ Mi) [] (pieceCell k (L ++ [A, a]) (.coassoc b c f) R))
      (whisk k (Mo ++ M₁) [] (pieceCell k (L ++ [A, a]) (.coassoc b c f) R) *
        whisk k [] (splitLeft (L ++ [A, a]) b c f)
          (swapUp k L (.merge A a) [] (.merge b c) (f :: R))) :=
    FoamEq.exchange mci hSR (by simpa [Mo, Mi, M₁] using uM)
  have q₁ := (e₁.whisk Mo [] rfl (X := Mo ++ splitRight (L ++ [A + a]) b c f ++ M₁)
    (Y := Mo ++ So ++ (To ++ M₁)) (by simp) (by simp [So, To, splitLeft])).mul_right mrest
  have q₂ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mM₁ mν) mDS) (x₁.symm.mul_right mUT)
  have q₃ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mM₁ mν) mDS) (FoamEq.mul_left mkS iT)
  have q₄ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mM₁ mν) mDS) e₂
  have q₅ := FoamEq.mul_left (mul_mem_cells mM₁ mν) ((iS'.whisk (o := o) Mo Ti hbc'
    (X := Mo ++ M₁ ++ (Si ++ Ti)) (Y := Mo ++ M₁ ++ (Si ++ Ti)) (by simp [M₁, Si])
    (by simp [M₁, Si])).mul_right mrest₂)
  have q₆ := FoamEq.mul_left mM₁ (x₂.symm.mul_right (whisk_mem (k := k) (o := o)
    (X := M₁ ++ Mi ++ splitLeft (L ++ [A, a]) b c f) (Y := M₁ ++ Ti) M₁ Ti mki
    (hbc'.trans (by simp)) (by simp [Mi, Ti, splitLeft]) (by simp)))
  simp only [cR, splitRight, splitLeft, map_mul, map_one, whisk_whisk, whisk_nil, mul_assoc,
    one_mul, mul_one, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, M₁,
    Mo, Mi, Si, So, Ti, To, o] at q₁ q₂ q₃ q₄ q₅ q₆ ⊢
  exact q₁.trans (q₂.trans (q₃.trans (q₄.trans (q₅.trans q₆))))

end FoamCat
