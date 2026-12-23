/-
The pentagon of seam crossings.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.MergeAdjoint

/-!
# The pentagon of seam crossings

* `FoamCat.mergeCoassoc_pentagon`: the relation between the two ways of reordering three
  merges, for the reverse seam crossings.
* `FoamCat.coassoc_pentagon`: the same for splits, obtained by pairing with merges.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

variable (L : List ℕ) (a b c d : ℕ) (R : List ℕ)

/-- The reverse seam crossings of three merges, by the two outer bracketings. -/
noncomputable def mergePentagonShort (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (mergeWord L a b) (mergeCoassoc k L (a + b) c d R) *
    whisk k (mergeWord L (a + b) (c + d)) [] (swapUp k L (.merge a b) [] (.merge c d) R) *
    whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeCoassoc k L a b (c + d) R)

/-- The reverse seam crossings of three merges, by the three inner bracketings. -/
noncomputable def mergePentagonLong (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (mergeWord L (a + b + c) d) [] (mergeCoassoc k L a b c (d :: R)) *
    whisk k [] (mergeWord (L ++ [a]) b c) (mergeCoassoc k L a (b + c) d R) *
    whisk k (mergeWord L a (b + c + d)) [] (mergeCoassoc k (L ++ [a]) b c d R)

/-- The reverse seam crossings of three splits, by the two outer bracketings. -/
noncomputable def splitPentagonShort (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (splitWord (L ++ [a, b]) c d) [] (pieceCell k L (.coassoc a b (c + d)) R) *
    whisk k [] (splitWord L (a + b) (c + d)) (swapUp k L (.split a b) [] (.split c d) R) *
    whisk k (splitWord L a b) [] (pieceCell k L (.coassoc (a + b) c d) R)

/-- The reverse seam crossings of three splits, by the three inner bracketings. -/
noncomputable def splitPentagonLong (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (splitWord L a (b + c + d)) (pieceCell k (L ++ [a]) (.coassoc b c d) R) *
    whisk k (splitWord (L ++ [a]) b c) [] (pieceCell k L (.coassoc a (b + c) d) R) *
    whisk k [] (splitWord L (a + b + c) d) (pieceCell k L (.coassoc a b c) (d :: R))

variable (h : a + b + c + d ≤ n)

/-- Three invertible foams in a row are invertible. -/
theorem mul_three_inverse {o : Option (List ℕ)} {x y z : List WebStep}
    {p₁ p₂ p₃ q₁ q₂ q₃ : FoamCell k} (hp₁ : p₁ ∈ foamCells k n o x y)
    (hp₂ : p₂ ∈ foamCells k n o y z) (hq₁ : q₁ ∈ foamCells k n o y x)
    (hq₂ : q₂ ∈ foamCells k n o z y) (h₁ : FoamEq k n o x x (p₁ * q₁) 1)
    (h₂ : FoamEq k n o y y (p₂ * q₂) 1) (h₃ : FoamEq k n o z z (p₃ * q₃) 1) :
    FoamEq k n o x x (p₁ * p₂ * p₃ * (q₃ * q₂ * q₁)) 1 := by
  have e₁ := FoamEq.mul_left (mul_mem_cells hp₁ hp₂) (h₃.mul_right (mul_mem_cells hq₂ hq₁))
  have e₂ := FoamEq.mul_left hp₁ (h₂.mul_right hq₁)
  simp only [mul_assoc, one_mul] at e₁ e₂ ⊢
  exact e₁.trans (e₂.trans h₁)

include h

/-- The pentagon of the reverse seam crossings of merges. -/
theorem mergeCoassoc_pentagon :
    FoamEq k n (some (eraseZeros (L ++ [a, b, c, d] ++ R)))
      (mergeLeft L (a + b) c d ++ mergeWord L a b)
      (mergeRight L a b (c + d) ++ mergeWord (L ++ [a, b]) c d)
      (mergePentagonShort L a b c d R k) (mergePentagonLong L a b c d R k) := by
  set o := some (eraseZeros (L ++ [a, b, c, d] ++ R)) with ho
  set T := mergeLeft L (a + b) c d ++ mergeWord L a b with hT
  set X := mergeRight L a b (c + d) ++ mergeWord (L ++ [a, b]) c d with hX
  set P₁ := mergeRight L (a + b) c d ++ mergeWord L a b with hP₁
  set P₂ := mergeLeft L a b (c + d) ++ mergeWord (L ++ [a, b]) c d with hP₂
  set N₁ := mergeLeft L a (b + c) d ++ mergeWord (L ++ [a]) b c with hN₁
  set N₂ := mergeRight L a (b + c) d ++ mergeWord (L ++ [a]) b c with hN₂
  have hab : wordAct (webAct n) (mergeWord L a b) o =
      some (eraseZeros (L ++ [a + b, c, d] ++ R)) :=
    (wordAct_mergeWord' L a b (c :: d :: R) (by simp [ho]) (by omega)).trans (by simp)
  have hcd : wordAct (webAct n) (mergeWord (L ++ [a, b]) c d) o =
      some (eraseZeros (L ++ [a, b, c + d] ++ R)) :=
    (wordAct_mergeWord' (L ++ [a, b]) c d R (by simp [ho]) (by omega)).trans (by simp)
  have hbc : wordAct (webAct n) (mergeWord (L ++ [a]) b c) o =
      some (eraseZeros (L ++ [a, b + c, d] ++ R)) :=
    (wordAct_mergeWord' (L ++ [a]) b c (d :: R) (by simp [ho]) (by omega)).trans (by simp)
  have c₁ : whisk k [] (mergeWord L a b) (mergeCoassoc k L (a + b) c d R) ∈ foamCells k n o T P₁ :=
    whisk_mem _ _ (mergeCoassoc_mem L (a + b) c d R h) hab (by simp [hT]) (by simp [hP₁])
  have a₁ : whisk k [] (mergeWord L a b) (mergeAssoc k L (a + b) c d R) ∈ foamCells k n o P₁ T :=
    whisk_mem _ _ (mergeAssoc_mem L (a + b) c d R h) hab (by simp [hP₁]) (by simp [hT])
  have c₂ : whisk k (mergeWord L (a + b) (c + d)) [] (swapUp k L (.merge a b) [] (.merge c d) R) ∈
      foamCells k n o P₁ P₂ :=
    whisk_mem _ _ (swapUp_mem L (.merge a b) [] (.merge c d) R (by simp [Vertex.input]; omega)
      (by simp [Vertex.input]; omega)) (by simp [ho, Vertex.input])
      (by simp [hP₁, mergeRight, Vertex.output]) (by simp [hP₂, mergeLeft, Vertex.input])
  have a₂ : whisk k (mergeWord L (a + b) (c + d)) []
      (swapDown k L (.merge a b) [] (.merge c d) R) ∈ foamCells k n o P₂ P₁ :=
    whisk_mem _ _ (swapDown_mem L (.merge a b) [] (.merge c d) R (by simp [Vertex.input]; omega)
      (by simp [Vertex.input]; omega)) (by simp [ho, Vertex.input])
      (by simp [hP₂, mergeLeft, Vertex.input]) (by simp [hP₁, mergeRight, Vertex.output])
  have c₃ : whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeCoassoc k L a b (c + d) R) ∈
      foamCells k n o P₂ X :=
    whisk_mem _ _ (mergeCoassoc_mem L a b (c + d) R (by omega)) hcd (by simp [hP₂]) (by simp [hX])
  have a₃ : whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeAssoc k L a b (c + d) R) ∈
      foamCells k n o X P₂ :=
    whisk_mem _ _ (mergeAssoc_mem L a b (c + d) R (by omega)) hcd (by simp [hX]) (by simp [hP₂])
  have d₁ : whisk k (mergeWord L (a + b + c) d) [] (mergeCoassoc k L a b c (d :: R)) ∈
      foamCells k n o T N₁ :=
    whisk_mem _ _ (mergeCoassoc_mem L a b c (d :: R) (by omega)) (by simp [ho])
      (by simp [hT, mergeLeft]) (by simp [hN₁, mergeLeft, mergeRight, add_assoc])
  have b₁ : whisk k (mergeWord L (a + b + c) d) [] (mergeAssoc k L a b c (d :: R)) ∈
      foamCells k n o N₁ T :=
    whisk_mem _ _ (mergeAssoc_mem L a b c (d :: R) (by omega)) (by simp [ho])
      (by simp [hN₁, mergeLeft, mergeRight, add_assoc]) (by simp [hT, mergeLeft])
  have d₂ : whisk k [] (mergeWord (L ++ [a]) b c) (mergeCoassoc k L a (b + c) d R) ∈
      foamCells k n o N₁ N₂ :=
    whisk_mem _ _ (mergeCoassoc_mem L a (b + c) d R (by omega)) hbc (by simp [hN₁])
      (by simp [hN₂])
  have b₂ : whisk k [] (mergeWord (L ++ [a]) b c) (mergeAssoc k L a (b + c) d R) ∈
      foamCells k n o N₂ N₁ :=
    whisk_mem _ _ (mergeAssoc_mem L a (b + c) d R (by omega)) hbc (by simp [hN₂]) (by simp [hN₁])
  have d₃ : whisk k (mergeWord L a (b + c + d)) [] (mergeCoassoc k (L ++ [a]) b c d R) ∈
      foamCells k n o N₂ X :=
    whisk_mem _ _ (mergeCoassoc_mem (L ++ [a]) b c d R (by omega)) (by simp [ho])
      (by simp [hN₂, mergeLeft, mergeRight]) (by simp [hX, mergeRight, add_assoc])
  have b₃ : whisk k (mergeWord L a (b + c + d)) [] (mergeAssoc k (L ++ [a]) b c d R) ∈
      foamCells k n o X N₂ :=
    whisk_mem _ _ (mergeAssoc_mem (L ++ [a]) b c d R (by omega)) (by simp [ho])
      (by simp [hX, mergeRight, add_assoc]) (by simp [hN₂, mergeLeft, mergeRight])
  have hrel : FoamEq k n o X T
      (whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeAssoc k L a b (c + d) R) *
          whisk k (mergeWord L (a + b) (c + d)) [] (swapDown k L (.merge a b) [] (.merge c d) R) *
          whisk k [] (mergeWord L a b) (mergeAssoc k L (a + b) c d R))
      (whisk k (mergeWord L a (b + c + d)) [] (mergeAssoc k (L ++ [a]) b c d R) *
          whisk k [] (mergeWord (L ++ [a]) b c) (mergeAssoc k L a (b + c) d R) *
          whisk k (mergeWord L (a + b + c) d) [] (mergeAssoc k L a b c (d :: R))) := by
    refine FoamEq.of_rel_sub ?_ (mul_mem_cells (mul_mem_cells a₃ a₂) a₁)
      (mul_mem_cells (mul_mem_cells b₃ b₂) b₁)
    simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inr (.inr (.inr ⟨L, a, b, c, d, R, ho, hX, hT, ?_⟩))))
    simp [placed, swapDown]
  have i₁ : FoamEq k n o T T
      (whisk k [] (mergeWord L a b) (mergeCoassoc k L (a + b) c d R) *
        whisk k [] (mergeWord L a b) (mergeAssoc k L (a + b) c d R)) 1 := by
    simpa using (mergeCoassoc_mul_mergeAssoc (k := k) L (a + b) c d R h).whisk [] (mergeWord L a b)
      hab (X := T) (Y := T) (by simp [hT]) (by simp [hT])
  have i₂ : FoamEq k n o P₁ P₁
      (whisk k (mergeWord L (a + b) (c + d)) [] (swapUp k L (.merge a b) [] (.merge c d) R) *
        whisk k (mergeWord L (a + b) (c + d)) []
          (swapDown k L (.merge a b) [] (.merge c d) R)) 1 := by
    simpa using (swapUp_mul_swapDown (k := k) L (.merge a b) [] (.merge c d) R
      (by simp [Vertex.input]; omega) (by simp [Vertex.input]; omega)).whisk
      (o := o) (mergeWord L (a + b) (c + d)) [] (by simp [ho, Vertex.input]) (X := P₁) (Y := P₁)
      (by simp [hP₁, mergeRight, Vertex.output]) (by simp [hP₁, mergeRight, Vertex.output])
  have i₃ : FoamEq k n o P₂ P₂
      (whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeCoassoc k L a b (c + d) R) *
        whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeAssoc k L a b (c + d) R)) 1 := by
    simpa using (mergeCoassoc_mul_mergeAssoc (k := k) L a b (c + d) R (by omega)).whisk []
      (mergeWord (L ++ [a, b]) c d) hcd (X := P₂) (Y := P₂) (by simp [hP₂]) (by simp [hP₂])
  have j₁ : FoamEq k n o X X
      (whisk k (mergeWord L a (b + c + d)) [] (mergeAssoc k (L ++ [a]) b c d R) *
        whisk k (mergeWord L a (b + c + d)) [] (mergeCoassoc k (L ++ [a]) b c d R)) 1 := by
    simpa using (mergeAssoc_mul_mergeCoassoc (k := k) (L ++ [a]) b c d R (by omega)).whisk (o := o)
      (mergeWord L a (b + c + d)) [] (by simp [ho]) (X := X) (Y := X)
      (by simp [hX, mergeRight, add_assoc]) (by simp [hX, mergeRight, add_assoc])
  have j₂ : FoamEq k n o N₂ N₂
      (whisk k [] (mergeWord (L ++ [a]) b c) (mergeAssoc k L a (b + c) d R) *
        whisk k [] (mergeWord (L ++ [a]) b c) (mergeCoassoc k L a (b + c) d R)) 1 := by
    simpa using (mergeAssoc_mul_mergeCoassoc (k := k) L a (b + c) d R (by omega)).whisk []
      (mergeWord (L ++ [a]) b c) hbc (X := N₂) (Y := N₂) (by simp [hN₂]) (by simp [hN₂])
  have j₃ : FoamEq k n o N₁ N₁
      (whisk k (mergeWord L (a + b + c) d) [] (mergeAssoc k L a b c (d :: R)) *
        whisk k (mergeWord L (a + b + c) d) [] (mergeCoassoc k L a b c (d :: R))) 1 := by
    simpa using (mergeAssoc_mul_mergeCoassoc (k := k) L a b c (d :: R) (by omega)).whisk (o := o)
      (mergeWord L (a + b + c) d) [] (by simp [ho]) (X := N₁) (Y := N₁)
      (by simp [hN₁, mergeLeft, mergeRight, add_assoc])
      (by simp [hN₁, mergeLeft, mergeRight, add_assoc])
  have qp := mul_three_inverse c₁ c₂ a₁ a₂ i₁ i₂ i₃
  have pq := mul_three_inverse b₃ b₂ d₃ d₂ j₁ j₂ j₃
  have e₁ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells c₁ c₂) c₃) pq
  have e₂ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells c₁ c₂) c₃)
    (hrel.mul_right (mul_mem_cells (mul_mem_cells d₁ d₂) d₃))
  have e₃ := qp.mul_right (mul_mem_cells (mul_mem_cells d₁ d₂) d₃)
  simp only [mergePentagonShort, mergePentagonLong, mul_assoc, mul_one, one_mul] at e₁ e₂ e₃ ⊢
  exact e₁.symm.trans (e₂.symm.trans e₃)

/-- The pentagon of the reverse seam crossings of splits. -/
theorem coassoc_pentagon :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c + d] ++ R)))
      (splitWord (L ++ [a, b]) c d ++ splitRight L a b (c + d))
      (splitWord L a b ++ splitLeft L (a + b) c d)
      (splitPentagonShort L a b c d R k) (splitPentagonLong L a b c d R k) := by
  have hMab := isWebAdjoint_merge (k := k) (n := n) L a b (c :: d :: R) (by omega)
  have hMcd := isWebAdjoint_merge (k := k) (n := n) (L ++ [a, b]) c d R (by omega)
  have hMbc := isWebAdjoint_merge (k := k) (n := n) (L ++ [a]) b c (d :: R) (by omega)
  have hMabcd := isWebAdjoint_merge (k := k) (n := n) L (a + b) (c + d) R (by omega)
  have hMd := isWebAdjoint_merge (k := k) (n := n) L (a + b + c) d R h
  have hMa := isWebAdjoint_merge (k := k) (n := n) L a (b + c + d) R (by omega)
  have hl₁ := isWebAdjoint_mergeLeft (k := k) (n := n) L (a + b) c d R h
  have hr₁ := isWebAdjoint_mergeRight (k := k) (n := n) L (a + b) c d R h
  have hl₂ := isWebAdjoint_mergeLeft (k := k) (n := n) L a b (c + d) R (by omega)
  have hr₂ := isWebAdjoint_mergeRight (k := k) (n := n) L a b (c + d) R (by omega)
  have hl₃ := isWebAdjoint_mergeLeft (k := k) (n := n) L a b c (d :: R) (by omega)
  have hr₃ := isWebAdjoint_mergeRight (k := k) (n := n) L a b c (d :: R) (by omega)
  have hl₄ := isWebAdjoint_mergeLeft (k := k) (n := n) L a (b + c) d R (by omega)
  have hr₄ := isWebAdjoint_mergeRight (k := k) (n := n) L a (b + c) d R (by omega)
  have hl₅ := isWebAdjoint_mergeLeft (k := k) (n := n) (L ++ [a]) b c d R (by omega)
  have hr₅ := isWebAdjoint_mergeRight (k := k) (n := n) (L ++ [a]) b c d R (by omega)
  have P₁ := mergeCoassoc_pairing (k := k) (n := n) L (a + b) c d R h
  have P₂ := swapUp_pairing (k := k) (n := n) L a b [] c d R (by omega) (by omega)
  have P₃ := mergeCoassoc_pairing (k := k) (n := n) L a b (c + d) R (by omega)
  have Q₁ := mergeCoassoc_pairing (k := k) (n := n) L a b c (d :: R) (by omega)
  have Q₂ := mergeCoassoc_pairing (k := k) (n := n) L a (b + c) d R (by omega)
  have Q₃ := mergeCoassoc_pairing (k := k) (n := n) (L ++ [a]) b c d R (by omega)
  have mc₁ := mergeCoassoc_mem (k := k) (n := n) L (a + b) c d R h
  have ms₁ := pieceCell_coassoc_mem (k := k) (n := n) L (a + b) c d R
  have mc₃ := mergeCoassoc_mem (k := k) (n := n) L a b (c + d) R (by omega)
  have ms₃ := pieceCell_coassoc_mem (k := k) (n := n) L a b (c + d) R
  have mc₄ := mergeCoassoc_mem (k := k) (n := n) L a (b + c) d R (by omega)
  have ms₄ := pieceCell_coassoc_mem (k := k) (n := n) L a (b + c) d R
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, add_assoc]
    at hMab hMcd hMbc hMabcd hMd hMa hl₁ hr₁ hl₂ hr₂ hl₃ hr₃ hl₄ hr₄ hl₅ hr₅ P₁ P₂ P₃ Q₁ Q₂ Q₃
      mc₁ ms₁ mc₃ ms₃ mc₄ ms₄ ⊢
  have F₁ := P₁.whisk_lower hMab hl₁ hr₁ mc₁ ms₁
  have F₂ := P₂.whisk_upper hMabcd
  have F₃ := P₃.whisk_lower hMcd hl₂ hr₂ mc₃ ms₃
  have G₁ := Q₁.whisk_upper hMd
  have G₂ := Q₂.whisk_lower hMbc hl₄ hr₄ mc₄ ms₄
  have G₃ := Q₃.whisk_upper hMa
  have aT := hMab.comp hl₁
  have aP₁ := hMab.comp hr₁
  have aP₂ := hMcd.comp hl₂
  have aX := hMcd.comp hr₂
  have aN₁ := hMbc.comp hl₄
  have aN₂ := hMbc.comp hr₄
  have hPent := mergeCoassoc_pentagon (k := k) L a b c d R h
  let o : Option (List ℕ) := some (eraseZeros (L ++ a :: b :: c :: d :: R))
  let o' : Option (List ℕ) := some (eraseZeros (L ++ (a + (b + (c + d))) :: R))
  have mτ₁ : whisk k [] (mergeWord L a b) (mergeCoassoc k L (a + b) c d R) ∈ foamCells k n o
      (mergeLeft L (a + b) c d ++ mergeWord L a b) (mergeRight L (a + b) c d ++ mergeWord L a b) :=
    whisk_mem _ _ mc₁ hMab.act_left (by simp) (by simp)
  have mτ₂ : whisk k (mergeWord L (a + b) (c + d)) []
      (swapUp k L (.merge a b) [] (.merge c d) R) ∈ foamCells k n o
      (mergeRight L (a + b) c d ++ mergeWord L a b)
      (mergeLeft L a b (c + d) ++ mergeWord (L ++ [a, b]) c d) :=
    whisk_mem _ _ (swapUp_mem L (.merge a b) [] (.merge c d) R (by simp [Vertex.input]; omega)
      (by simp [Vertex.input]; omega)) (by simp [o, Vertex.input])
      (by simp [mergeRight, Vertex.output]) (by simp [mergeLeft, Vertex.input])
  have mν₁ : whisk k (splitWord L a b) [] (pieceCell k L (.coassoc (a + b) c d) R) ∈
      foamCells k n o' (splitWord L a b ++ splitRight L (a + b) c d)
        (splitWord L a b ++ splitLeft L (a + b) c d) :=
    whisk_mem _ _ ms₁ rfl (by simp) (by simp)
  have mν₂ : whisk k [] (splitWord L (a + b) (c + d))
      (swapUp k L (.split a b) [] (.split c d) R) ∈ foamCells k n o'
      (splitWord (L ++ [a, b]) c d ++ splitLeft L a b (c + d))
      (splitWord L a b ++ splitRight L (a + b) c d) :=
    whisk_mem _ _ (swapUp_mem L (.split a b) [] (.split c d) R (by simp [Vertex.input]; omega)
      (by simp [Vertex.input]; omega)) (hMabcd.act_right.trans (by simp [Vertex.input]))
      (by simp [splitLeft, Vertex.output]) (by simp [splitRight, Vertex.input])
  have mν₃ : whisk k (splitWord (L ++ [a, b]) c d) [] (pieceCell k L (.coassoc a b (c + d)) R) ∈
      foamCells k n o' (splitWord (L ++ [a, b]) c d ++ splitRight L a b (c + d))
        (splitWord (L ++ [a, b]) c d ++ splitLeft L a b (c + d)) :=
    whisk_mem _ _ ms₃ rfl (by simp) (by simp)
  have md₁ : whisk k (mergeWord L (a + (b + c)) d) [] (mergeCoassoc k L a b c (d :: R)) ∈
      foamCells k n o (mergeLeft L (a + b) c d ++ mergeWord L a b)
      (mergeLeft L a (b + c) d ++ mergeWord (L ++ [a]) b c) :=
    whisk_mem _ _ (mergeCoassoc_mem L a b c (d :: R) (by omega)) (by simp [o])
      (by simp [mergeLeft, add_assoc]) (by simp [mergeLeft, mergeRight])
  have md₂ : whisk k [] (mergeWord (L ++ [a]) b c) (mergeCoassoc k L a (b + c) d R) ∈
      foamCells k n o (mergeLeft L a (b + c) d ++ mergeWord (L ++ [a]) b c)
      (mergeRight L a (b + c) d ++ mergeWord (L ++ [a]) b c) :=
    whisk_mem _ _ mc₄ hMbc.act_left (by simp) (by simp)
  have mn₄ : whisk k (splitWord (L ++ [a]) b c) [] (pieceCell k L (.coassoc a (b + c) d) R) ∈
      foamCells k n o' (splitWord (L ++ [a]) b c ++ splitRight L a (b + c) d)
        (splitWord (L ++ [a]) b c ++ splitLeft L a (b + c) d) :=
    whisk_mem _ _ ms₄ rfl (by simp) (by simp)
  have mn₅ : whisk k [] (splitWord L a (b + (c + d))) (pieceCell k (L ++ [a]) (.coassoc b c d) R) ∈
      foamCells k n o' (splitWord (L ++ [a, b]) c d ++ splitRight L a b (c + d))
        (splitWord (L ++ [a]) b c ++ splitRight L a (b + c) d) :=
    whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [a]) b c d R)
      (hMa.act_right.trans (by simp [add_assoc])) (by simp [splitRight])
      (by simp [splitRight, splitLeft, add_assoc])
  have mn₆ : whisk k [] (splitWord L (a + (b + c)) d) (pieceCell k L (.coassoc a b c) (d :: R)) ∈
      foamCells k n o' (splitWord (L ++ [a]) b c ++ splitLeft L a (b + c) d)
        (splitWord L a b ++ splitLeft L (a + b) c d) :=
    whisk_mem _ _ (pieceCell_coassoc_mem L a b c (d :: R))
      (hMd.act_right.trans (by simp [add_assoc])) (by simp [splitRight, splitLeft])
      (by simp [splitLeft, add_assoc])
  simp only [mergePentagonShort, mergePentagonLong, splitPentagonShort, splitPentagonLong,
    mergeLeft, mergeRight, splitLeft, splitRight, mergeLeftCounit, mergeRightCounit, mergeLeftUnit,
    mergeRightUnit, map_mul, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append,
    mul_assoc, add_assoc, o, o']
    at F₁ F₂ F₃ G₁ G₂ G₃ aT aP₁ aP₂ aX aN₁ aN₂ hPent mτ₁ mτ₂ mν₁ mν₂ mν₃ md₁ md₂ mn₄ mn₅ mn₆ ⊢
  have short := (F₁.mul aP₁ aP₂ mτ₁ mν₂ F₂).mul aP₂ aX (mul_mem_cells mτ₁ mτ₂) mν₃ F₃
  have long := (G₁.mul aN₁ aN₂ md₁ mn₄ G₂).mul aN₂ aX (mul_mem_cells md₁ md₂) mn₅ G₃
  simp only [mul_assoc] at short long
  exact short.unique aT aX (mul_mem_cells mν₃ (mul_mem_cells mν₂ mν₁))
    (mul_mem_cells mn₅ (mul_mem_cells mn₄ mn₆)) hPent long

end FoamCat
