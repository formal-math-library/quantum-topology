/-
Seam crossings with a thick last label through those with a thin last label.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.PieceExpansions
import Canon.Lemmas.FoamCategories.FoamCalculus.Pentagon

/-!
# Seam crossings in terms of thinner ones

A seam crossing that ends at an edge of label `c + 1` is crossed through a blister with edges
`c`, `1` on that edge.  Under the upper split of the blister the pentagon replaces it.

* `FoamCat.thinBlister_insert`: a foam between webs that end at such an edge.
* `FoamCat.coassoc_succ_foamEq`, `FoamCat.assoc_succ_foamEq`: the seam crossings of `a`, `b`,
  `c + 1`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A foam with a thin blister on an edge that both of its webs end at. -/
theorem thinBlister_insert {o : Option (List ℕ)} {x y : List WebStep} {m : FoamCell k}
    (L : List ℕ) (r : ℕ) (R : List ℕ) (h : r + 1 ≤ n) (hm : m ∈ foamCells k n o x y)
    (hx : wordAct (webAct n) x o = some (eraseZeros (L ++ [r + 1] ++ R)))
    (hy : wordAct (webAct n) y o = some (eraseZeros (L ++ [r + 1] ++ R))) :
    FoamEq k n o x y m
      (whisk k [] x (pieceCell k L (.cup r 1) R) *
        whisk k (mergeWord L r 1 ++ splitWord L r 1) [] m *
        whisk k (mergeWord L r 1) (splitWord L r 1 ++ y)
          (pieceCell k (L ++ [r]) (.dot 1 0) R ^ r) *
        whisk k [] y (pieceCell k L (.cap r 1) R)) := by
  set P := mergeWord L r 1 with hP
  set S := splitWord L r 1 with hS
  have hcup : pieceCell k L (.cup r 1) R ∈ foamCells k n (some (eraseZeros (L ++ [r + 1] ++ R)))
      [] (P ++ S) := by
    simpa [hP, hS] using pieceCell_cup_mem (k := k) L r 1 R (n := n) h
  have e₁ := FoamEq.mul_left hm (((thinBlister_eq (k := k) L r R h).symm).whisk [] y hy
    (X := y) (Y := y) (by simp) (by simp))
  have e₂ : FoamEq k n o ([] ++ x) ((P ++ S) ++ y)
      (whisk k [] x (pieceCell k L (.cup r 1) R) * whisk k (P ++ S) [] m)
      (whisk k [] [] m * whisk k [] y (pieceCell k L (.cup r 1) R)) :=
    FoamEq.exchange hm hx hcup
  have hd : whisk k P S (pieceCell k (L ++ [r]) (.dot 1 0) R ^ r) ∈
      foamCells k n (some (eraseZeros (L ++ [r + 1] ++ R))) (P ++ S) (P ++ S) :=
    whisk_mem _ _ (pow_mem_cells (by
      simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [r]) 1 0 R) r)
      ((wordAct_splitWord L r 1 R).trans (by simp)) (by simp) (by simp)
  have hcap : pieceCell k L (.cap r 1) R ∈ foamCells k n (some (eraseZeros (L ++ [r + 1] ++ R)))
      (P ++ S) [] := by
    simpa [hP, hS] using pieceCell_cap_mem (k := k) L r 1 R (n := n) h
  have e₃ := e₂.symm.mul_right (whisk_mem (X := P ++ S ++ y) (Y := y) [] y
    (mul_mem_cells hd hcap) hy (by simp) (by simp))
  simp only [thinBlister, hP, hS, map_mul, map_one, mul_one, whisk_whisk, whisk_nil,
    List.nil_append, mul_assoc] at e₁ e₃ ⊢
  exact e₁.trans e₃

/-- The pentagon replaces the reverse seam crossing under a split of its last edge. -/
theorem whisk_coassoc_succ (L : List ℕ) (a b c : ℕ) (R : List ℕ) (h : a + b + c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c + 1] ++ R)))
      (splitWord (L ++ [a, b]) c 1 ++ splitRight L a b (c + 1))
      (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1))
      (whisk k (splitWord (L ++ [a, b]) c 1) [] (pieceCell k L (.coassoc a b (c + 1)) R))
      (splitPentagonLong L a b c 1 R k *
        whisk k (splitWord L a b) [] (pieceCell k L (.assoc (a + b) c 1) R) *
        whisk k [] (splitWord L (a + b) (c + 1))
          (swapDown k L (.split a b) [] (.split c 1) R)) := by
  set o := some (eraseZeros (L ++ [a + b + c + 1] ++ R)) with ho
  have hS : wordAct (webAct n) (splitWord L (a + b) (c + 1)) o =
      some (eraseZeros (L ++ [a + b, c + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' L (a + b) (c + 1) R (by simp [add_assoc])]
  have hu : (Vertex.split a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hv : (Vertex.split c 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have m₁ : whisk k (splitWord (L ++ [a, b]) c 1) [] (pieceCell k L (.coassoc a b (c + 1)) R) ∈
      foamCells k n o (splitWord (L ++ [a, b]) c 1 ++ splitRight L a b (c + 1))
        (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1)) :=
    whisk_mem _ _ (pieceCell_coassoc_mem L a b (c + 1) R) (by simp [ho, add_assoc]) (by simp)
      (by simp)
  have m₂ : whisk k [] (splitWord L (a + b) (c + 1)) (swapUp k L (.split a b) [] (.split c 1) R) ∈
      foamCells k n o (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1))
        (splitWord L a b ++ splitRight L (a + b) c 1) :=
    whisk_mem _ _ (swapUp_mem L (.split a b) [] (.split c 1) R hu hv)
      (hS.trans (by simp [Vertex.input]))
      (by simp [splitLeft, Vertex.output]) (by simp [splitRight, Vertex.input])
  have m₂' : whisk k [] (splitWord L (a + b) (c + 1))
      (swapDown k L (.split a b) [] (.split c 1) R) ∈
      foamCells k n o (splitWord L a b ++ splitRight L (a + b) c 1)
        (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1)) :=
    whisk_mem _ _ (swapDown_mem L (.split a b) [] (.split c 1) R hu hv)
      (hS.trans (by simp [Vertex.input]))
      (by simp [splitRight, Vertex.input]) (by simp [splitLeft, Vertex.output])
  have m₃' : whisk k (splitWord L a b) [] (pieceCell k L (.assoc (a + b) c 1) R) ∈
      foamCells k n o (splitWord L a b ++ splitLeft L (a + b) c 1)
        (splitWord L a b ++ splitRight L (a + b) c 1) :=
    whisk_mem _ _ (pieceCell_assoc_mem L (a + b) c 1 R) (by simp [ho]) (by simp) (by simp)
  have i₂ := (swapUp_mul_swapDown (k := k) L (.split a b) [] (.split c 1) R hu hv).whisk (o := o)
    [] (splitWord L (a + b) (c + 1)) (hS.trans (by simp [Vertex.input]))
    (X := splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1))
    (Y := splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1))
    (by simp [splitLeft, Vertex.output]) (by simp [splitLeft, Vertex.output])
  have i₃ := (coassoc_mul_assoc (k := k) L (a + b) c 1 R h).whisk (o := o) (splitWord L a b) []
    (by simp [ho]) (X := splitWord L a b ++ splitRight L (a + b) c 1)
    (Y := splitWord L a b ++ splitRight L (a + b) c 1) (by simp) (by simp)
  have p := coassoc_pentagon (k := k) (n := n) L a b c 1 R h
  have e₁ := p.mul_right (mul_mem_cells m₃' m₂')
  have e₂ := (FoamEq.mul_left (mul_mem_cells m₁ m₂) i₃).mul_right m₂'
  have e₃ := FoamEq.mul_left m₁ i₂
  simp only [splitPentagonShort, ho, map_mul, map_one, mul_one, mul_assoc] at e₁ e₂ e₃ ⊢
  exact (e₃.symm.trans e₂.symm).trans e₁

/-- The inverse pentagon replaces the seam crossing under a split of its last edge. -/
theorem whisk_assoc_succ (L : List ℕ) (a b c : ℕ) (R : List ℕ) (h : a + b + c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c + 1] ++ R)))
      (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1))
      (splitWord (L ++ [a, b]) c 1 ++ splitRight L a b (c + 1))
      (whisk k (splitWord (L ++ [a, b]) c 1) [] (pieceCell k L (.assoc a b (c + 1)) R))
      (whisk k [] (splitWord L (a + b) (c + 1)) (swapUp k L (.split a b) [] (.split c 1) R) *
        whisk k (splitWord L a b) [] (pieceCell k L (.coassoc (a + b) c 1) R) *
        (whisk k [] (splitWord L (a + b + c) 1) (pieceCell k L (.assoc a b c) (1 :: R)) *
          whisk k (splitWord (L ++ [a]) b c) [] (pieceCell k L (.assoc a (b + c) 1) R) *
          whisk k [] (splitWord L a (b + c + 1)) (pieceCell k (L ++ [a]) (.assoc b c 1) R))) := by
  set o := some (eraseZeros (L ++ [a + b + c + 1] ++ R)) with ho
  set N₁ := splitWord (L ++ [a]) b c ++ splitRight L a (b + c) 1 with hN₁
  set N₂ := splitWord (L ++ [a]) b c ++ splitLeft L a (b + c) 1 with hN₂
  set X := splitWord (L ++ [a, b]) c 1 ++ splitRight L a b (c + 1) with hX
  set Y := splitWord L a b ++ splitLeft L (a + b) c 1 with hY
  have hA : wordAct (webAct n) (splitWord L a (b + c + 1)) o =
      some (eraseZeros (L ++ [a, b + c + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' L a (b + c + 1) R (by simp [add_assoc])]
  have hD : wordAct (webAct n) (splitWord L (a + b + c) 1) o =
      some (eraseZeros (L ++ [a + b + c, 1] ++ R)) := by
    rw [ho, wordAct_splitWord' L (a + b + c) 1 R (by simp)]
  have q₁ : whisk k [] (splitWord L a (b + c + 1)) (pieceCell k (L ++ [a]) (.coassoc b c 1) R) ∈
      foamCells k n o X N₁ :=
    whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [a]) b c 1 R) (hA.trans (by simp))
      (by simp [hX, splitRight, add_assoc]) (by simp [hN₁, splitRight, splitLeft, add_assoc])
  have r₁ : whisk k [] (splitWord L a (b + c + 1)) (pieceCell k (L ++ [a]) (.assoc b c 1) R) ∈
      foamCells k n o N₁ X :=
    whisk_mem _ _ (pieceCell_assoc_mem (L ++ [a]) b c 1 R) (hA.trans (by simp))
      (by simp [hN₁, splitRight, splitLeft, add_assoc]) (by simp [hX, splitRight, add_assoc])
  have q₂ : whisk k (splitWord (L ++ [a]) b c) [] (pieceCell k L (.coassoc a (b + c) 1) R) ∈
      foamCells k n o N₁ N₂ :=
    whisk_mem _ _ (pieceCell_coassoc_mem L a (b + c) 1 R) (by simp [ho, add_assoc])
      (by simp [hN₁]) (by simp [hN₂])
  have r₂ : whisk k (splitWord (L ++ [a]) b c) [] (pieceCell k L (.assoc a (b + c) 1) R) ∈
      foamCells k n o N₂ N₁ :=
    whisk_mem _ _ (pieceCell_assoc_mem L a (b + c) 1 R) (by simp [ho, add_assoc])
      (by simp [hN₂]) (by simp [hN₁])
  have r₃ : whisk k [] (splitWord L (a + b + c) 1) (pieceCell k L (.assoc a b c) (1 :: R)) ∈
      foamCells k n o Y N₂ :=
    whisk_mem _ _ (pieceCell_assoc_mem L a b c (1 :: R)) (hD.trans (by simp))
      (by simp [hY, splitLeft]) (by simp [hN₂, splitRight, splitLeft, add_assoc])
  have j₁ := (coassoc_mul_assoc (k := k) (n := n) (L ++ [a]) b c 1 R (by omega)).whisk (o := o)
    [] (splitWord L a (b + c + 1)) (hA.trans (by simp)) (X := X) (Y := X)
    (by simp [hX, splitRight, add_assoc]) (by simp [hX, splitRight, add_assoc])
  have j₂ := (coassoc_mul_assoc (k := k) (n := n) L a (b + c) 1 R (by omega)).whisk (o := o)
    (splitWord (L ++ [a]) b c) [] (by simp [ho, add_assoc]) (X := N₁) (Y := N₁)
    (by simp [hN₁]) (by simp [hN₁])
  have j₃ := (coassoc_mul_assoc (k := k) (n := n) L a b c (1 :: R) (by omega)).whisk (o := o)
    [] (splitWord L (a + b + c) 1) (hD.trans (by simp)) (X := N₂) (Y := N₂)
    (by simp [hN₂, splitRight, splitLeft, add_assoc])
    (by simp [hN₂, splitRight, splitLeft, add_assoc])
  simp only [map_mul, map_one] at j₁ j₂ j₃
  have inv := mul_three_inverse q₁ q₂ r₁ r₂ j₁ j₂ j₃
  have p := coassoc_pentagon (k := k) (n := n) L a b c 1 R h
  have m₁ : whisk k (splitWord (L ++ [a, b]) c 1) [] (pieceCell k L (.assoc a b (c + 1)) R) ∈
      foamCells k n o (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1)) X :=
    whisk_mem _ _ (pieceCell_assoc_mem L a b (c + 1) R) (by simp [ho, add_assoc]) (by simp)
      (by simp [hX])
  have hu : (Vertex.split a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hv : (Vertex.split c 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have m₂ : whisk k [] (splitWord L (a + b) (c + 1)) (swapUp k L (.split a b) [] (.split c 1) R) *
      whisk k (splitWord L a b) [] (pieceCell k L (.coassoc (a + b) c 1) R) ∈
      foamCells k n o (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1)) Y :=
    mul_mem_cells (y := splitWord L a b ++ splitRight L (a + b) c 1)
      (whisk_mem _ _ (swapUp_mem L (.split a b) [] (.split c 1) R hu hv)
        (by rw [ho, wordAct_splitWord' L (a + b) (c + 1) R (by simp [add_assoc])]
            simp [Vertex.input])
        (by simp [splitLeft, Vertex.output]) (by simp [splitRight, Vertex.input]))
      (whisk_mem _ _ (pieceCell_coassoc_mem L (a + b) c 1 R) (by simp [ho]) (by simp)
        (by simp [hY]))
  have i := ((assoc_mul_coassoc (k := k) (n := n) L a b (c + 1) R (by omega)).whisk (o := o)
    (splitWord (L ++ [a, b]) c 1) [] (by simp [ho, add_assoc])
    (X := splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1))
    (Y := splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1)) (by simp) (by simp))
  have e₁ := FoamEq.mul_left m₁ inv
  have e₂ := FoamEq.mul_left m₁ ((p.symm).mul_right (mul_mem_cells (mul_mem_cells r₃ r₂) r₁))
  have e₃ := i.mul_right (mul_mem_cells m₂ (mul_mem_cells (mul_mem_cells r₃ r₂) r₁))
  simp only [splitPentagonShort, splitPentagonLong, ho, hX, map_mul, map_one, mul_one,
    one_mul, mul_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.symm.trans (e₂.trans e₃)

/-- **The reverse seam crossing with a thick last label**: through those with thinner last
labels, an exchange of two splits, dots on the thin edge, a cup and a cap. -/
theorem coassoc_succ_foamEq (L : List ℕ) (a b c : ℕ) (R : List ℕ) (h : a + b + c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c + 1] ++ R)))
      (splitRight L a b (c + 1)) (splitLeft L a b (c + 1))
      (pieceCell k L (.coassoc a b (c + 1)) R)
      (whisk k [] (splitRight L a b (c + 1)) (pieceCell k (L ++ [a, b]) (.cup c 1) R) *
        whisk k (mergeWord (L ++ [a, b]) c 1) []
          (splitPentagonLong L a b c 1 R k *
            whisk k (splitWord L a b) [] (pieceCell k L (.assoc (a + b) c 1) R) *
            whisk k [] (splitWord L (a + b) (c + 1))
              (swapDown k L (.split a b) [] (.split c 1) R)) *
        whisk k (mergeWord (L ++ [a, b]) c 1)
          (splitWord (L ++ [a, b]) c 1 ++ splitLeft L a b (c + 1))
          (pieceCell k (L ++ [a, b, c]) (.dot 1 0) R ^ c) *
        whisk k [] (splitLeft L a b (c + 1)) (pieceCell k (L ++ [a, b]) (.cap c 1) R)) := by
  set o := some (eraseZeros (L ++ [a + b + c + 1] ++ R)) with ho
  set x := splitRight L a b (c + 1) with hx'
  set y := splitLeft L a b (c + 1) with hy'
  set P := mergeWord (L ++ [a, b]) c 1 with hP
  set S := splitWord (L ++ [a, b]) c 1 with hS
  have hl : ∀ w, w = x ∨ w = y → wordAct (webAct n) w o =
      some (eraseZeros (L ++ [a, b] ++ [c + 1] ++ R)) := by
    rintro w (rfl | rfl)
    · simpa [hx', ho, add_assoc] using wordAct_splitRight (n := n) L a b (c + 1) R
    · simpa [hy', ho, add_assoc] using wordAct_splitLeft (n := n) L a b (c + 1) R
  have hm : pieceCell k L (.coassoc a b (c + 1)) R ∈ foamCells k n o x y := by
    simpa [ho, hx', hy', add_assoc] using pieceCell_coassoc_mem (k := k) (n := n) L a b (c + 1) R
  have e₁ := thinBlister_insert (k := k) (L ++ [a, b]) c R (by omega) hm (hl x (.inl rfl))
    (hl y (.inr rfl))
  have mcup : whisk k [] x (pieceCell k (L ++ [a, b]) (.cup c 1) R) ∈
      foamCells k n o x (P ++ S ++ x) :=
    whisk_mem _ _ (pieceCell_cup_mem (L ++ [a, b]) c 1 R (by omega)) (hl x (.inl rfl)) (by simp)
      (by simp [hP, hS])
  have mdc : whisk k P (S ++ y) (pieceCell k (L ++ [a, b, c]) (.dot 1 0) R ^ c) *
      whisk k [] y (pieceCell k (L ++ [a, b]) (.cap c 1) R) ∈ foamCells k n o (P ++ S ++ y) y :=
    mul_mem_cells (y := P ++ S ++ y)
      (whisk_mem _ _ (pow_mem_cells (by
        simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b, c]) 1 0 R) c)
        (by rw [wordAct_append, hl y (.inr rfl), hS,
          wordAct_splitWord' (L ++ [a, b]) c 1 R (by simp)]; simp)
        (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_cap_mem (L ++ [a, b]) c 1 R (by omega)) (hl y (.inr rfl))
        (by simp [hP, hS]) (by simp))
  have e₂ := (FoamEq.mul_left mcup ((whisk_coassoc_succ (k := k) (n := n) L a b c R h).whisk P []
    rfl (X := P ++ S ++ x) (Y := P ++ S ++ y) (by simp [hS, hx']) (by simp [hS, hy']))).mul_right
      mdc
  simp only [ho, hP, hS, hx', hy', map_mul, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- **The seam crossing with a thick last label**: through those with thinner last labels, an
exchange of two splits, dots on the thin edge, a cup and a cap. -/
theorem assoc_succ_foamEq (L : List ℕ) (a b c : ℕ) (R : List ℕ) (h : a + b + c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c + 1] ++ R)))
      (splitLeft L a b (c + 1)) (splitRight L a b (c + 1))
      (pieceCell k L (.assoc a b (c + 1)) R)
      (whisk k [] (splitLeft L a b (c + 1)) (pieceCell k (L ++ [a, b]) (.cup c 1) R) *
        whisk k (mergeWord (L ++ [a, b]) c 1) []
          (whisk k [] (splitWord L (a + b) (c + 1))
              (swapUp k L (.split a b) [] (.split c 1) R) *
            whisk k (splitWord L a b) [] (pieceCell k L (.coassoc (a + b) c 1) R) *
            (whisk k [] (splitWord L (a + b + c) 1) (pieceCell k L (.assoc a b c) (1 :: R)) *
              whisk k (splitWord (L ++ [a]) b c) [] (pieceCell k L (.assoc a (b + c) 1) R) *
              whisk k [] (splitWord L a (b + c + 1))
                (pieceCell k (L ++ [a]) (.assoc b c 1) R))) *
        whisk k (mergeWord (L ++ [a, b]) c 1)
          (splitWord (L ++ [a, b]) c 1 ++ splitRight L a b (c + 1))
          (pieceCell k (L ++ [a, b, c]) (.dot 1 0) R ^ c) *
        whisk k [] (splitRight L a b (c + 1)) (pieceCell k (L ++ [a, b]) (.cap c 1) R)) := by
  set o := some (eraseZeros (L ++ [a + b + c + 1] ++ R)) with ho
  set x := splitLeft L a b (c + 1) with hx'
  set y := splitRight L a b (c + 1) with hy'
  set P := mergeWord (L ++ [a, b]) c 1 with hP
  set S := splitWord (L ++ [a, b]) c 1 with hS
  have hl : ∀ w, w = x ∨ w = y → wordAct (webAct n) w o =
      some (eraseZeros (L ++ [a, b] ++ [c + 1] ++ R)) := by
    rintro w (rfl | rfl)
    · simpa [hx', ho, add_assoc] using wordAct_splitLeft (n := n) L a b (c + 1) R
    · simpa [hy', ho, add_assoc] using wordAct_splitRight (n := n) L a b (c + 1) R
  have hm : pieceCell k L (.assoc a b (c + 1)) R ∈ foamCells k n o x y := by
    simpa [ho, hx', hy', add_assoc] using pieceCell_assoc_mem (k := k) (n := n) L a b (c + 1) R
  have e₁ := thinBlister_insert (k := k) (L ++ [a, b]) c R (by omega) hm (hl x (.inl rfl))
    (hl y (.inr rfl))
  have mcup : whisk k [] x (pieceCell k (L ++ [a, b]) (.cup c 1) R) ∈
      foamCells k n o x (P ++ S ++ x) :=
    whisk_mem _ _ (pieceCell_cup_mem (L ++ [a, b]) c 1 R (by omega)) (hl x (.inl rfl)) (by simp)
      (by simp [hP, hS])
  have mdc : whisk k P (S ++ y) (pieceCell k (L ++ [a, b, c]) (.dot 1 0) R ^ c) *
      whisk k [] y (pieceCell k (L ++ [a, b]) (.cap c 1) R) ∈ foamCells k n o (P ++ S ++ y) y :=
    mul_mem_cells (y := P ++ S ++ y)
      (whisk_mem _ _ (pow_mem_cells (by
        simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b, c]) 1 0 R) c)
        (by rw [wordAct_append, hl y (.inr rfl), hS,
          wordAct_splitWord' (L ++ [a, b]) c 1 R (by simp)]; simp)
        (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_cap_mem (L ++ [a, b]) c 1 R (by omega)) (hl y (.inr rfl))
        (by simp [hP, hS]) (by simp))
  have e₂ := (FoamEq.mul_left mcup ((whisk_assoc_succ (k := k) (n := n) L a b c R h).whisk P []
    rfl (X := P ++ S ++ x) (Y := P ++ S ++ y) (by simp [hS, hx']) (by simp [hS, hy']))).mul_right
      mdc
  simp only [ho, hP, hS, hx', hy', map_mul, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

end FoamCat
