/-
Exchanges of a merge with a thick front edge through those of thinner vertices.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.ThinMergeRetract
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SlidePieces

/-!
# Exchanges of a thick merge in terms of thinner ones

The merge of `a`, `b + 1` is a retract of three thinner vertices, and the foams of the retraction
slide past a distant vertex.  So its exchange with a vertex is that of the three vertices,
between the two foams of the retraction.

* `FoamCat.thinRightDown`, `FoamCat.thinRightUp`: the three exchanges, the merge on the right.
* `FoamCat.thinLeftDown`, `FoamCat.thinLeftUp`: the same, the merge on the left.
* `FoamCat.swap_merge_succ_right`, `FoamCat.swap_merge_succ_left`: the exchanges with a vertex to
  the left and to the right.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A vertex with labels at most `n` fits up to erased edges. -/
theorem Vertex.weakFits_of_le {v : Vertex} (h : v.input.sum ≤ n) : v.WeakFits n := by
  cases v with
  | merge a b => simpa [Vertex.input, Vertex.WeakFits] using h
  | split a b => trivial

/-- Moving the web of a vertex. -/
theorem map_shift_vertexWord (v : Vertex) (L' L : List ℕ) :
    (v.word L).map (WebStep.shift (eraseZeros L').length) = v.word (L' ++ L) := by
  rw [v.map_shift_word (zero_notMem_eraseZeros L')]
  exact v.word_congr (by simp)

/-- Moving the thinner vertices of a thick merge. -/
theorem map_shift_thinMergeWeb (L' L : List ℕ) (a b : ℕ) :
    (thinMergeWeb L a b).map (WebStep.shift (eraseZeros L').length) =
      thinMergeWeb (L' ++ L) a b := by
  simp [thinMergeWeb, mergeLeft, map_shift_mergeWord, map_shift_splitWord]

/-- The retraction of a thick merge between further sheets. -/
theorem sheeted_thinMerge (L' R' L : List ℕ) (a b : ℕ) (R : List ℕ) :
    sheeted k (eraseZeros L') (eraseZeros R') (thinMergeIncl k L a b R) =
        thinMergeIncl k (L' ++ L) a b (R ++ R') ∧
      sheeted k (eraseZeros L') (eraseZeros R') (thinMergeProj k L a b R) =
        thinMergeProj k (L' ++ L) a b (R ++ R') := by
  constructor <;>
    simp [thinMergeIncl, thinMergeProj, sheeted_whisk, sheeted_pieceCell', sheeted_mergeAssoc,
      sheeted_mergeCoassoc, mergeRight, map_shift_mergeWord, map_shift_splitWord]

/-- The vertex `u` passes down the thinner vertices of a thick merge to its right. -/
noncomputable def thinRightDown (k : Type u) [CommRing k] (L : List ℕ) (u : Vertex)
    (M : List ℕ) (a b : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k [] (mergeWord (L ++ u.input ++ M) a b ++ splitWord (L ++ u.input ++ M ++ [a]) b 1)
      (swapDown k L u M (.merge (a + b) 1) R) *
    whisk k (mergeWord (L ++ u.output ++ M) (a + b) 1)
      (splitWord (L ++ u.input ++ M ++ [a]) b 1) (swapDown k L u M (.merge a b) (1 :: R)) *
    whisk k (mergeLeft (L ++ u.output ++ M) a b 1) []
      (swapDown k L u (M ++ [a]) (.split b 1) R)

/-- The vertex `u` passes up the thinner vertices of a thick merge to its right. -/
noncomputable def thinRightUp (k : Type u) [CommRing k] (L : List ℕ) (u : Vertex)
    (M : List ℕ) (a b : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeLeft (L ++ u.output ++ M) a b 1) []
      (swapUp k L u (M ++ [a]) (.split b 1) R) *
    whisk k (mergeWord (L ++ u.output ++ M) (a + b) 1)
      (splitWord (L ++ u.input ++ M ++ [a]) b 1) (swapUp k L u M (.merge a b) (1 :: R)) *
    whisk k [] (mergeWord (L ++ u.input ++ M) a b ++ splitWord (L ++ u.input ++ M ++ [a]) b 1)
      (swapUp k L u M (.merge (a + b) 1) R)

/-- The slide of a vertex past the thinner vertices is the composite of three exchanges. -/
theorem slideWords_thinRight (L : List ℕ) (u : Vertex) (M : List ℕ) (a b : ℕ) (R : List ℕ)
    (hu : u.input.sum ≤ n) (h : a + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)))
      (u.word L ++ thinMergeWeb (L ++ u.input ++ M) a b)
      (thinMergeWeb (L ++ u.output ++ M) a b ++ u.word L)
      (slideWords k n (eraseZeros L) (u.word []) (eraseZeros u.input) (eraseZeros M)
        (eraseZeros R) (thinMergeWeb [] a b) (eraseZeros [a, b + 1]))
      (thinRightDown k L u M a b R) := by
  set o := some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)) with ho
  have hw := Vertex.weakFits_of_le hu
  have hab : (Vertex.merge a b).WeakFits n := show a + b ≤ n by omega
  have habc : (Vertex.merge (a + b) 1).WeakFits n := show a + b + 1 ≤ n from h
  have au : wordAct (webAct n) (u.word []) (some (eraseZeros u.input)) =
      some (eraseZeros u.output) := by
    simpa using hw.act [] []
  have a₁ : wordAct (webAct n) (splitWord [a] b 1) (some (eraseZeros [a, b + 1])) =
      some (eraseZeros [a, b, 1]) := by
    simpa using wordAct_splitWord' (n := n) [a] b 1 [] rfl
  have a₂ : wordAct (webAct n) (mergeWord [] a b) (some (eraseZeros [a, b, 1])) =
      some (eraseZeros [a + b, 1]) := by
    simpa using wordAct_mergeWord' (n := n) [] a b [1] rfl (by omega)
  have a₃ : wordAct (webAct n) (mergeWord [] (a + b) 1) (some (eraseZeros [a + b, 1])) =
      some (eraseZeros [a + b + 1]) := by
    simpa using wordAct_mergeWord' (n := n) [] (a + b) 1 [] rfl h
  have e₁ := slideWords_append_right (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) au (wordAct_append_of_eq a₁ a₂) a₃
  have e₂ := slideWords_append_right (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) au a₁ a₂
  have s₃ := slideWords_word (k := k) (n := n) (u := u) (v := .merge (a + b) 1) hw habc
    L [] [] M [] [] R (p := eraseZeros u.input) (q := eraseZeros [a + b, 1]) (by simp)
    (by simp [Vertex.input])
  have s₂ := slideWords_word (k := k) (n := n) (u := u) (v := .merge a b) hw hab
    L [] [] M [] [1] R (p := eraseZeros u.input) (q := eraseZeros [a, b, 1]) (by simp)
    (by simp [Vertex.input])
  have s₁ := slideWords_word (k := k) (n := n) (u := u) (v := .split b 1) hw trivial
    L [] [] M [a] [] R (p := eraseZeros u.input) (q := eraseZeros [a, b + 1]) (by simp)
    (by simp [Vertex.input])
  simp only [Vertex.word_merge, Vertex.word_split, List.nil_append, List.append_nil] at s₁ s₂ s₃
  rw [s₃] at e₁
  rw [s₁, s₂] at e₂
  have m₃ : whisk k [] (mergeWord (L ++ u.input ++ M) a b ++
      splitWord (L ++ u.input ++ M ++ [a]) b 1) (swapDown k L u M (.merge (a + b) 1) R) ∈
      foamCells k n o (u.word L ++ thinMergeWeb (L ++ u.input ++ M) a b)
        (mergeWord (L ++ u.output ++ M) (a + b) 1 ++ (u.word L ++
          (mergeWord (L ++ u.input ++ M) a b ++ splitWord (L ++ u.input ++ M ++ [a]) b 1))) := by
    refine whisk_mem _ _ (swapDown_mem L u M (.merge (a + b) 1) R hu
      (by simpa [Vertex.input] using h)) ?_ (by simp [thinMergeWeb, mergeLeft, Vertex.input])
      (by simp [Vertex.output])
    rw [wordAct_append, ho, wordAct_splitWord' (L ++ u.input ++ M ++ [a]) b 1 R (by simp),
      wordAct_mergeWord' (L ++ u.input ++ M) a b (1 :: R) (by simp) (by omega)]
    simp [Vertex.input]
  have e₂' := e₂.whisk (o := o) (mergeWord (L ++ u.output ++ M) (a + b) 1) []
    (by simp [ho, ← eraseZeros_append]) rfl rfl
  simp only [swapDown, thinRightDown, thinMergeWeb, mergeLeft, ho, List.map_append,
    ← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    map_shift_vertexWord,
    map_mul, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    mul_assoc] at e₁ e₂' m₃ ⊢
  exact e₁.trans (FoamEq.mul_left m₃ e₂')

/-- The three exchanges to the left are invertible foams. -/
theorem thinRight_inverse (L : List ℕ) (u : Vertex) (M : List ℕ) (a b : ℕ) (R : List ℕ)
    (hu : u.input.sum ≤ n) (h : a + b + 1 ≤ n) :
    thinRightUp k L u M a b R ∈
        foamCells k n (some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)))
          (thinMergeWeb (L ++ u.output ++ M) a b ++ u.word L)
          (u.word L ++ thinMergeWeb (L ++ u.input ++ M) a b) ∧
      FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)))
        (u.word L ++ thinMergeWeb (L ++ u.input ++ M) a b)
        (u.word L ++ thinMergeWeb (L ++ u.input ++ M) a b)
        (thinRightDown k L u M a b R * thinRightUp k L u M a b R) 1 := by
  set o := some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)) with ho
  set I := L ++ u.input ++ M with hI
  set O := L ++ u.output ++ M with hO
  have v₁ : (Vertex.merge (a + b) 1).input.sum ≤ n := by simpa [Vertex.input] using h
  have v₂ : (Vertex.merge a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have v₃ : (Vertex.split b 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have w₃ : wordAct (webAct n) (splitWord (I ++ [a]) b 1) o =
      some (eraseZeros (I ++ [a, b, 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (I ++ [a]) b 1 R (by simp [hI])]
    simp
  have w₂ : wordAct (webAct n) (mergeWord I a b ++ splitWord (I ++ [a]) b 1) o =
      some (eraseZeros (I ++ [a + b, 1] ++ R)) := by
    rw [wordAct_append, w₃, wordAct_mergeWord' I a b (1 :: R) (by simp) (by omega)]
    simp
  set X₀ := u.word L ++ thinMergeWeb I a b with hX₀
  set X₁ := mergeWord O (a + b) 1 ++ (u.word L ++ (mergeWord I a b ++ splitWord (I ++ [a]) b 1))
    with hX₁
  set X₂ := mergeLeft O a b 1 ++ (u.word L ++ splitWord (I ++ [a]) b 1) with hX₂
  set X₃ := thinMergeWeb O a b ++ u.word L with hX₃
  have d₁ : whisk k [] (mergeWord I a b ++ splitWord (I ++ [a]) b 1)
      (swapDown k L u M (.merge (a + b) 1) R) ∈ foamCells k n o X₀ X₁ :=
    whisk_mem _ _ (swapDown_mem L u M _ R hu v₁) (w₂.trans (by simp [hI, Vertex.input]))
      (by simp [hX₀, hI, thinMergeWeb, mergeLeft]) (by simp [hX₁, hI, hO, Vertex.output])
  have u₁ : whisk k [] (mergeWord I a b ++ splitWord (I ++ [a]) b 1)
      (swapUp k L u M (.merge (a + b) 1) R) ∈ foamCells k n o X₁ X₀ :=
    whisk_mem _ _ (swapUp_mem L u M _ R hu v₁) (w₂.trans (by simp [hI, Vertex.input]))
      (by simp [hX₁, hI, hO, Vertex.output]) (by simp [hX₀, hI, thinMergeWeb, mergeLeft])
  have d₂ : whisk k (mergeWord O (a + b) 1) (splitWord (I ++ [a]) b 1)
      (swapDown k L u M (.merge a b) (1 :: R)) ∈ foamCells k n o X₁ X₂ :=
    whisk_mem _ _ (swapDown_mem L u M _ (1 :: R) hu v₂) (w₃.trans (by simp [hI, Vertex.input]))
      (by simp [hX₁, hI, Vertex.input]) (by simp [hX₂, hI, hO, mergeLeft, Vertex.output])
  have u₂ : whisk k (mergeWord O (a + b) 1) (splitWord (I ++ [a]) b 1)
      (swapUp k L u M (.merge a b) (1 :: R)) ∈ foamCells k n o X₂ X₁ :=
    whisk_mem _ _ (swapUp_mem L u M _ (1 :: R) hu v₂) (w₃.trans (by simp [hI, Vertex.input]))
      (by simp [hX₂, hI, hO, mergeLeft, Vertex.output]) (by simp [hX₁, hI, Vertex.input])
  have u₃ : whisk k (mergeLeft O a b 1) [] (swapUp k L u (M ++ [a]) (.split b 1) R) ∈
      foamCells k n o X₃ X₂ :=
    whisk_mem _ _ (swapUp_mem L u (M ++ [a]) _ R hu v₃) (by simp [ho, hI, Vertex.input])
      (by simp [hX₃, hO, thinMergeWeb, Vertex.output]) (by simp [hX₂, hI, Vertex.input])
  have i₁ := (swapDown_mul_swapUp (k := k) L u M (.merge (a + b) 1) R hu v₁).whisk (o := o) []
    (mergeWord I a b ++ splitWord (I ++ [a]) b 1) (w₂.trans (by simp [hI, Vertex.input]))
    (X := X₀) (Y := X₀) (by simp [hX₀, hI, thinMergeWeb, mergeLeft])
    (by simp [hX₀, hI, thinMergeWeb, mergeLeft])
  have i₂ := (swapDown_mul_swapUp (k := k) L u M (.merge a b) (1 :: R) hu v₂).whisk (o := o)
    (mergeWord O (a + b) 1) (splitWord (I ++ [a]) b 1) (w₃.trans (by simp [hI, Vertex.input]))
    (X := X₁) (Y := X₁) (by simp [hX₁, hI, Vertex.input]) (by simp [hX₁, hI, Vertex.input])
  have i₃ := (swapDown_mul_swapUp (k := k) L u (M ++ [a]) (.split b 1) R hu v₃).whisk (o := o)
    (mergeLeft O a b 1) [] (by simp [ho, hI, Vertex.input])
    (X := X₂) (Y := X₂) (by simp [hX₂, hI, Vertex.input]) (by simp [hX₂, hI, Vertex.input])
  simp only [map_mul, map_one] at i₁ i₂ i₃
  exact ⟨mul_mem_cells (mul_mem_cells u₃ u₂) u₁, mul_three_inverse d₁ d₂ u₁ u₂ i₁ i₂ i₃⟩

/-- **A thick merge on the right exchanged with a vertex**: through the exchanges of the three
thinner vertices, in both directions. -/
theorem swap_merge_succ_right (L : List ℕ) (u : Vertex) (M : List ℕ) (a b : ℕ) (R : List ℕ)
    (hu : u.input.sum ≤ n) (h : a + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)))
        (u.word L ++ mergeWord (L ++ u.input ++ M) a (b + 1))
        (mergeWord (L ++ u.output ++ M) a (b + 1) ++ u.word L)
        (swapDown k L u M (.merge a (b + 1)) R)
        (whisk k (u.word L) [] (thinMergeIncl k (L ++ u.input ++ M) a b R) *
          thinRightDown k L u M a b R *
          whisk k [] (u.word L) (thinMergeProj k (L ++ u.output ++ M) a b R)) ∧
      FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)))
        (mergeWord (L ++ u.output ++ M) a (b + 1) ++ u.word L)
        (u.word L ++ mergeWord (L ++ u.input ++ M) a (b + 1))
        (swapUp k L u M (.merge a (b + 1)) R)
        (whisk k [] (u.word L) (thinMergeIncl k (L ++ u.output ++ M) a b R) *
          thinRightUp k L u M a b R *
          whisk k (u.word L) [] (thinMergeProj k (L ++ u.input ++ M) a b R)) := by
  set o := some (eraseZeros (L ++ u.input ++ M ++ [a, b + 1] ++ R)) with ho
  set I := L ++ u.input ++ M with hI
  set O := L ++ u.output ++ M with hO
  have hw := Vertex.weakFits_of_le hu
  have hv : (Vertex.merge a (b + 1)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hU : wordAct (webAct n) (u.word L) o = some (eraseZeros (O ++ [a, b + 1] ++ R)) := by
    have := Vertex.wordAct_word (n := n) u L (M ++ [a, b + 1] ++ R) hu
    simpa [ho, hO, hI] using this
  obtain ⟨mI, mI'⟩ := thinMerge_mem (k := k) (n := n) I a b R h
  obtain ⟨mO, mO'⟩ := thinMerge_mem (k := k) (n := n) O a b R h
  have mA : whisk k (u.word L) [] (thinMergeIncl k I a b R) ∈ foamCells k n o
      (u.word L ++ mergeWord I a (b + 1)) (u.word L ++ thinMergeWeb I a b) :=
    whisk_mem _ _ mI (by simp [ho, hI]) (by simp) (by simp)
  have mA' : whisk k (u.word L) [] (thinMergeProj k I a b R) ∈ foamCells k n o
      (u.word L ++ thinMergeWeb I a b) (u.word L ++ mergeWord I a (b + 1)) :=
    whisk_mem _ _ mI' (by simp [ho, hI]) (by simp) (by simp)
  have mB : whisk k [] (u.word L) (thinMergeIncl k O a b R) ∈ foamCells k n o
      (mergeWord O a (b + 1) ++ u.word L) (thinMergeWeb O a b ++ u.word L) :=
    whisk_mem _ _ mO hU (by simp) (by simp)
  have mB' : whisk k [] (u.word L) (thinMergeProj k O a b R) ∈ foamCells k n o
      (thinMergeWeb O a b ++ u.word L) (mergeWord O a (b + 1) ++ u.word L) :=
    whisk_mem _ _ mO' hU (by simp) (by simp)
  have iA := (thinMergeIncl_mul_proj (k := k) (n := n) I a b R h).whisk (o := o) (u.word L) []
    (by simp [ho, hI]) (X := u.word L ++ mergeWord I a (b + 1))
    (Y := u.word L ++ mergeWord I a (b + 1)) (by simp) (by simp)
  have iB := (thinMergeIncl_mul_proj (k := k) (n := n) O a b R h).whisk (o := o) [] (u.word L)
    hU (X := mergeWord O a (b + 1) ++ u.word L) (Y := mergeWord O a (b + 1) ++ u.word L)
    (by simp) (by simp)
  have mS : swapDown k L u M (.merge a (b + 1)) R ∈ foamCells k n o
      (u.word L ++ mergeWord I a (b + 1)) (mergeWord O a (b + 1) ++ u.word L) := by
    simpa [ho, hI, hO, Vertex.input, Vertex.output] using swapDown_mem L u M _ R hu hv
  have mR : swapUp k L u M (.merge a (b + 1)) R ∈ foamCells k n o
      (mergeWord O a (b + 1) ++ u.word L) (u.word L ++ mergeWord I a (b + 1)) := by
    simpa [ho, hI, hO, Vertex.input, Vertex.output] using swapUp_mem L u M _ R hu hv
  have iRS : FoamEq k n o (mergeWord O a (b + 1) ++ u.word L) (mergeWord O a (b + 1) ++ u.word L)
      (swapUp k L u M (.merge a (b + 1)) R * swapDown k L u M (.merge a (b + 1)) R) 1 := by
    simpa [ho, hI, hO, Vertex.input, Vertex.output] using
      swapUp_mul_swapDown (k := k) L u M (.merge a (b + 1)) R hu hv
  obtain ⟨mR', iS'⟩ := thinRight_inverse (k := k) L u M a b R hu h
  -- the retraction slides past the vertex
  have au : wordAct (webAct n) (u.word []) (some (eraseZeros u.input)) =
      some (eraseZeros u.output) := by
    simpa using hw.act [] []
  have ax : wordAct (webAct n) (mergeWord [] a (b + 1)) (some (eraseZeros [a, b + 1])) =
      some (eraseZeros [a + b + 1]) := by
    simpa [Nat.add_assoc] using wordAct_mergeWord' (n := n) [] a (b + 1) [] rfl h
  have ay : wordAct (webAct n) (thinMergeWeb [] a b) (some (eraseZeros [a, b + 1])) =
      some (eraseZeros [a + b + 1]) := by
    have a₁ : wordAct (webAct n) (splitWord [a] b 1) (some (eraseZeros [a, b + 1])) =
        some (eraseZeros [a, b, 1]) := by
      simpa using wordAct_splitWord' (n := n) [a] b 1 [] rfl
    rw [thinMergeWeb, List.nil_append, wordAct_append, a₁]
    simpa using wordAct_mergeLeft (n := n) [] a b 1 [] h
  have hσ : thinMergeIncl k [] a b [] ∈ foamCells k n (some (eraseZeros [a, b + 1]))
      (mergeWord [] a (b + 1)) (thinMergeWeb [] a b) := by
    simpa using (thinMerge_mem (k := k) (n := n) [] a b [] h).1
  have nat := slideWords_natural_right (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) au ax ay hσ
  have sX := slideWords_vertexWord (k := k) (n := n) L u M (.merge a (b + 1)) R
  have sY := slideWords_thinRight (k := k) (n := n) L u M a b R hu h
  have mA₂ := mA
  simp only [Vertex.word_merge, show (Vertex.merge a (b + 1)).input = [a, b + 1] from rfl] at sX
  rw [sX] at nat
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord,
    map_shift_thinMergeWeb, map_shift_vertexWord, sheeted_thinMerge, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, hI, ho] at nat sY mA₂
  have key : FoamEq k n o (u.word L ++ mergeWord I a (b + 1)) (thinMergeWeb O a b ++ u.word L)
      (whisk k (u.word L) [] (thinMergeIncl k I a b R) * thinRightDown k L u M a b R)
      (swapDown k L u M (.merge a (b + 1)) R *
        whisk k [] (u.word L) (thinMergeIncl k O a b R)) := by
    simpa [swapDown, hI, hO, ho] using (FoamEq.mul_left mA₂ sY).symm.trans nat
  simp only [map_mul, map_one] at iA iB
  have r := FoamEq.retract_square mS mR mR' mA mA' mB mB' iA iB iRS iS' key
  simpa [hI, hO, ho] using r

/-- The thinner vertices of a thick merge pass down the vertex `v` to their right. -/
noncomputable def thinLeftDown (k : Type u) [CommRing k] (L : List ℕ) (a b : ℕ) (M : List ℕ)
    (v : Vertex) (R : List ℕ) : FoamCell k :=
  whisk k (mergeLeft L a b 1) [] (swapDown k (L ++ [a]) (.split b 1) M v R) *
    whisk k (mergeWord L (a + b) 1) (splitWord (L ++ [a]) b 1)
      (swapDown k L (.merge a b) (1 :: M) v R) *
    whisk k [] (mergeWord L a b ++ splitWord (L ++ [a]) b 1)
      (swapDown k L (.merge (a + b) 1) M v R)

/-- The thinner vertices of a thick merge pass up the vertex `v` to their right. -/
noncomputable def thinLeftUp (k : Type u) [CommRing k] (L : List ℕ) (a b : ℕ) (M : List ℕ)
    (v : Vertex) (R : List ℕ) : FoamCell k :=
  whisk k [] (mergeWord L a b ++ splitWord (L ++ [a]) b 1)
      (swapUp k L (.merge (a + b) 1) M v R) *
    whisk k (mergeWord L (a + b) 1) (splitWord (L ++ [a]) b 1)
      (swapUp k L (.merge a b) (1 :: M) v R) *
    whisk k (mergeLeft L a b 1) [] (swapUp k (L ++ [a]) (.split b 1) M v R)

/-- The slide of the thinner vertices past a vertex is the composite of three exchanges. -/
theorem slideWords_thinLeft (L : List ℕ) (a b : ℕ) (M : List ℕ) (v : Vertex) (R : List ℕ)
    (hv : v.input.sum ≤ n) (h : a + b + 1 ≤ n) :
    slideWords k n (eraseZeros L) (thinMergeWeb [] a b) (eraseZeros [a, b + 1]) (eraseZeros M)
        (eraseZeros R) (v.word []) (eraseZeros v.input) = thinLeftDown k L a b M v R := by
  have hw := Vertex.weakFits_of_le hv
  have hab : (Vertex.merge a b).WeakFits n := show a + b ≤ n by omega
  have habc : (Vertex.merge (a + b) 1).WeakFits n := show a + b + 1 ≤ n from h
  have a₁ : wordAct (webAct n) (splitWord [a] b 1) (some (eraseZeros [a, b + 1])) =
      some (eraseZeros [a, b, 1]) := by
    simpa using wordAct_splitWord' (n := n) [a] b 1 [] rfl
  have a₂ : wordAct (webAct n) (mergeWord [] a b) (some (eraseZeros [a, b, 1])) =
      some (eraseZeros [a + b, 1]) := by
    simpa using wordAct_mergeWord' (n := n) [] a b [1] rfl (by omega)
  have a₃ : wordAct (webAct n) (mergeWord [] (a + b) 1) (some (eraseZeros [a + b, 1])) =
      some (eraseZeros [a + b + 1]) := by
    simpa using wordAct_mergeWord' (n := n) [] (a + b) 1 [] rfl h
  have e₁ := slideWords_append_left (k := k) (n := n) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) (v.word []) (eraseZeros v.input) (wordAct_append_of_eq a₁ a₂) a₃
  have e₂ := slideWords_append_left (k := k) (n := n) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) (v.word []) (eraseZeros v.input) a₁ a₂
  have s₃ := slideWords_word (k := k) (n := n) (u := .merge (a + b) 1) (v := v) habc hw
    L [] [] M [] [] R (p := eraseZeros [a + b, 1]) (q := eraseZeros v.input)
    (by simp [Vertex.input]) (by simp)
  have s₂ := slideWords_word (k := k) (n := n) (u := .merge a b) (v := v) hab hw
    L [] [1] M [] [] R (p := eraseZeros [a, b, 1]) (q := eraseZeros v.input)
    (by simp [Vertex.input]) (by simp)
  have s₁ := slideWords_word (k := k) (n := n) (u := .split b 1) (v := v) trivial hw
    L [a] [] M [] [] R (p := eraseZeros [a, b + 1]) (q := eraseZeros v.input)
    (by simp [Vertex.input]) (by simp)
  simp only [Vertex.word_merge, Vertex.word_split, List.nil_append, List.append_nil,
    List.cons_append] at s₁ s₂ s₃
  rw [s₃, e₂, s₁, s₂] at e₁
  simpa [swapDown, thinLeftDown, thinMergeWeb, mergeLeft, map_shift_mergeWord,
    map_shift_splitWord, map_mul, whisk_whisk, mul_assoc] using e₁

/-- The three exchanges to the right are invertible foams. -/
theorem thinLeft_inverse (L : List ℕ) (a b : ℕ) (M : List ℕ) (v : Vertex) (R : List ℕ)
    (hv : v.input.sum ≤ n) (h : a + b + 1 ≤ n) :
    thinLeftUp k L a b M v R ∈
        foamCells k n (some (eraseZeros (L ++ [a, b + 1] ++ M ++ v.input ++ R)))
          (v.word (L ++ [a + b + 1] ++ M) ++ thinMergeWeb L a b)
          (thinMergeWeb L a b ++ v.word (L ++ [a, b + 1] ++ M)) ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ M ++ v.input ++ R)))
        (thinMergeWeb L a b ++ v.word (L ++ [a, b + 1] ++ M))
        (thinMergeWeb L a b ++ v.word (L ++ [a, b + 1] ++ M))
        (thinLeftDown k L a b M v R * thinLeftUp k L a b M v R) 1 := by
  set o := some (eraseZeros (L ++ [a, b + 1] ++ M ++ v.input ++ R)) with ho
  set S := splitWord (L ++ [a]) b 1 with hS
  set m := mergeWord L (a + b) 1 with hm
  have v₁ : (Vertex.split b 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have v₂ : (Vertex.merge a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have v₃ : (Vertex.merge (a + b) 1).input.sum ≤ n := by simpa [Vertex.input] using h
  have w₁ : wordAct (webAct n) S o = some (eraseZeros (L ++ [a, b, 1] ++ M ++ v.input ++ R)) := by
    rw [ho, hS, wordAct_splitWord' (L ++ [a]) b 1 (M ++ v.input ++ R) (by simp)]
    simp
  have w₂ : wordAct (webAct n) (mergeWord L a b ++ S) o =
      some (eraseZeros (L ++ [a + b, 1] ++ M ++ v.input ++ R)) := by
    rw [wordAct_append, w₁, wordAct_mergeWord' L a b (1 :: (M ++ v.input ++ R)) (by simp)
      (by omega)]
    simp
  set X₀ := thinMergeWeb L a b ++ v.word (L ++ [a, b + 1] ++ M) with hX₀
  set X₁ := mergeLeft L a b 1 ++ (v.word (L ++ [a, b, 1] ++ M) ++ S) with hX₁
  set X₂ := m ++ (v.word (L ++ [a + b, 1] ++ M) ++ (mergeWord L a b ++ S)) with hX₂
  set X₃ := v.word (L ++ [a + b + 1] ++ M) ++ thinMergeWeb L a b with hX₃
  have d₁ : whisk k (mergeLeft L a b 1) [] (swapDown k (L ++ [a]) (.split b 1) M v R) ∈
      foamCells k n o X₀ X₁ :=
    whisk_mem _ _ (swapDown_mem (L ++ [a]) _ M v R v₁ hv) (by simp [ho, Vertex.input])
      (by simp [hX₀, thinMergeWeb, Vertex.input]) (by simp [hX₁, hS, Vertex.output])
  have u₁ : whisk k (mergeLeft L a b 1) [] (swapUp k (L ++ [a]) (.split b 1) M v R) ∈
      foamCells k n o X₁ X₀ :=
    whisk_mem _ _ (swapUp_mem (L ++ [a]) _ M v R v₁ hv) (by simp [ho, Vertex.input])
      (by simp [hX₁, hS, Vertex.output]) (by simp [hX₀, thinMergeWeb, Vertex.input])
  have d₂ : whisk k m S (swapDown k L (.merge a b) (1 :: M) v R) ∈ foamCells k n o X₁ X₂ :=
    whisk_mem _ _ (swapDown_mem L _ (1 :: M) v R v₂ hv) (w₁.trans (by simp [Vertex.input]))
      (by simp [hX₁, hm, mergeLeft, Vertex.input]) (by simp [hX₂, hm, Vertex.output])
  have u₂ : whisk k m S (swapUp k L (.merge a b) (1 :: M) v R) ∈ foamCells k n o X₂ X₁ :=
    whisk_mem _ _ (swapUp_mem L _ (1 :: M) v R v₂ hv) (w₁.trans (by simp [Vertex.input]))
      (by simp [hX₂, hm, Vertex.output]) (by simp [hX₁, hm, mergeLeft, Vertex.input])
  have u₃ : whisk k [] (mergeWord L a b ++ S) (swapUp k L (.merge (a + b) 1) M v R) ∈
      foamCells k n o X₃ X₂ :=
    whisk_mem _ _ (swapUp_mem L _ M v R v₃ hv) (w₂.trans (by simp [Vertex.input]))
      (by simp [hX₃, hS, thinMergeWeb, mergeLeft, Vertex.output])
      (by simp [hX₂, hm, Vertex.input])
  have i₁ := (swapDown_mul_swapUp (k := k) (L ++ [a]) (.split b 1) M v R v₁ hv).whisk (o := o)
    (mergeLeft L a b 1) [] (by simp [ho, Vertex.input]) (X := X₀) (Y := X₀)
    (by simp [hX₀, thinMergeWeb, Vertex.input]) (by simp [hX₀, thinMergeWeb, Vertex.input])
  have i₂ := (swapDown_mul_swapUp (k := k) L (.merge a b) (1 :: M) v R v₂ hv).whisk (o := o)
    m S (w₁.trans (by simp [Vertex.input])) (X := X₁) (Y := X₁)
    (by simp [hX₁, hm, mergeLeft, Vertex.input]) (by simp [hX₁, hm, mergeLeft, Vertex.input])
  have i₃ := (swapDown_mul_swapUp (k := k) L (.merge (a + b) 1) M v R v₃ hv).whisk (o := o)
    [] (mergeWord L a b ++ S) (w₂.trans (by simp [Vertex.input])) (X := X₂) (Y := X₂)
    (by simp [hX₂, hm, Vertex.input]) (by simp [hX₂, hm, Vertex.input])
  simp only [map_mul, map_one] at i₁ i₂ i₃
  exact ⟨mul_mem_cells (mul_mem_cells u₃ u₂) u₁, mul_three_inverse d₁ d₂ u₁ u₂ i₁ i₂ i₃⟩

/-- **A thick merge on the left exchanged with a vertex**: through the exchanges of the three
thinner vertices, in both directions. -/
theorem swap_merge_succ_left (L : List ℕ) (a b : ℕ) (M : List ℕ) (v : Vertex) (R : List ℕ)
    (hv : v.input.sum ≤ n) (h : a + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ M ++ v.input ++ R)))
        (mergeWord L a (b + 1) ++ v.word (L ++ [a, b + 1] ++ M))
        (v.word (L ++ [a + b + 1] ++ M) ++ mergeWord L a (b + 1))
        (swapDown k L (.merge a (b + 1)) M v R)
        (whisk k [] (v.word (L ++ [a, b + 1] ++ M))
            (thinMergeIncl k L a b (M ++ v.output ++ R)) *
          thinLeftDown k L a b M v R *
          whisk k (v.word (L ++ [a + b + 1] ++ M)) []
            (thinMergeProj k L a b (M ++ v.input ++ R))) ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ M ++ v.input ++ R)))
        (v.word (L ++ [a + b + 1] ++ M) ++ mergeWord L a (b + 1))
        (mergeWord L a (b + 1) ++ v.word (L ++ [a, b + 1] ++ M))
        (swapUp k L (.merge a (b + 1)) M v R)
        (whisk k (v.word (L ++ [a + b + 1] ++ M)) []
            (thinMergeIncl k L a b (M ++ v.input ++ R)) *
          thinLeftUp k L a b M v R *
          whisk k [] (v.word (L ++ [a, b + 1] ++ M))
            (thinMergeProj k L a b (M ++ v.output ++ R))) := by
  set o := some (eraseZeros (L ++ [a, b + 1] ++ M ++ v.input ++ R)) with ho
  set V := v.word (L ++ [a, b + 1] ++ M) with hV
  set V' := v.word (L ++ [a + b + 1] ++ M) with hV'
  set x := mergeWord L a (b + 1)
  have hw := Vertex.weakFits_of_le hv
  have hu : (Vertex.merge a (b + 1)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hVa : wordAct (webAct n) V o =
      some (eraseZeros (L ++ [a, b + 1] ++ (M ++ v.output ++ R))) := by
    have := Vertex.wordAct_word (n := n) v (L ++ [a, b + 1] ++ M) R hv
    simpa [ho, hV] using this
  obtain ⟨mI, mI'⟩ := thinMerge_mem (k := k) (n := n) L a b (M ++ v.output ++ R) h
  obtain ⟨mO, mO'⟩ := thinMerge_mem (k := k) (n := n) L a b (M ++ v.input ++ R) h
  have mA : whisk k [] V (thinMergeIncl k L a b (M ++ v.output ++ R)) ∈ foamCells k n o
      (x ++ V) (thinMergeWeb L a b ++ V) :=
    whisk_mem _ _ mI hVa (by simp [x]) (by simp)
  have mA' : whisk k [] V (thinMergeProj k L a b (M ++ v.output ++ R)) ∈ foamCells k n o
      (thinMergeWeb L a b ++ V) (x ++ V) :=
    whisk_mem _ _ mI' hVa (by simp) (by simp [x])
  have mB : whisk k V' [] (thinMergeIncl k L a b (M ++ v.input ++ R)) ∈ foamCells k n o
      (V' ++ x) (V' ++ thinMergeWeb L a b) :=
    whisk_mem _ _ mO (by simp [ho]) (by simp [x]) (by simp)
  have mB' : whisk k V' [] (thinMergeProj k L a b (M ++ v.input ++ R)) ∈ foamCells k n o
      (V' ++ thinMergeWeb L a b) (V' ++ x) :=
    whisk_mem _ _ mO' (by simp [ho]) (by simp) (by simp [x])
  have iA := (thinMergeIncl_mul_proj (k := k) (n := n) L a b (M ++ v.output ++ R) h).whisk
    (o := o) [] V hVa (X := x ++ V) (Y := x ++ V) (by simp [x]) (by simp [x])
  have iB := (thinMergeIncl_mul_proj (k := k) (n := n) L a b (M ++ v.input ++ R) h).whisk
    (o := o) V' [] (by simp [ho]) (X := V' ++ x) (Y := V' ++ x) (by simp [x]) (by simp [x])
  have mS : swapDown k L (.merge a (b + 1)) M v R ∈ foamCells k n o (x ++ V) (V' ++ x) := by
    simpa [ho, hV, hV', x, Vertex.input, Vertex.output, Nat.add_assoc] using
      swapDown_mem L _ M v R hu hv
  have mR : swapUp k L (.merge a (b + 1)) M v R ∈ foamCells k n o (V' ++ x) (x ++ V) := by
    simpa [ho, hV, hV', x, Vertex.input, Vertex.output, Nat.add_assoc] using
      swapUp_mem L _ M v R hu hv
  have iRS : FoamEq k n o (V' ++ x) (V' ++ x)
      (swapUp k L (.merge a (b + 1)) M v R * swapDown k L (.merge a (b + 1)) M v R) 1 := by
    simpa [ho, hV, hV', x, Vertex.input, Vertex.output, Nat.add_assoc] using
      swapUp_mul_swapDown (k := k) L (.merge a (b + 1)) M v R hu hv
  obtain ⟨mR', iS'⟩ := thinLeft_inverse (k := k) L a b M v R hv h
  -- the retraction slides past the vertex
  have av : wordAct (webAct n) (v.word []) (some (eraseZeros v.input)) =
      some (eraseZeros v.output) := by
    simpa using hw.act [] []
  have ax : wordAct (webAct n) (mergeWord [] a (b + 1)) (some (eraseZeros [a, b + 1])) =
      some (eraseZeros [a + b + 1]) := by
    simpa [Nat.add_assoc] using wordAct_mergeWord' (n := n) [] a (b + 1) [] rfl h
  have ay : wordAct (webAct n) (thinMergeWeb [] a b) (some (eraseZeros [a, b + 1])) =
      some (eraseZeros [a + b + 1]) := by
    have a₁ : wordAct (webAct n) (splitWord [a] b 1) (some (eraseZeros [a, b + 1])) =
        some (eraseZeros [a, b, 1]) := by
      simpa using wordAct_splitWord' (n := n) [a] b 1 [] rfl
    rw [thinMergeWeb, List.nil_append, wordAct_append, a₁]
    simpa using wordAct_mergeLeft (n := n) [] a b 1 [] h
  have hσ : thinMergeIncl k [] a b [] ∈ foamCells k n (some (eraseZeros [a, b + 1]))
      (mergeWord [] a (b + 1)) (thinMergeWeb [] a b) := by
    simpa using (thinMerge_mem (k := k) (n := n) [] a b [] h).1
  have nat := slideWords_natural_left (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) ax ay av hσ
  have sX := slideWords_vertexWord (k := k) (n := n) L (.merge a (b + 1)) M v R
  simp only [Vertex.word_merge, show (Vertex.merge a (b + 1)).input = [a, b + 1] from rfl] at sX
  rw [sX, slideWords_thinLeft L a b M v R hv h] at nat
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord,
    map_shift_thinMergeWeb, map_shift_vertexWord, sheeted_thinMerge, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at nat
  have key : FoamEq k n o (x ++ V) (V' ++ thinMergeWeb L a b)
      (whisk k [] V (thinMergeIncl k L a b (M ++ v.output ++ R)) * thinLeftDown k L a b M v R)
      (swapDown k L (.merge a (b + 1)) M v R *
        whisk k V' [] (thinMergeIncl k L a b (M ++ v.input ++ R))) := by
    simpa [swapDown, ho, hV, hV', x] using nat
  simp only [map_mul, map_one] at iA iB
  exact FoamEq.retract_square mS mR mR' mA mA' mB mB' iA iB iRS iS' key

end FoamCat
