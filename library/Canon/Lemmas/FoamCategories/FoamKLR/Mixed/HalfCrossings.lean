/-
The crossing of neighbouring colours without its outer merge.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.VertexPastRung

/-!
# The crossing of neighbouring colours without its outer merge

The crossing of `E_i` and `E_{i+1}` is a half crossing of the split of the rung `i` and the rung
`i + 1`, with the merge of the rung `i` slid past.

* `FoamCat.halfUp`, `FoamCat.halfDown`: the half crossings.
* `FoamCat.crossUpFoam_eq_half`, `FoamCat.crossDownFoam_eq_half`: the crossings.
* `FoamCat.vertex_past_halves`: a vertex to the left passes them.
* `FoamCat.squares_past_rung`: the squares pass a rung to their right.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k]

/-- The half crossing from the split of the rung `i` above the rung `i + 1` to below it. -/
noncomputable def halfUp (L : List ℕ) (b c : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k [] (splitWord (L ++ [b + 1]) 1 c) (squareToN k L 1 1 b (c :: R)) *
    placed k (mergeWord (L ++ [1]) b 1) L (.interchange (.split 1 b) [] (.split 1 c)) R []

/-- The half crossing back. -/
noncomputable def halfDown (L : List ℕ) (b c : ℕ) (R : List ℕ) : FoamCell k :=
  placed k (mergeWord (L ++ [1]) b 1) L (.interchangeInv (.split 1 b) [] (.split 1 c)) R [] *
    whisk k [] (splitWord (L ++ [b + 1]) 1 c) (squareToI k L 1 1 b (c :: R))

variable {k} {n : ℕ} {L : List ℕ} {a b c d : ℕ} {R : List ℕ}

/-- The crossing from `E_i E_{i+1}` is a half crossing and the merge of the rung `i` slid past. -/
theorem crossUpFoam_eq_half :
    crossUpFoam k L a b c R = whisk k (mergeWord L a 1) [] (halfUp k (L ++ [a]) b c R) *
      whisk k [] (splitWord (L ++ [a]) 1 b) (vertexPastRung k L (.merge a 1) [] b c R) := by
  simp [crossUpFoam, halfUp, vertexPastRung, placed, Vertex.input, Vertex.output, map_mul,
    whisk_whisk, mul_assoc]

/-- The crossing from `E_{i+1} E_i` is the merge slid back and a half crossing. -/
theorem crossDownFoam_eq_half :
    crossDownFoam k L a b c R =
      whisk k [] (splitWord (L ++ [a]) 1 b) (vertexPastRungBack k L (.merge a 1) [] b c R) *
        whisk k (mergeWord L a 1) [] (halfDown k (L ++ [a]) b c R) := by
  simp [crossDownFoam, halfDown, vertexPastRungBack, placed, Vertex.input, Vertex.output, map_mul,
    whisk_whisk, mul_assoc]

/-- The half crossings with sheets around them. -/
theorem sheeted_halves (L' R' : List ℕ) :
    sheeted k (eraseZeros L') (eraseZeros R') (halfUp k L b c R) =
        halfUp k (L' ++ L) b c (R ++ R') ∧
      sheeted k (eraseZeros L') (eraseZeros R') (halfDown k L b c R) =
        halfDown k (L' ++ L) b c (R ++ R') := by
  constructor <;>
    simp only [halfUp, halfDown, placed, map_mul, sheeted_whisk, sheeted_pieceCell',
      sheeted_squareToN, sheeted_squareToI, map_shift_mergeWord, map_shift_splitWord,
      List.map_nil, List.append_assoc, List.cons_append]

/-- The half crossings go between the two orders of the split and the rung. -/
theorem halves_mem (hb : b + 2 ≤ n) :
    halfUp k L b c R ∈ foamCells k n (some (eraseZeros (L ++ [b + 1, c + 1] ++ R)))
        (splitWord L 1 (b + 1) ++ eRung L (b + 1) c 1)
        (eRung (L ++ [1]) b c 1 ++ splitWord L 1 b) ∧
      halfDown k L b c R ∈ foamCells k n (some (eraseZeros (L ++ [b + 1, c + 1] ++ R)))
        (eRung (L ++ [1]) b c 1 ++ splitWord L 1 b)
        (splitWord L 1 (b + 1) ++ eRung L (b + 1) c 1) := by
  have hs : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c)
      (some (eraseZeros (L ++ [b + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [1 + b, 1] ++ c :: R)) := by
    rw [wordAct_splitWord' (L ++ [b + 1]) 1 c R (by simp [Nat.add_comm 1 c])]
    simp [Nat.add_comm 1 b]
  obtain ⟨g₁, g₂⟩ := pieceCell_interchange_mem (k := k) (n := n) L (.split 1 b) [] (.split 1 c) R
    trivial trivial
  have q₁ := whisk_mem (k := k) [] (splitWord (L ++ [b + 1]) 1 c)
    (squareToN_mem (n := n) L 1 1 b (c :: R) (by omega)) hs rfl rfl
  have q₂ := whisk_mem (k := k) [] (splitWord (L ++ [b + 1]) 1 c)
    (squareToI_mem (n := n) L 1 1 b (c :: R) (by omega)) hs rfl rfl
  have p₁ := whisk_mem (k := k) (o := some (eraseZeros (L ++ [b + 1, c + 1] ++ R)))
    (mergeWord (L ++ [1]) b 1) [] g₁
    (by simp [Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]) rfl rfl
  have p₂ := whisk_mem (k := k) (o := some (eraseZeros (L ++ [b + 1, c + 1] ++ R)))
    (mergeWord (L ++ [1]) b 1) [] g₂
    (by simp [Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]) rfl rfl
  simp only [halfUp, halfDown, placed, eRung, squareI, squareN, Vertex.word, Vertex.input,
    Vertex.output, eraseZeros_nil, Nat.add_comm 1 b, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at q₁ q₂ p₁ p₂ ⊢
  exact ⟨mul_mem_cells q₁ p₁, mul_mem_cells p₂ q₂⟩

/-- A vertex to the left passes the half crossings. -/
theorem vertex_past_halves {v : Vertex} (hv : v.WeakFits n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R)))
      (v.word L ++ (splitWord (L ++ v.input) 1 (b + 1) ++ eRung (L ++ v.input) (b + 1) c 1))
      (eRung (L ++ v.output ++ [1]) b c 1 ++ splitWord (L ++ v.output) 1 b ++ v.word L)
      (whisk k (v.word L) [] (halfUp k (L ++ v.input) b c R) *
        (whisk k [] (splitWord (L ++ v.input) 1 b) (vertexPastRung k L v [1] b c R) *
          placed k (eRung (L ++ v.output ++ [1]) b c 1) L (.interchange v [] (.split 1 b))
            ((c + 1) :: R) []))
      (placed k [] L (.interchange v [] (.split 1 (b + 1))) (c :: R)
          (eRung (L ++ v.input) (b + 1) c 1) *
        whisk k (splitWord (L ++ v.output) 1 (b + 1)) []
          (vertexPastRung k L v [] (b + 1) c R) *
        whisk k [] (v.word L) (halfUp k (L ++ v.output) b c R)) ∧
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R)))
      (v.word L ++ (eRung (L ++ v.input ++ [1]) b c 1 ++ splitWord (L ++ v.input) 1 b))
      (splitWord (L ++ v.output) 1 (b + 1) ++ eRung (L ++ v.output) (b + 1) c 1 ++ v.word L)
      (whisk k (v.word L) [] (halfDown k (L ++ v.input) b c R) *
        (placed k [] L (.interchange v [] (.split 1 (b + 1))) (c :: R)
            (eRung (L ++ v.input) (b + 1) c 1) *
          whisk k (splitWord (L ++ v.output) 1 (b + 1)) []
            (vertexPastRung k L v [] (b + 1) c R)))
      (whisk k [] (splitWord (L ++ v.input) 1 b) (vertexPastRung k L v [1] b c R) *
          placed k (eRung (L ++ v.output ++ [1]) b c 1) L (.interchange v [] (.split 1 b))
            ((c + 1) :: R) [] *
        whisk k [] (v.word L) (halfDown k (L ++ v.output) b c R)) := by
  have au : wordAct (webAct n) (v.word []) (some (eraseZeros v.input)) =
      some (eraseZeros v.output) := by simpa using hv.act [] []
  have az₁ : wordAct (webAct n) (eRung [] (b + 1) c 1) (some (eraseZeros [b + 1, c + 1])) =
      some (eraseZeros [b + 2, c]) := by
    simpa using eRung_act (n := n) [] (b + 1) c [] hb
  have az₂ : wordAct (webAct n) (splitWord [] 1 (b + 1)) (some (eraseZeros [b + 2, c])) =
      some (eraseZeros [1, b + 1, c]) := by
    rw [wordAct_splitWord' [] 1 (b + 1) [c] (by simp [Nat.add_comm 1 (b + 1)])]
    simp
  have ay₁ : wordAct (webAct n) (splitWord [] 1 b) (some (eraseZeros [b + 1, c + 1])) =
      some (eraseZeros [1, b, c + 1]) := by
    rw [wordAct_splitWord' [] 1 b [c + 1] (by simp [Nat.add_comm 1 b])]
    simp
  have ay₂ : wordAct (webAct n) (eRung [1] b c 1) (some (eraseZeros [1, b, c + 1])) =
      some (eraseZeros [1, b + 1, c]) := by
    simpa using eRung_act (n := n) [1] b c [] (show b + 1 ≤ n by omega)
  obtain ⟨hH, hH'⟩ := halves_mem (k := k) (n := n) (L := []) (c := c) (R := []) hb
  simp only [List.nil_append, List.append_nil] at hH hH'
  have nat := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    (wordAct_append_of_eq az₁ az₂) (wordAct_append_of_eq ay₁ ay₂) hH
  have nat' := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    (wordAct_append_of_eq ay₁ ay₂) (wordAct_append_of_eq az₁ az₂) hH'
  have ex := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    az₁ az₂
  have ey := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    ay₁ ay₂
  have h₁ := slideWords_word (k := k) (v := .split 1 (b + 1)) hv trivial L [] [] [] [] [c] R rfl rfl
  have h₂ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := b + 1) (d := c) (R := R) hv
    (show b + 1 + 1 ≤ n by omega) [] [] [] []
  have h₃ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := b) (d := c) (R := R) hv
    (show b + 1 ≤ n by omega) [] [] [1] []
  have h₄ := slideWords_word (k := k) (v := .split 1 b) hv trivial L [] [] [] [] [c + 1] R rfl rfl
  have iw : (Vertex.split 1 (b + 1)).word [] = splitWord [] 1 (b + 1) ∧
      (Vertex.split 1 (b + 1)).input = [b + 2] ∧
      (Vertex.split 1 b).word [] = splitWord [] 1 b ∧ (Vertex.split 1 b).input = [b + 1] :=
    ⟨rfl, by simp [Vertex.input]; omega, rfl, by simp [Vertex.input]; omega⟩
  simp only [iw, List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
    eraseZeros_nil] at h₁ h₂ h₃ h₄ ex ey nat nat'
  rw [h₁] at ex
  rw [h₄] at ey
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R)))
    (v.word L) [] (halves_mem (k := k) (L := L ++ v.input) (c := c) (R := R) hb).1
    (by simp) rfl rfl
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R))) []
    (v.word L) (halves_mem (k := k) (L := L ++ v.output) (c := c) (R := R) hb).1
    (by simpa [List.append_assoc] using hv.act L ([b + 1, c + 1] ++ R)) rfl rfl
  have m₁' := whisk_mem (o := some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R)))
    (v.word L) [] (halves_mem (k := k) (L := L ++ v.input) (c := c) (R := R) hb).2
    (by simp) rfl rfl
  have m₂' := whisk_mem (o := some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R))) []
    (v.word L) (halves_mem (k := k) (L := L ++ v.output) (c := c) (R := R) hb).2
    (by simpa [List.append_assoc] using hv.act L ([b + 1, c + 1] ++ R)) rfl rfl
  simp only [← List.length_append, ← eraseZeros_append, List.length_nil, Nat.add_zero,
    List.map_append, Vertex.word_map_shift, map_shift_splitWord, eRung_map_shift,
    (sheeted_halves _ _).1, (sheeted_halves _ _).2, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append] at nat nat' ex ey h₂ h₃ m₁ m₂ m₁' m₂' ⊢
  have o₃ : wordAct (webAct n) (splitWord (L ++ v.input) 1 b)
      (some (eraseZeros (L ++ (v.input ++ (b + 1) :: (c + 1) :: R)))) =
      some (eraseZeros (L ++ (v.input ++ 1 :: b :: (c + 1) :: R))) := by
    rw [wordAct_splitWord' (L ++ v.input) 1 b ((c + 1) :: R) (by simp [Nat.add_comm 1 b])]
    simp
  have x₄ := whisk_mem (o := some (eraseZeros (L ++ (v.input ++ (b + 1) :: (c + 1) :: R))))
    (eRung (L ++ (v.output ++ [1])) b c 1) []
    (pieceCell_interchange_mem (k := k) L v [] (.split 1 b) ((c + 1) :: R) hv trivial).1
    (by simp [Vertex.input, Nat.add_comm 1 b]) rfl rfl
  have x₁ := whisk_mem (o := some (eraseZeros (L ++ (v.input ++ (b + 1) :: (c + 1) :: R))))
    [] (eRung (L ++ v.input) (b + 1) c 1)
    (pieceCell_interchange_mem (k := k) L v [] (.split 1 (b + 1)) (c :: R) hv trivial).1
    (by
      simpa [Vertex.input, Nat.add_comm 1 (b + 1), List.append_assoc] using
        eRung_act (n := n) (L ++ v.input) (b + 1) c R hb) rfl rfl
  have f₃ := h₃.whisk [] (splitWord (L ++ v.input) 1 b) o₃ rfl rfl
  have f₂ := h₂.whisk (o := some (eraseZeros (L ++ (v.input ++ (b + 1) :: (c + 1) :: R))))
    (splitWord (L ++ v.output) 1 (b + 1)) [] rfl rfl rfl
  have iv : (Vertex.split 1 b).word (L ++ v.input) = splitWord (L ++ v.input) 1 b ∧
      (Vertex.split 1 b).word (L ++ v.output) = splitWord (L ++ v.output) 1 b ∧
      (Vertex.split 1 (b + 1)).word (L ++ v.input) = splitWord (L ++ v.input) 1 (b + 1) ∧
      (Vertex.split 1 (b + 1)).word (L ++ v.output) = splitWord (L ++ v.output) 1 (b + 1) :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [placed, iv, List.nil_append, List.append_nil, List.append_assoc,
    eraseZeros_nil] at x₁ x₄ f₂ f₃ ⊢
  exact ⟨((FoamEq.mul_left m₁ (ey.trans (f₃.mul_right x₄))).symm.trans nat).trans
      ((ex.trans (FoamEq.mul_left x₁ f₂)).mul_right m₂),
    ((FoamEq.mul_left m₁' (ex.trans (FoamEq.mul_left x₁ f₂))).symm.trans nat').trans
      ((ey.trans (f₃.mul_right x₄)).mul_right m₂')⟩

/-- The squares pass a rung to their right. -/
theorem squares_past_rung (hb : b + 2 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)))
      (squareI L 1 1 b ++ eRung (L ++ [b + 1, 1]) c d 1)
      (eRung (L ++ [1, b + 1]) c d 1 ++ squareN L 1 1 b)
      (whisk k [] (eRung (L ++ [b + 1, 1]) c d 1) (squareToN k L 1 1 b ((c + 1) :: d :: R)) *
        (whisk k (mergeWord (L ++ [1]) b 1) [] (vertexPastRung k L (.split 1 b) [1] c d R) *
          whisk k [] (splitWord L 1 b) (vertexPastRung k (L ++ [1]) (.merge b 1) [] c d R)))
      (whisk k (splitWord L 1 (b + 1)) [] (vertexPastRung k L (.merge (b + 1) 1) [] c d R) *
          whisk k [] (mergeWord L (b + 1) 1) (vertexPastRung k L (.split 1 (b + 1)) [] c d R) *
        whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (squareToN k L 1 1 b (c :: (d + 1) :: R))) ∧
    FoamEq k n (some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)))
      (squareN L 1 1 b ++ eRung (L ++ [b + 1, 1]) c d 1)
      (eRung (L ++ [1, b + 1]) c d 1 ++ squareI L 1 1 b)
      (whisk k [] (eRung (L ++ [b + 1, 1]) c d 1) (squareToI k L 1 1 b ((c + 1) :: d :: R)) *
        (whisk k (splitWord L 1 (b + 1)) [] (vertexPastRung k L (.merge (b + 1) 1) [] c d R) *
          whisk k [] (mergeWord L (b + 1) 1) (vertexPastRung k L (.split 1 (b + 1)) [] c d R)))
      (whisk k (mergeWord (L ++ [1]) b 1) [] (vertexPastRung k L (.split 1 b) [1] c d R) *
          whisk k [] (splitWord L 1 b) (vertexPastRung k (L ++ [1]) (.merge b 1) [] c d R) *
        whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (squareToI k L 1 1 b (c :: (d + 1) :: R))) := by
  have az : wordAct (webAct n) (eRung [] c d 1) (some (eraseZeros [c, d + 1])) =
      some (eraseZeros [c + 1, d]) := by simpa using eRung_act (n := n) [] c d [] hc
  have i₁ : wordAct (webAct n) (mergeWord [] (b + 1) 1) (some (eraseZeros [b + 1, 1])) =
      some (eraseZeros [b + 2]) := by
    simpa using wordAct_mergeWord' [] (b + 1) 1 [] rfl hb
  have i₂ : wordAct (webAct n) (splitWord [] 1 (b + 1)) (some (eraseZeros [b + 2])) =
      some (eraseZeros [1, b + 1]) := by
    rw [wordAct_splitWord' [] 1 (b + 1) [] (by simp [Nat.add_comm 1 (b + 1)])]
    simp
  have n₁ : wordAct (webAct n) (splitWord [] 1 b) (some (eraseZeros [b + 1, 1])) =
      some (eraseZeros [1, b, 1]) := by
    rw [wordAct_splitWord' [] 1 b [1] (by simp [Nat.add_comm 1 b])]
    simp
  have n₂ : wordAct (webAct n) (mergeWord [1] b 1) (some (eraseZeros [1, b, 1])) =
      some (eraseZeros [1, b + 1]) := by
    simpa using wordAct_mergeWord' [1] b 1 [] rfl (show b + 1 ≤ n by omega)
  have sI : squareI [] 1 1 b = splitWord [] 1 (b + 1) ++ mergeWord [] (b + 1) 1 := by
    simp [squareI, Nat.add_comm 1 b]
  have sI' : squareI L 1 1 b = splitWord L 1 (b + 1) ++ mergeWord L (b + 1) 1 := by
    simp [squareI, Nat.add_comm 1 b]
  have hQ := squareToN_mem (k := k) (n := n) [] 1 1 b [] (by omega)
  have hQ' := squareToI_mem (k := k) (n := n) [] 1 1 b [] (by omega)
  simp only [sI, squareN, List.nil_append, List.append_nil, Nat.add_comm 1 b] at hQ hQ'
  have nat := slideWords_natural_left (k := k) (M := []) (R := eraseZeros R) (eraseZeros L)
    (wordAct_append_of_eq i₁ i₂) (wordAct_append_of_eq n₁ n₂) az hQ
  have nat' := slideWords_natural_left (k := k) (M := []) (R := eraseZeros R) (eraseZeros L)
    (wordAct_append_of_eq n₁ n₂) (wordAct_append_of_eq i₁ i₂) az hQ'
  rw [slideWords_append_left (eraseZeros L) _ _ i₁ i₂,
    slideWords_append_left (eraseZeros L) _ _ n₁ n₂] at nat nat'
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have hm : (Vertex.merge b 1).WeakFits n := show b + 1 ≤ n by omega
  have hm' : (Vertex.merge (b + 1) 1).WeakFits n := hb
  have h₁ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hs' hc
    [] [] [] []
  have h₂ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hm' hc
    [] [] [] []
  have h₃ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hs hc
    [] [1] [] []
  have h₄ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hm hc
    [1] [] [] []
  simp only [Vertex.word, Vertex.input, Vertex.output, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append, eraseZeros_nil, Nat.add_comm 1 b,
    show 1 + (b + 1) = b + 2 by omega] at h₁ h₂ h₃ h₄
  have o₁ : wordAct (webAct n) (mergeWord L (b + 1) 1)
      (some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R))) =
      some (eraseZeros (L ++ [b + 2, c, d + 1] ++ R)) := by
    rw [wordAct_mergeWord' L (b + 1) 1 ([c, d + 1] ++ R) (by simp) hb]
    simp
  have o₂ : wordAct (webAct n) (splitWord L 1 b)
      (some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R))) =
      some (eraseZeros (L ++ [1, b, 1, c, d + 1] ++ R)) := by
    rw [wordAct_splitWord' L 1 b ([1, c, d + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)) := ⟨_, rfl⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ho o₁ o₂
  rw [← ho] at o₁ o₂
  have f₁ := h₁.whisk [] (mergeWord L (b + 1) 1) o₁ rfl rfl
  have f₂ := h₂.whisk (o := o) (splitWord L 1 (b + 1)) [] (by simp [ho]) rfl rfl
  have f₃ := h₃.whisk (o := o) (mergeWord (L ++ [1]) b 1) [] (by simp [ho]) rfl rfl
  have f₄ := h₄.whisk [] (splitWord L 1 b) o₂ rfl rfl
  have m₂ := whisk_mem (o := o) (splitWord L 1 (b + 1)) []
    (vertexPastRung_mem (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hm' hc).1.1
    (by simp [ho, Vertex.input]) rfl rfl
  have m₃ := whisk_mem (o := o) (mergeWord (L ++ [1]) b 1) []
    (vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := c) (d := d) (R := R) hs hc).1.1
    (by simp [ho, Vertex.input, Nat.add_comm 1 b]) rfl rfl
  have v₁ := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hs'
    hc).1.1
  have v₄ := (vertexPastRung_mem (k := k) (L := L ++ [1]) (M := []) (c := c) (d := d) (R := R) hm
    hc).1.1
  simp only [Vertex.word, Vertex.input, Vertex.output, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append, show 1 + (b + 1) = b + 2 by omega] at v₁ v₄
  have g₁ := whisk_mem [] (mergeWord L (b + 1) 1) (h₁.symm.mem_cells v₁) o₁ rfl rfl
  have g₄ := whisk_mem [] (splitWord L 1 b) (h₄.symm.mem_cells v₄) o₂ rfl rfl
  have q : ∀ {σ : FoamCell k} {x y : List WebStep},
      σ ∈ foamCells k n (some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R))) x y →
      whisk k [] (eRung (L ++ [b + 1, 1]) c d 1) σ ∈ foamCells k n o
        (x ++ eRung (L ++ [b + 1, 1]) c d 1) (y ++ eRung (L ++ [b + 1, 1]) c d 1) := fun h =>
    whisk_mem [] _ h (by simpa [ho] using eRung_act (n := n) (L ++ [b + 1, 1]) c d R hc) rfl rfl
  have r : ∀ {σ : FoamCell k} {x y : List WebStep},
      σ ∈ foamCells k n (some (eraseZeros (L ++ [b + 1, 1] ++ c :: (d + 1) :: R))) x y →
      whisk k (eRung (L ++ [1, b + 1]) c d 1) [] σ ∈ foamCells k n o
        (eRung (L ++ [1, b + 1]) c d 1 ++ x) (eRung (L ++ [1, b + 1]) c d 1 ++ y) := fun h =>
    whisk_mem (eRung (L ++ [1, b + 1]) c d 1) [] h (by simp [ho]) (by simp) (by simp)
  have hN := squareToN_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  have hI := squareToI_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  have hN' := squareToN_mem (k := k) (n := n) L 1 1 b (c :: (d + 1) :: R) (by omega)
  have hI' := squareToI_mem (k := k) (n := n) L 1 1 b (c :: (d + 1) :: R) (by omega)
  rw [Nat.add_comm 1 b] at hN hI hN' hI'
  have a₁ := q hN
  have a₂ := q hI
  have b₁ := r hN'
  have b₂ := r hI'
  simp only [sI', squareN, List.map_append, List.length_nil, Nat.add_zero, List.nil_append,
    List.append_nil, List.append_assoc] at nat nat' a₁ a₂ b₁ b₂
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    eRung_map_shift, sheeted_squareToN, sheeted_squareToI, Vertex.word, Vertex.input,
    Vertex.output, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    Nat.add_comm 1 b]
    at nat nat' a₁ a₂ b₁ b₂ f₁ f₂ f₃ f₄ g₁ g₄ m₂ m₃ ⊢
  simp only [← ho, sI', squareN, List.append_assoc] at nat nat' ⊢
  have eI := (f₂.mul_right g₁).trans (FoamEq.mul_left m₂ f₁)
  have eN := (f₃.mul_right g₄).trans (FoamEq.mul_left m₃ f₄)
  exact ⟨((FoamEq.mul_left a₁ eN).symm.trans nat).trans (eI.mul_right b₁),
    ((FoamEq.mul_left a₂ eI).symm.trans nat').trans (eN.mul_right b₂)⟩

end FoamCat
