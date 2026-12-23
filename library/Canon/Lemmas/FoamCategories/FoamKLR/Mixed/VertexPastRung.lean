/-
A vertex slid past a rung to its right.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarColour

/-!
# A vertex slid past a rung to its right

* `FoamCat.vertexPastRung`, `FoamCat.vertexPastRungBack`: the two exchanges, and back.
* `FoamCat.slideWords_vertexRung`: it is a slide.
* `FoamCat.crossFarFoam_eq_vertexPastRung`: a crossing of distant colours as two of them.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k]

/-- The vertex `v` moves from above the rung on `c`, `d + 1`, the labels `M` further right, to
below it. -/
noncomputable def vertexPastRung (L : List ℕ) (v : Vertex) (M : List ℕ) (c d : ℕ) (R : List ℕ) :
    FoamCell k :=
  placed k [] L (.interchange v (eraseZeros M) (.merge c 1)) (d :: R)
      (splitWord (L ++ v.input ++ M ++ [c]) 1 d) *
    placed k (mergeWord (L ++ v.output ++ M) c 1) L
      (.interchange v (eraseZeros (M ++ [c])) (.split 1 d)) R []

/-- The vertex `v` moves from below the rung back to above it. -/
noncomputable def vertexPastRungBack (L : List ℕ) (v : Vertex) (M : List ℕ) (c d : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k (mergeWord (L ++ v.output ++ M) c 1) L
      (.interchangeInv v (eraseZeros (M ++ [c])) (.split 1 d)) R [] *
    placed k [] L (.interchangeInv v (eraseZeros M) (.merge c 1)) (d :: R)
      (splitWord (L ++ v.input ++ M ++ [c]) 1 d)

variable {k} {n : ℕ} {L : List ℕ} {v : Vertex} {M : List ℕ} {c d : ℕ} {R : List ℕ}

/-- The labels below the merge of the rung. -/
theorem wordAct_vertex_rung_base :
    wordAct (webAct n) (splitWord (L ++ v.input ++ M ++ [c]) 1 d)
        (some (eraseZeros (L ++ v.input ++ M ++ [c, d + 1] ++ R))) =
      some (eraseZeros (L ++ v.input ++ M ++ [c, 1, d] ++ R)) := by
  rw [wordAct_splitWord' _ 1 d R (by simp [Nat.add_comm 1 d])]
  simp

/-- The two exchanges are foams, and inverse to each other. -/
theorem vertexPastRung_mem (hv : v.WeakFits n) (hc : c + 1 ≤ n) :
    (vertexPastRung k L v M c d R ∈
        foamCells k n (some (eraseZeros (L ++ v.input ++ M ++ [c, d + 1] ++ R)))
          (v.word L ++ eRung (L ++ v.input ++ M) c d 1)
          (eRung (L ++ v.output ++ M) c d 1 ++ v.word L) ∧
      vertexPastRungBack k L v M c d R ∈
        foamCells k n (some (eraseZeros (L ++ v.input ++ M ++ [c, d + 1] ++ R)))
          (eRung (L ++ v.output ++ M) c d 1 ++ v.word L)
          (v.word L ++ eRung (L ++ v.input ++ M) c d 1)) ∧
      FoamEq k n (some (eraseZeros (L ++ v.input ++ M ++ [c, d + 1] ++ R)))
        (v.word L ++ eRung (L ++ v.input ++ M) c d 1) (v.word L ++ eRung (L ++ v.input ++ M) c d 1)
        (vertexPastRung k L v M c d R * vertexPastRungBack k L v M c d R) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ v.input ++ M ++ [c, d + 1] ++ R)))
        (eRung (L ++ v.output ++ M) c d 1 ++ v.word L)
        (eRung (L ++ v.output ++ M) c d 1 ++ v.word L)
        (vertexPastRungBack k L v M c d R * vertexPastRung k L v M c d R) 1 := by
  have hm : (Vertex.merge c 1).WeakFits n := hc
  have hs : (Vertex.split 1 d).WeakFits n := trivial
  have g₁ := pieceCell_interchange_mem (k := k) (n := n) L v M (.merge c 1) (d :: R) hv hm
  have g₂ := pieceCell_interchange_mem (k := k) (n := n) L v (M ++ [c]) (.split 1 d) R hv hs
  have h₁ := pieceCell_interchange_mul (k := k) (n := n) L v M (.merge c 1) (d :: R) hv hm
  have h₂ := pieceCell_interchange_mul (k := k) (n := n) L v (M ++ [c]) (.split 1 d) R hv hs
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ v.input ++ M ++ [c, d + 1] ++ R)) := ⟨_, rfl⟩
  have s : wordAct (webAct n) (splitWord (L ++ v.input ++ M ++ [c]) 1 d) o =
      some (eraseZeros (L ++ v.input ++ M ++ (Vertex.merge c 1).input ++ d :: R)) := by
    rw [ho, wordAct_vertex_rung_base]
    simp [Vertex.input]
  have t : wordAct (webAct n) [] o =
      some (eraseZeros (L ++ v.input ++ (M ++ [c]) ++ (Vertex.split 1 d).input ++ R)) := by
    simp [ho, Vertex.input, Nat.add_comm 1 d]
  rw [← ho]
  have a₁ := whisk_mem [] (splitWord (L ++ v.input ++ M ++ [c]) 1 d) g₁.1 s rfl rfl
  have b₁ := whisk_mem [] (splitWord (L ++ v.input ++ M ++ [c]) 1 d) g₁.2 s rfl rfl
  have a₂ := whisk_mem (mergeWord (L ++ v.output ++ M) c 1) [] g₂.1 t rfl rfl
  have b₂ := whisk_mem (mergeWord (L ++ v.output ++ M) c 1) [] g₂.2 t rfl rfl
  have i₁ := h₁.1.whisk [] (splitWord (L ++ v.input ++ M ++ [c]) 1 d) s rfl rfl
  have j₁ := h₁.2.whisk [] (splitWord (L ++ v.input ++ M ++ [c]) 1 d) s rfl rfl
  have i₂ := h₂.1.whisk (mergeWord (L ++ v.output ++ M) c 1) [] t rfl rfl
  have j₂ := h₂.2.whisk (mergeWord (L ++ v.output ++ M) c 1) [] t rfl rfl
  simp only [eRung, vertexPastRung, vertexPastRungBack, placed, map_mul, map_one, Vertex.word,
    Vertex.input, Vertex.output, List.append_assoc, List.nil_append,
    List.append_nil] at a₁ b₁ a₂ b₂ i₁ j₁ i₂ j₂ ⊢
  exact ⟨⟨mul_mem_cells a₁ a₂, mul_mem_cells b₂ b₁⟩, FoamEq.mul_nested a₁ b₁ i₁ i₂,
    FoamEq.mul_nested b₂ a₂ j₂ j₁⟩

/-- The slide of a vertex past a rung. -/
theorem slideWords_vertexRung (hv : v.WeakFits n) (hc : c + 1 ≤ n) (A B C D : List ℕ) :
    FoamEq k n
      (some (eraseZeros (L ++ A ++ v.input ++ (B ++ M ++ C) ++ [c, d + 1] ++ (D ++ R))))
      (v.word (L ++ A) ++ eRung (L ++ A ++ v.input ++ (B ++ M ++ C)) c d 1)
      (eRung (L ++ A ++ v.output ++ (B ++ M ++ C)) c d 1 ++ v.word (L ++ A))
      (slideWords k n (eraseZeros L) (v.word A) (eraseZeros (A ++ v.input ++ B)) (eraseZeros M)
        (eraseZeros R) (eRung C c d 1) (eraseZeros (C ++ [c, d + 1] ++ D)))
      (vertexPastRung k (L ++ A) v (B ++ M ++ C) c d (D ++ R)) := by
  have au := hv.act A B
  have hm : (Vertex.merge c 1).WeakFits n := hc
  have hs : (Vertex.split 1 d).WeakFits n := trivial
  have az : wordAct (webAct n) (splitWord (C ++ [c]) 1 d)
      (some (eraseZeros (C ++ [c, d + 1] ++ D))) = some (eraseZeros (C ++ [c, 1, d] ++ D)) := by
    simpa [Vertex.word, Vertex.input, Vertex.output, Nat.add_comm 1 d] using hs.act (C ++ [c]) D
  have az' : wordAct (webAct n) (mergeWord C c 1) (some (eraseZeros (C ++ [c, 1, d] ++ D))) =
      some (eraseZeros (C ++ [c + 1, d] ++ D)) := by
    simpa [Vertex.word, Vertex.input, Vertex.output] using hm.act C (d :: D)
  have e := slideWords_append_right (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) au az az'
  have h₁ := slideWords_word (k := k) hv hm L A B M C (d :: D) R rfl rfl
  have h₂ := slideWords_word (k := k) hv hs L A B M (C ++ [c]) D R rfl rfl
  have iw : (Vertex.merge c 1).word C = mergeWord C c 1 ∧
      (Vertex.split 1 d).word (C ++ [c]) = splitWord (C ++ [c]) 1 d ∧
      (Vertex.merge c 1).input = [c, 1] ∧ (Vertex.split 1 d).input = [d + 1] :=
    ⟨rfl, rfl, rfl, by simp [Vertex.input, Nat.add_comm 1 d]⟩
  simp only [iw, List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  rw [h₁, h₂] at e
  simp only [← List.length_append, ← eraseZeros_append, List.map_append, map_shift_mergeWord,
    map_shift_splitWord, Vertex.word_map_shift] at e
  simpa only [eRung, vertexPastRung, placed, List.append_assoc, List.cons_append, List.nil_append]
    using e

/-- The crossing of distant colours is two vertices slid past the rung. -/
theorem crossFarFoam_eq_vertexPastRung (a b : ℕ) (K : List ℕ) :
    crossFarFoam k L a b c d R K =
      whisk k (mergeWord L a 1) [] (vertexPastRung k (L ++ [a]) (.split 1 b) K c d R) *
        whisk k [] (splitWord (L ++ [a]) 1 b)
          (vertexPastRung k L (.merge a 1) (b :: K) c d R) := by
  simp [crossFarFoam, vertexPastRung, placed, Vertex.input, Vertex.output, map_mul, whisk_whisk,
    mul_assoc, Nat.add_comm 1 b]

end FoamCat
