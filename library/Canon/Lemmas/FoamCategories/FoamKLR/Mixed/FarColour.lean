/-
The crossing of two rungs of distant colours.
-/
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams
import Canon.Lemmas.FoamCategories.FoamCalculus.SlidePairs
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SlidePieces

/-!
# The crossing of two rungs of distant colours

The crossing of `E_i` and `E_j` for `i + 1 < j` is the slide of one rung past the other, so all
foams on the uprights of one rung commute with it.

* `FoamCat.eRung_map_shift`, `FoamCat.eRung_act`: a rung between further labels.
* `FoamCat.crossFarFoam_eq`: the crossing is a slide.
* `FoamCat.crossFarFoam_mul_inv`: its inverse.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A rung on the labels `a`, `b + 1`. -/
theorem eRung_act (L : List ℕ) (a b : ℕ) (R : List ℕ) (ha : a + 1 ≤ n) :
    wordAct (webAct n) (eRung L a b 1) (some (eraseZeros (L ++ [a, b + 1] ++ R))) =
      some (eraseZeros (L ++ [a + 1, b] ++ R)) := by
  rw [eRung]
  refine wordAct_append_of_eq (b := some (eraseZeros (L ++ [a, 1, b] ++ R))) ?_ ?_
  · rw [wordAct_splitWord' (L ++ [a]) 1 b R (by simp [Nat.add_comm 1 b])]
    simp
  · rw [wordAct_mergeWord' L a 1 (b :: R) (by simp) ha]
    simp

/-- A vertex web does not change when further labels are put to its left. -/
theorem Vertex.word_map_shift (v : Vertex) (L A : List ℕ) :
    (v.word A).map (WebStep.shift (eraseZeros L).length) = v.word (L ++ A) := by
  rw [v.map_shift_word (zero_notMem_eraseZeros L)]
  simp [Vertex.word_eq, eraseZeros_append]

/-- A rung does not change when further labels are put to its left. -/
theorem eRung_map_shift (L M : List ℕ) (a b : ℕ) :
    (eRung M a b 1).map (WebStep.shift (eraseZeros L).length) = eRung (L ++ M) a b 1 := by
  have hm := Vertex.word_map_shift (.merge a 1) L M
  have hs := Vertex.word_map_shift (.split 1 b) L (M ++ [a])
  simp only [Vertex.word] at hm hs
  simp [eRung, hm, hs]

variable (L : List ℕ) (a b : ℕ) (K : List ℕ) (c d : ℕ) (R : List ℕ)

/-- The slide of the rung on `a`, `b + 1` past the rung on `c`, `d + 1`. -/
theorem crossFarFoam_eq (ha : a + 1 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
      (eRung L a b 1 ++ eRung (L ++ [a, b + 1] ++ K) c d 1)
      (eRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1)
      (slideWords k n (eraseZeros L) (eRung [] a b 1) (eraseZeros [a, b + 1]) (eraseZeros K)
        (eraseZeros R) (eRung [] c d 1) (eraseZeros [c, d + 1]))
      (crossFarFoam k L a b c d R K) := by
  have hma : (Vertex.merge a 1).WeakFits n := ha
  have hmc : (Vertex.merge c 1).WeakFits n := hc
  have hs : ∀ x : ℕ, (Vertex.split 1 x).WeakFits n := fun _ => trivial
  have key := slideWords_two (k := k) (w₁ := (Vertex.merge a 1).word [])
    (w₂ := (Vertex.split 1 b).word [a]) (z₁ := (Vertex.merge c 1).word [])
    (z₂ := (Vertex.split 1 d).word [c]) (eraseZeros L) (eraseZeros K) (eraseZeros R)
    (p := eraseZeros [a, b + 1]) (p' := eraseZeros [a, 1, b]) (p'' := eraseZeros [a + 1, b])
    (q := eraseZeros [c, d + 1]) (q' := eraseZeros [c, 1, d]) (q'' := eraseZeros [c + 1, d])
    (by simpa [Vertex.input, Vertex.output, Nat.add_comm 1 b] using (hs b).act [a] [])
    (by simpa [Vertex.input, Vertex.output] using hma.act [] [b])
    (by simpa [Vertex.input, Vertex.output, Nat.add_comm 1 d] using (hs d).act [c] [])
    (by simpa [Vertex.input, Vertex.output] using hmc.act [] [d])
  have e₁ := slideWords_word (k := k) (hs b) hmc L [a] [] K [] [d] R rfl rfl
  have e₂ := slideWords_word (k := k) (hs b) (hs d) L [a] [] K [c] [] R rfl rfl
  have e₃ := slideWords_word (k := k) hma hmc L [] [b] K [] [d] R rfl rfl
  have e₄ := slideWords_word (k := k) hma (hs d) L [] [b] K [c] [] R rfl rfl
  simp only [Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 d, List.cons_append, List.nil_append,
    List.append_nil] at key e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃, e₄] at key
  simp only [← List.length_append, ← eraseZeros_append, List.map_append,
    Vertex.word_map_shift] at key
  simp only [eRung, crossFarFoam, placed, Vertex.word, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append] at key ⊢
  exact key

/-- The two crossings of distant colours are inverse. -/
theorem crossFarFoam_mul_inv (ha : a + 1 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
        (eRung L a b 1 ++ eRung (L ++ [a, b + 1] ++ K) c d 1)
        (eRung L a b 1 ++ eRung (L ++ [a, b + 1] ++ K) c d 1)
        (crossFarFoam k L a b c d R K * crossFarInvFoam k L a b c d R K) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
        (eRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1)
        (eRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1)
        (crossFarInvFoam k L a b c d R K * crossFarFoam k L a b c d R K) 1 := by
  have hma : (Vertex.merge a 1).WeakFits n := ha
  have hmc : (Vertex.merge c 1).WeakFits n := hc
  have hs : ∀ x : ℕ, (Vertex.split 1 x).WeakFits n := fun _ => trivial
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)) :=
    ⟨_, rfl⟩
  rw [← ho]
  have sd : wordAct (webAct n) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d) o =
      some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, 1, d] ++ R)) := by
    rw [ho, wordAct_splitWord' _ 1 d R (by simp [Nat.add_comm 1 d])]
    simp
  have sb : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ [a, 1, b] ++ K ++ [c, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [a]) 1 b (K ++ [c, d + 1] ++ R)
      (by simp [Nat.add_comm 1 b])]
    simp
  have sdb : wordAct (webAct n)
      (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ [a, 1, b] ++ K ++ [c, 1, d] ++ R)) := by
    rw [wordAct_append, sb, wordAct_splitWord' _ 1 d R (by simp [Nat.add_comm 1 d])]
    simp
  have g₁ := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) K (.merge c 1)
    (d :: R) (hs b) hmc
  have g₂ := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) (K ++ [c])
    (.split 1 d) R (hs b) (hs d)
  have g₃ := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: K) (.merge c 1)
    (d :: R) hma hmc
  have g₄ := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: K ++ [c])
    (.split 1 d) R hma (hs d)
  have h₁ := pieceCell_interchange_mul (k := k) (n := n) (L ++ [a]) (.split 1 b) K (.merge c 1)
    (d :: R) (hs b) hmc
  have h₂ := pieceCell_interchange_mul (k := k) (n := n) (L ++ [a]) (.split 1 b) (K ++ [c])
    (.split 1 d) R (hs b) (hs d)
  have h₃ := pieceCell_interchange_mul (k := k) (n := n) L (.merge a 1) (b :: K) (.merge c 1)
    (d :: R) hma hmc
  have h₄ := pieceCell_interchange_mul (k := k) (n := n) L (.merge a 1) (b :: K ++ [c])
    (.split 1 d) R hma (hs d)
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_assoc, List.cons_append,
    List.nil_append, Nat.add_comm 1 b, Nat.add_comm 1 d] at g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ sd sb sdb
  have p₁ := whisk_mem (mergeWord L a 1) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d) g₁.1
    (by simpa [List.append_assoc] using sd) rfl rfl
  have q₁ := whisk_mem (mergeWord L a 1) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d) g₁.2
    (by simpa [List.append_assoc] using sd) rfl rfl
  have p₂ := whisk_mem (o := o) (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) [] g₂.1
    (by simp [ho]) rfl rfl
  have q₂ := whisk_mem (o := o) (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) [] g₂.2
    (by simp [ho]) rfl rfl
  have p₃ := whisk_mem []
    (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b) g₃.1
    (by simpa [List.append_assoc] using sdb) rfl rfl
  have q₃ := whisk_mem []
    (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b) g₃.2
    (by simpa [List.append_assoc] using sdb) rfl rfl
  have p₄ := whisk_mem (mergeWord (L ++ [a + 1, b] ++ K) c 1) (splitWord (L ++ [a]) 1 b) g₄.1
    (by simpa [List.append_assoc] using sb) rfl rfl
  have q₄ := whisk_mem (mergeWord (L ++ [a + 1, b] ++ K) c 1) (splitWord (L ++ [a]) 1 b) g₄.2
    (by simpa [List.append_assoc] using sb) rfl rfl
  have i₁ := h₁.1.whisk (mergeWord L a 1) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d)
    (o := o) (by simpa [List.append_assoc] using sd) rfl rfl
  have j₁ := h₁.2.whisk (mergeWord L a 1) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d)
    (o := o) (by simpa [List.append_assoc] using sd) rfl rfl
  have i₂ := h₂.1.whisk (o := o) (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) []
    (by simp [ho]) rfl rfl
  have j₂ := h₂.2.whisk (o := o) (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) []
    (by simp [ho]) rfl rfl
  have i₃ := h₃.1.whisk [] (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b)
    (o := o) (by simpa [List.append_assoc] using sdb) rfl rfl
  have j₃ := h₃.2.whisk [] (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b)
    (o := o) (by simpa [List.append_assoc] using sdb) rfl rfl
  have i₄ := h₄.1.whisk (mergeWord (L ++ [a + 1, b] ++ K) c 1) (splitWord (L ++ [a]) 1 b)
    (o := o) (by simpa [List.append_assoc] using sb) rfl rfl
  have j₄ := h₄.2.whisk (mergeWord (L ++ [a + 1, b] ++ K) c 1) (splitWord (L ++ [a]) 1 b)
    (o := o) (by simpa [List.append_assoc] using sb) rfl rfl
  simp only [eRung, crossFarFoam, crossFarInvFoam, placed, map_mul, map_one, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]
    at p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ ⊢
  constructor
  · have h := FoamEq.mul_nested p₁ q₁ i₁ (FoamEq.mul_nested p₂ q₂ i₂
      (FoamEq.mul_nested p₃ q₃ i₃ i₄))
    simp only [mul_assoc] at h ⊢
    exact h
  · have h := FoamEq.mul_nested q₄ p₄ j₄ (FoamEq.mul_nested q₃ p₃ j₃
      (FoamEq.mul_nested q₂ p₂ j₂ j₁))
    simp only [mul_assoc] at h ⊢
    exact h

/-- A dot on a rung with sheets around it. -/
theorem sheeted_dotFoam (L' R' : List ℕ) :
    sheeted k (eraseZeros L') (eraseZeros R') (dotFoam k L a b R) =
      dotFoam k (L' ++ L) a b (R ++ R') := by
  have hm := Vertex.word_map_shift (.merge a 1) L' L
  have hs := Vertex.word_map_shift (.split 1 b) L' (L ++ [a])
  simp only [Vertex.word] at hm hs
  rw [dotFoam, placed, sheeted_whisk,
    sheeted_pieceCell (zero_notMem_eraseZeros L') (zero_notMem_eraseZeros R'), hm, hs]
  have h : ∀ (A : List ℕ) (π : FoamPiece) (B : List ℕ),
      pieceCell k (eraseZeros L' ++ A) π (B ++ eraseZeros R') =
        pieceCell k (L' ++ A) π (B ++ R') := fun A π B => by
    simp [pieceCell, eraseZeros_append]
  rw [h]
  simp [dotFoam, placed]

/-- A dot on the rung of the smaller colour passes a crossing of distant colours. -/
theorem dotFoam_mul_crossFarFoam (ha : a + 1 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
      (eRung L a b 1 ++ eRung (L ++ [a, b + 1] ++ K) c d 1)
      (eRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1)
      (whisk k [] (eRung (L ++ [a, b + 1] ++ K) c d 1)
          (dotFoam k L a b (K ++ [c + 1, d] ++ R)) * crossFarFoam k L a b c d R K)
      (crossFarFoam k L a b c d R K *
        whisk k (eRung (L ++ [a + 1, b] ++ K) c d 1) []
          (dotFoam k L a b (K ++ [c, d + 1] ++ R))) := by
  have hi := dotFoam_mem (k := k) (n := n) [] a b []
  have nat := slideWords_natural_left (k := k) (M := eraseZeros K) (R := eraseZeros R)
    (eraseZeros L) (eRung_act [] a b [] ha) (eRung_act [] a b [] ha) (eRung_act [] c d [] hc) hi
  have key := crossFarFoam_eq (k := k) L a b K c d R ha hc
  have hst : wordAct (webAct n) (eRung (L ++ [a, b + 1] ++ K) c d 1)
      (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R))) =
      some (eraseZeros (L ++ [a, b + 1] ++ (K ++ [c + 1, d] ++ R))) := by
    simpa [List.append_assoc] using eRung_act (L ++ [a, b + 1] ++ K) c d R hc
  have m₁ := whisk_mem (k := k) [] (eRung (L ++ [a, b + 1] ++ K) c d 1)
    (dotFoam_mem L a b (K ++ [c + 1, d] ++ R)) hst rfl rfl
  have m₂ := whisk_mem (k := k)
    (o := some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
    (eRung (L ++ [a + 1, b] ++ K) c d 1) [] (dotFoam_mem (n := n) L a b (K ++ [c, d + 1] ++ R))
    (by simp) rfl rfl
  simp only [List.nil_append, List.append_nil, ← List.length_append, ← eraseZeros_append,
    eRung_map_shift, sheeted_dotFoam, List.append_assoc] at nat key m₁ m₂ ⊢
  exact ((FoamEq.mul_left m₁ key).symm.trans nat).trans (key.mul_right m₂)

/-- A dot on the rung of the larger colour passes a crossing of distant colours. -/
theorem dotFoam_right_mul_crossFarFoam (ha : a + 1 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)))
      (eRung L a b 1 ++ eRung (L ++ [a, b + 1] ++ K) c d 1)
      (eRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1)
      (whisk k (eRung L a b 1) [] (dotFoam k (L ++ [a, b + 1] ++ K) c d R) *
        crossFarFoam k L a b c d R K)
      (crossFarFoam k L a b c d R K *
        whisk k [] (eRung L a b 1) (dotFoam k (L ++ [a + 1, b] ++ K) c d R)) := by
  have hi := dotFoam_mem (k := k) (n := n) [] c d []
  have nat := slideWords_natural_right (k := k) (M := eraseZeros K) (R := eraseZeros R)
    (eraseZeros L) (eRung_act [] a b [] ha) (eRung_act [] c d [] hc) (eRung_act [] c d [] hc) hi
  have key := crossFarFoam_eq (k := k) L a b K c d R ha hc
  have hst : wordAct (webAct n) (eRung L a b 1)
      (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R))) =
      some (eraseZeros (L ++ [a + 1, b] ++ K ++ [c, d + 1] ++ R)) := by
    simpa [List.append_assoc] using eRung_act L a b (K ++ [c, d + 1] ++ R) ha
  have m₁ := whisk_mem (k := k)
    (o := some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R))) (eRung L a b 1) []
    (dotFoam_mem (n := n) (L ++ [a, b + 1] ++ K) c d R) (by simp) rfl rfl
  have m₂ := whisk_mem (k := k) [] (eRung L a b 1)
    (dotFoam_mem (L ++ [a + 1, b] ++ K) c d R) hst rfl rfl
  simp only [List.nil_append, List.append_nil, ← List.length_append, ← eraseZeros_append,
    eRung_map_shift, sheeted_dotFoam, List.append_assoc] at nat key m₁ m₂ ⊢
  exact ((FoamEq.mul_left m₁ key).symm.trans nat).trans (key.mul_right m₂)

end FoamCat
