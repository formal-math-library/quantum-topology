/-
Seam crossings of splits of any labels are translatable.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.BasicCells
import Canon.Lemmas.FoamCategories.BulletClosed.PiecesSwaps
import Canon.Lemmas.FoamCategories.BulletClosed.SeamExpansions
import Canon.Lemmas.FoamCategories.BulletClosed.TranslatableMates

/-!
# Seam crossings

The seam crossings of `a`, `b`, `c + 1` are made of those with thinner last labels and an
exchange of two adjacent splits, the front one with an edge of label `1`.

* `FoamCat.translatableCell_splitSeams_one`: the seam crossings of splits of `a`, `b`, `1`.
* `FoamCat.translatableCell_splitSeams`: those of any labels.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The seam crossings of splits of `a`, `b`, `1` as translatable cells. -/
theorem translatableCell_splitSeams_one {A B : List ℕ} {a b : ℕ}
    (h : FitLabels n m (A ++ [a, b, 1] ++ B)) (hab : a + b + 1 ≤ n) :
    TranslatableCell k n m (A ++ [a + b + 1] ++ B) (A ++ [a, b, 1] ++ B) (splitRight A a b 1)
        (splitLeft A a b 1) (pieceCell k A (.coassoc a b 1) B) ∧
      TranslatableCell k n m (A ++ [a + b + 1] ++ B) (A ++ [a, b, 1] ++ B) (splitLeft A a b 1)
        (splitRight A a b 1) (pieceCell k A (.assoc a b 1) B) := by
  have hL : FitLabels n m (A ++ [a, b] ++ 1 :: B) := by simpa using h
  have hT : FitLabels n m (A ++ [a + b + 1] ++ B) := by
    have h' : FitLabels n m (A ++ [a + b, 1] ++ B) := by simpa using hL.merge (by omega)
    exact h'.merge hab
  have el := wordAct_splitLeft (n := n) A a b 1 B
  have er := wordAct_splitRight (n := n) A a b 1 B
  have md := pieceCell_coassoc_mem (k := k) (n := n) A a b 1 B
  have mu := pieceCell_assoc_mem (k := k) (n := n) A a b 1 B
  rw [h.eraseZeros_eq, hT.eraseZeros_eq] at el er
  rw [hT.eraseZeros_eq] at md mu
  obtain ⟨td, tu⟩ := translatable_splitSeams_one (k := k) h hab
  exact ⟨⟨hT, er, el, md, td⟩, ⟨hT, el, er, mu, tu⟩⟩

/-- **The seam crossings of splits of any labels.** -/
theorem translatableCell_splitSeams
    {c : ℕ} : ∀ {A B : List ℕ} {a b : ℕ}, FitLabels n m (A ++ [a, b, c] ++ B) →
      a + b + c ≤ n →
      TranslatableCell k n m (A ++ [a + b + c] ++ B) (A ++ [a, b, c] ++ B) (splitRight A a b c)
          (splitLeft A a b c) (pieceCell k A (.coassoc a b c) B) ∧
        TranslatableCell k n m (A ++ [a + b + c] ++ B) (A ++ [a, b, c] ++ B) (splitLeft A a b c)
          (splitRight A a b c) (pieceCell k A (.assoc a b c) B) := by
  induction c with
  | zero => exact fun h _ => absurd (h.1 0 (by simp)).1 (by omega)
  | succ c ih =>
    intro A B a b h hn
    rcases c.eq_zero_or_pos with rfl | hc
    · exact translatableCell_splitSeams_one h hn
    -- the labels
    have h' : FitLabels n m (A ++ [a, b] ++ [c + 1] ++ B) := by simpa using h
    have h4 : FitLabels n m (A ++ [a, b] ++ [c, 1] ++ B) := h'.of_split hc one_pos
    have h4' : FitLabels n m (A ++ [a, b, c, 1] ++ B) := by simpa using h4
    have hab : FitLabels n m (A ++ [a, b] ++ ([c, 1] ++ B)) := by simpa using h4
    have hbc : FitLabels n m (A ++ [a] ++ [b, c] ++ 1 :: B) := by simpa using h4
    have f₁ : FitLabels n m (A ++ [a + b, c, 1] ++ B) := by simpa using hab.merge (by omega)
    have f₂ : FitLabels n m (A ++ [a, b + c, 1] ++ B) := by simpa using hbc.merge (by omega)
    have f₃ : FitLabels n m (A ++ [a] ++ [b, c, 1] ++ B) := by simpa using h4
    have f₄ : FitLabels n m (A ++ [a, b, c] ++ 1 :: B) := by simpa using h4
    have f₅ : FitLabels n m (A ++ [a, b, c] ++ [1] ++ B) := by simpa using h4
    have f₆ : FitLabels n m (A ++ [a + b, c + 1] ++ B) := by
      have e : FitLabels n m (A ++ [a + b] ++ [c, 1] ++ B) := by simpa using f₁
      simpa using e.merge (by omega)
    have f₇ : FitLabels n m (A ++ [a, b + c + 1] ++ B) := by
      have e : FitLabels n m (A ++ [a] ++ [b + c, 1] ++ B) := by simpa using f₂
      simpa using e.merge (by omega)
    have f₈ : FitLabels n m (A ++ [a + b + c, 1] ++ B) := by
      have e : FitLabels n m (A ++ [a + b, c] ++ 1 :: B) := by simpa using f₁
      simpa using e.merge (by omega)
    have hn' : a + b + c + 1 ≤ n := by omega
    have hT : FitLabels n m (A ++ [a + b + c + 1] ++ B) := f₈.merge hn'
    -- the cells
    obtain ⟨co₁, as₁⟩ := translatableCell_splitSeams_one (k := k) f₁ hn'
    obtain ⟨co₂, as₂⟩ := translatableCell_splitSeams_one (k := k) f₂ (by omega)
    obtain ⟨co₃, as₃⟩ := translatableCell_splitSeams_one (k := k) f₃ (by omega)
    obtain ⟨co₄, as₄⟩ := ih f₄ (by omega)
    have ha := (h.1 a (by simp)).1
    have hb := (h.1 b (by simp)).1
    obtain ⟨sd, su⟩ := swapCells (k := k) (n := n) (m := m) (.split a b) (.split c 1) A [] B
      (by simpa [Vertex.input] using f₆) (by simp [Vertex.labels]; omega)
      (by simp [Vertex.labels]; omega) (by simp [Vertex.input]; omega)
      (by simp [Vertex.input]; omega)
    have cup := translatableCell_cup_one (k := k) h4 (by omega)
    have cap := translatableCell_cap (k := k) h4 (by omega)
    have dot := (translatableCell_dot_one (k := k) f₅).pow c
    -- the webs
    have wA := (wordAct_vertex f₆ (by omega)).2
    have wB := (wordAct_vertex f₇ (by omega)).2
    have wD := (wordAct_vertex f₈ (by omega)).2
    have wab := (wordAct_vertex hab (by omega)).2
    have wbc := (wordAct_vertex hbc (by omega)).2
    have wS := (wordAct_vertex h4 (by omega)).2
    have wP := (wordAct_vertex h4 (by omega)).1
    have wx := wordAct_splitRight (n := n) A a b (c + 1) B
    have wy := wordAct_splitLeft (n := n) A a b (c + 1) B
    rw [h.eraseZeros_eq, (show a + b + (c + 1) = a + b + c + 1 by omega), hT.eraseZeros_eq]
      at wx wy
    have ed := coassoc_succ_foamEq (k := k) (n := n) A a b c B hn'
    have eu := assoc_succ_foamEq (k := k) (n := n) A a b c B hn'
    rw [hT.eraseZeros_eq] at ed eu
    simp only [splitPentagonLong] at ed
    simp only [Vertex.edges_eq, Vertex.word_split, List.append_nil] at sd su
    simp only [splitLeft, splitRight, List.append_assoc, List.cons_append, List.nil_append,
      ← add_assoc] at co₁ as₁ co₂ as₂ co₃ as₃ co₄ as₄ sd su cup cap dot ed eu hT ⊢
    simp only [List.append_assoc, List.cons_append, List.nil_append, ← add_assoc]
      at wA wB wD wab wbc wS wP
    simp only [splitLeft, splitRight, List.append_assoc, List.cons_append, List.nil_append,
      ← add_assoc] at wx wy
    have wSy := wordAct_append_of_eq wy wS
    have wSx := wordAct_append_of_eq wx wS
    -- the placements
    have c₁ := co₃.whisk (p := []) hT wB rfl
    have c₂ := co₂.whisk (q := []) hT rfl wbc
    have c₃ := co₄.whisk (p := []) hT wD rfl
    have c₄ := as₁.whisk (q := []) hT rfl wab
    have c₅ := sd.whisk (p := []) hT wA rfl
    have d₁ := su.whisk (p := []) hT wA rfl
    have d₂ := co₁.whisk (q := []) hT rfl wab
    have d₃ := as₄.whisk (p := []) hT wD rfl
    have d₄ := as₂.whisk (q := []) hT rfl wbc
    have d₅ := as₃.whisk (p := []) hT wB rfl
    have x₁ := cup.whisk (p := []) hT wx rfl
    have y₁ := cup.whisk (p := []) hT wy rfl
    have x₃ := dot.whisk hT wSy wP
    have y₃ := dot.whisk hT wSx wP
    have x₄ := cap.whisk (p := []) hT wy rfl
    have y₄ := cap.whisk (p := []) hT wx rfl
    simp only [List.append_assoc, List.nil_append, List.append_nil]
      at c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ d₄ d₅ x₁ y₁ x₃ y₃ x₄ y₄
    have x₂ := ((((c₁.mul c₂).mul c₃).mul c₄).mul c₅).whisk (q := []) hT rfl wP
    have y₂ := ((d₁.mul d₂).mul ((d₃.mul d₄).mul d₅)).whisk (q := []) hT rfl wP
    simp only [List.append_nil] at x₂ y₂
    exact ⟨(((x₁.mul x₂).mul x₃).mul x₄).congr ed, (((y₁.mul y₂).mul y₃).mul y₄).congr eu⟩

end FoamCat
