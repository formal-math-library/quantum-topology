/-
The basic translatable cells.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.ThinMergeRetract
import Canon.Lemmas.FoamCategories.BulletClosed.ThinSeams
import Canon.Lemmas.FoamCategories.BulletClosed.TranslatableCells

/-!
# Basic translatable cells

* `FoamCat.translatableCell_zip`, `FoamCat.translatableCell_cap`: zips and caps.
* `FoamCat.translatableCell_cup_one`, `FoamCat.translatableCell_dot_one`: pieces with a facet of
  label `1` in front.
* `FoamCat.translatableCell_mergeSeams_one`: the seam crossings of merges of `a`, `b`, `1`.
* `FoamCat.translatableCell_thinMerge`: the retraction of the merge of `a`, `b + 1`.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {A B : List ℕ} {a b : ℕ}

/-- A zip as a translatable cell. -/
theorem translatableCell_zip (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    TranslatableCell k n m (A ++ [a, b] ++ B) (A ++ [a, b] ++ B) []
      (splitWord A a b ++ mergeWord A a b) (pieceCell k A (.zip a b) B) := by
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h hab
  refine ⟨h, rfl, wordAct_append_of_eq w₁ w₂, ?_, translatable_zip h hab⟩
  simpa only [h.eraseZeros_eq] using pieceCell_zip_mem (k := k) A a b B hab

/-- A cap as a translatable cell. -/
theorem translatableCell_cap (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    TranslatableCell k n m (A ++ [a + b] ++ B) (A ++ [a + b] ++ B)
      (mergeWord A a b ++ splitWord A a b) [] (pieceCell k A (.cap a b) B) := by
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h hab
  refine ⟨h.merge hab, wordAct_append_of_eq w₂ w₁, rfl, ?_, translatable_cap h hab⟩
  simpa only [(h.merge hab).eraseZeros_eq] using pieceCell_cap_mem (k := k) A a b B hab

/-- A cup with a front edge of label `1` as a translatable cell. -/
theorem translatableCell_cup_one (h : FitLabels n m (A ++ [a, 1] ++ B)) (ha : a + 1 ≤ n) :
    TranslatableCell k n m (A ++ [a + 1] ++ B) (A ++ [a + 1] ++ B) []
      (mergeWord A a 1 ++ splitWord A a 1) (pieceCell k A (.cup a 1) B) := by
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h ha
  refine ⟨h.merge ha, rfl, wordAct_append_of_eq w₂ w₁, ?_, translatable_cup_one h ha⟩
  simpa only [(h.merge ha).eraseZeros_eq] using pieceCell_cup_mem (k := k) A a 1 B ha

/-- A dot of a facet of label `1` as a translatable cell. -/
theorem translatableCell_dot_one (h : FitLabels n m (A ++ [1] ++ B)) :
    TranslatableCell k n m (A ++ [1] ++ B) (A ++ [1] ++ B) [] [] (pieceCell k A (.dot 1 0) B) :=
  ⟨h, rfl, rfl, by simpa only [h.eraseZeros_eq] using pieceCell_dot_mem (k := k) A 1 0 B,
    translatable_dot_one h⟩

/-- The seam crossings of merges of `a`, `b`, `1` as translatable cells. -/
theorem translatableCell_mergeSeams_one (h : FitLabels n m (A ++ [a, b, 1] ++ B))
    (hab : a + b + 1 ≤ n) :
    TranslatableCell k n m (A ++ [a, b, 1] ++ B) (A ++ [a + b + 1] ++ B) (mergeLeft A a b 1)
        (mergeRight A a b 1) (mergeCoassoc k A a b 1 B) ∧
      TranslatableCell k n m (A ++ [a, b, 1] ++ B) (A ++ [a + b + 1] ++ B) (mergeRight A a b 1)
        (mergeLeft A a b 1) (mergeAssoc k A a b 1 B) := by
  have hL : FitLabels n m (A ++ [a, b] ++ 1 :: B) := by simpa using h
  have hT : FitLabels n m (A ++ [a + b + 1] ++ B) := by
    have h' : FitLabels n m (A ++ [a + b, 1] ++ B) := by simpa using hL.merge (by omega)
    exact h'.merge hab
  have el := wordAct_mergeLeft (n := n) A a b 1 B hab
  have er := wordAct_mergeRight (n := n) A a b 1 B hab
  rw [h.eraseZeros_eq, hT.eraseZeros_eq] at el er
  obtain ⟨td, tu⟩ := translatable_mergeSeams_one (k := k) h hab
  have md := mergeCoassoc_mem (k := k) A a b 1 B hab
  have mu := mergeAssoc_mem (k := k) A a b 1 B hab
  rw [h.eraseZeros_eq] at md mu
  exact ⟨⟨h, el, er, md, td⟩, ⟨h, er, el, mu, tu⟩⟩

/-- The two foams of the retraction of a thick merge onto thinner vertices as translatable
cells. -/
theorem translatableCell_thinMerge (h : FitLabels n m (A ++ [a, b + 1] ++ B)) (hb : 0 < b)
    (hab : a + b + 1 ≤ n) :
    TranslatableCell k n m (A ++ [a, b + 1] ++ B) (A ++ [a + b + 1] ++ B) (mergeWord A a (b + 1))
        (thinMergeWeb A a b) (thinMergeIncl k A a b B) ∧
      TranslatableCell k n m (A ++ [a, b + 1] ++ B) (A ++ [a + b + 1] ++ B) (thinMergeWeb A a b)
        (mergeWord A a (b + 1)) (thinMergeProj k A a b B) := by
  have h₁ : FitLabels n m (A ++ [a] ++ [b + 1] ++ B) := by simpa using h
  have h₂ : FitLabels n m (A ++ [a] ++ [b, 1] ++ B) := h₁.of_split hb Nat.one_pos
  have h₃ : FitLabels n m (A ++ [a, b, 1] ++ B) := by simpa using h₂
  have h₄ : FitLabels n m (A ++ [a, b] ++ [1] ++ B) := by simpa using h₂
  have wm := (wordAct_vertex h (show a + (b + 1) ≤ n by omega)).1
  rw [← add_assoc] at wm
  have ws := (wordAct_vertex h₂ (show b + 1 ≤ n by omega)).2
  obtain ⟨td, tu⟩ := translatableCell_mergeSeams_one (k := k) h₃ hab
  have cup := (translatableCell_cup_one (k := k) h₂ (show b + 1 ≤ n by omega)).whisk
    (p := mergeWord A a (b + 1)) (q := []) (u := A ++ [a + b + 1] ++ B) h₁ rfl (by simpa using wm)
  have cap := (translatableCell_cap (k := k) h₂ (show b + 1 ≤ n by omega)).whisk
    (p := mergeWord A a (b + 1)) (q := []) (u := A ++ [a + b + 1] ++ B) h₁ rfl (by simpa using wm)
  have dot := ((translatableCell_dot_one (k := k) h₄).pow b).whisk (p := mergeRight A a b 1)
    (q := splitWord (A ++ [a]) b 1) (u := A ++ [a + b + 1] ++ B) h₁ (by simpa using ws)
    (by simpa using td.act_cod)
  have sd := td.whisk (p := []) (q := splitWord (A ++ [a]) b 1) (u := A ++ [a + b + 1] ++ B) h
    (by simpa using ws) rfl
  have su := tu.whisk (p := []) (q := splitWord (A ++ [a]) b 1) (u := A ++ [a + b + 1] ++ B) h
    (by simpa using ws) rfl
  simp only [mergeRight, mergeLeft, thinMergeWeb, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at cup cap dot sd su ⊢
  refine ⟨?_, ?_⟩
  · simpa [thinMergeIncl, mergeRight] using cup.mul su
  · simpa [thinMergeProj, mergeRight] using (sd.mul dot).mul cap

end FoamCat
