/-
The data along the first column and the first row of a labelled category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClauseOne
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Goods

/-!
# The chains of a labelled category

* `TubaWenzl.Tower.IsLabelled.hasChain_column`: the data along the first column.
* `TubaWenzl.Tower.IsLabelled.hasChain`: those along the first column and, for the transposed
  parameters, along the first row.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

namespace TubaWenzl.Tower.IsLabelled

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {S : Set YoungDiagram}
  {Y : YoungDiagram → C} {P : Param k} {T : Tower P fun n => End (lpow (Y oneBox) n)}
  {p : ExactPairing (Y oneBox) (Y oneBox)} {γ : k}

/-- **The data along the first column of a labelled category.** -/
theorem hasChain_column (c : T.IsLabelled p γ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (h₃ : (threeRow ∈ S ∧ hookThree ∈ S ∧ YoungDiagram.ofRowLens [3, 1] (by decide) ∈ S) ∨
      (hookThree ∈ S ∧ threeCol ∈ S ∧ YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ S) ∨
      (threeRow ∈ S ∧ hookThree ∈ S ∧ threeCol ∈ S))
    (hHook : ∀ j, colDiagram (j + 2) ∈ S → colHook j ∈ S)
    (hHook' : ∀ j, rowDiagram (j + 2) ∈ S → rowHook j ∈ S) :
    HasChain S P colDiagram colHook := fun N h2N hN h => by
  obtain ⟨C, hs, hs', ho, -⟩ := exists_column_of_goodAt h2N hN hHook (c := c) fun m hm hm' =>
    h.elim (fun h3 => goodAt_of_le_three h₂ h₁₁ h₃ m (hm.trans h3) hm')
      fun h1 => goodAt h₂ h₁₁ h₃ hHook hHook' h1 m hm'
  exact ⟨C, hs, hs', ho⟩

/-- **The data along the first column and along the first row of a labelled category.** -/
theorem hasChain (c : T.IsLabelled p γ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (h₃ : (threeRow ∈ S ∧ hookThree ∈ S ∧ YoungDiagram.ofRowLens [3, 1] (by decide) ∈ S) ∨
      (hookThree ∈ S ∧ threeCol ∈ S ∧ YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ S) ∨
      (threeRow ∈ S ∧ hookThree ∈ S ∧ threeCol ∈ S))
    (hHook : ∀ j, colDiagram (j + 2) ∈ S → colHook j ∈ S)
    (hHook' : ∀ j, rowDiagram (j + 2) ∈ S → rowHook j ∈ S) :
    HasChain S P colDiagram colHook ∧ HasChain S P.transpose rowDiagram rowHook := by
  refine ⟨hasChain_column c h₂ h₁₁ h₃ hHook hHook', fun N h2N hN h => ?_⟩
  obtain ⟨p', T', c'⟩ := c.exists_transpose
  have hmem : ∀ μ ν : YoungDiagram, ν.transpose = μ → μ ∈ S →
      ν ∈ YoungDiagram.transpose ⁻¹' S := fun μ ν e hμ => by
    show ν.transpose ∈ S
    rwa [e]
  have e21 : hookThree.transpose = hookThree := YoungDiagram.ext (by decide)
  refine hasChain_column c' (hmem _ _ twoRow_transpose h₁₁) (hmem _ _ twoCol_transpose h₂) ?_
    hHook' (fun j hj => ?_) N h2N hN h
  · rcases h₃ with ⟨a, b, d⟩ | ⟨b, a, d⟩ | ⟨a, b, a'⟩
    · exact Or.inr (Or.inl ⟨hmem _ _ e21 b,
        hmem _ _ (YoungDiagram.ext (by decide)) a, hmem _ _ (YoungDiagram.ext (by decide)) d⟩)
    · exact Or.inl ⟨hmem _ _ (YoungDiagram.ext (by decide)) a, hmem _ _ e21 b,
        hmem _ _ (YoungDiagram.ext (by decide)) d⟩
    · exact Or.inr (Or.inr ⟨hmem _ _ (YoungDiagram.ext (by decide)) a', hmem _ _ e21 b,
        hmem _ _ (YoungDiagram.ext (by decide)) a⟩)
  · refine hmem _ _ ?_ (hHook j ?_)
    · exact (colHook j).transpose_transpose
    · simpa [rowDiagram] using hj

end TubaWenzl.Tower.IsLabelled
