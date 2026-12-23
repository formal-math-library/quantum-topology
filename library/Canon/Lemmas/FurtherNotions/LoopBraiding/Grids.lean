/-
The endomorphisms of an identity have exactly one braiding.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.GridBraiding
import Canon.Lemmas.FurtherNotions.LoopBraiding.Exchange
import Canon.Lemmas.FurtherNotions.LoopBraiding.Unique

/-!
# The braiding of double loops

In a complete fold Segal space a monoidal category of endomorphisms of an identity has exactly one
braiding that makes it the category of double loops.

* `FurtherNotions.LoopBraiding.existsUnique_loopComparisons`: there is exactly one braiding.
-/

universe u v w

open CategoryTheory MonoidalCategory HigherCat HigherFusion HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- **The endomorphisms of an identity have exactly one braiding.** -/
theorem FurtherNotions.LoopBraiding.existsUnique_loopComparisons (hX : IsCompleteNFoldSegal X)
    (c : EndComparisons (X.homSpace x x) (X.idHom x) B) :
    ∃! _ : BraidedCategory B, ∃ d : LoopComparisons X x B, d.toEndComparisons = c := by
  obtain ⟨b, ⟨d, hd⟩, h⟩ := existsUnique_braiding hX c
  exact ⟨b, ⟨d.toLoopComparisons hX, hd⟩, fun b' ⟨d', hd'⟩ =>
    h b' ⟨Supplements.toGridComparisons d', hd'⟩⟩
