/-
The braided category of double loops.
-/
import Canon.Lemmas.FurtherNotions.LoopBraiding.Grids

/-!
# Double loops with the interchange as braiding

The category of double loops at an object `x` is the monoidal category of endomorphisms of the
identity of `x`, with the interchange of the compositions along `x` and along its identity as
braiding.

* `HigherFusion.nonempty_loopComparisons_iff_isInterchange`
-/

universe u v w

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- **The braiding of double loops is the interchange.** A braided category is the category of
double loops at the object `x` of a complete fold Segal space exactly when it is the category of
endomorphisms of the identity of `x` under composition and the braiding of any two of them is their
interchange: composed along `x` they can be taken in either order. -/
theorem nonempty_loopComparisons_iff_isInterchange [β : BraidedCategory B]
    (hX : IsCompleteNFoldSegal X) :
    Nonempty (LoopComparisons X x B) ↔
      ∃ c : EndComparisons (X.homSpace x x) (X.idHom x) B, ∀ a b, c.IsInterchange (β_ a b) := by
  refine ⟨fun ⟨d⟩ => ⟨d.toEndComparisons, fun a b => ?_⟩, fun ⟨c, hc⟩ => ?_⟩
  · have := d.isEquivalence
    obtain ⟨t, ht⟩ := (FurtherNotions.LoopBraiding.hasCells (x := x) hX.1
      (fun i => hX.2.2 _) d.realize).exists_isInterchange a b
    exact d.eq_braiding ht ▸ ht
  · obtain ⟨γ, ⟨d, rfl⟩, -⟩ := FurtherNotions.LoopBraiding.existsUnique_loopComparisons hX c
    have e (a b : B) : β.braiding a b = γ.braiding a b := d.eq_braiding (hc a b)
    obtain rfl : γ = β := by
      cases γ
      cases β
      congr
      exact funext fun a => funext fun b => (e a b).symm
    exact ⟨d⟩

end HigherFusion
