/-
Categories of endomorphisms of a 1-morphism of the fully dualizable part, read off comparisons.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.FurtherNotions.EndAlgebra.Points

/-!
# Categories of endomorphisms

A linear monoidal category with linear comparisons with the chains of endomorphisms of a
1-morphism of the fully dualizable part is its category of endomorphisms: the points of the algebra
object are given by transposition.

## Main result

* `FurtherNotions.EndAlgebra.isEndCategory_iff`: the comparisons suffice.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace FurtherNotions.EndAlgebra

universe v w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) {B : Type w}
  [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] {a b : (E.part.obj (1 : ℕ)).Obj}
  {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}

/-- **Comparisons make a category of endomorphisms.** -/
theorem isEndCategory_iff : E.IsEndCategory B f ↔
    ∃ c : EndComparisons ((E.part.obj (1 : ℕ)).homSpace a b) f B,
      E.PreservesScalarMultiples c.realize :=
  ⟨fun h => h.2, fun ⟨c, hc⟩ =>
    ⟨fun _ _ adj hL => exists_points (n := 0) (E.isPart.2.1.2.1.2 (1 : ℕ)) c adj hL, c, hc⟩⟩

end FurtherNotions.EndAlgebra
