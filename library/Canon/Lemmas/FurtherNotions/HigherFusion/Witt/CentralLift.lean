import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaSimplex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreAtObject

/-!
# The centre of a string of Witt equivalences

The linear Gray category of a string of Witt equivalences over `E` determines `E`.

## Main results

* `FurtherNotions.MugerFibre.isEquivalence_lift`: the category `E` is equivalent to the central
  endomorphisms of the linear Gray category.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {n : ℕ} (X : ContextOver.{v₁, u₁, w, u} k E n)

/-- Central endomorphisms are determined at each object. -/
theorem isDeterminedAt (o : Fin (n + 1)) :
    FurtherProofs.Cells.IsDeterminedAt X.1.toGrayCat o where
  isFiniteSemisimple i j x y := ((X.2.2.1 i j).2 x y).2.1
  generates_unit := X.2.1 o
  exists_isCondensate i j := by
    obtain ⟨x⟩ := (X.2.2.1 i j).1
    obtain ⟨-, y, hyx⟩ := X.2.2.2 x
    have hy := ((X.2.2.1 j i).2 y y).1
    obtain ⟨f, g, S, R, h⟩ := exists_condensation_unit hy.isNondegenerateOver_left.isMultifusion hyx
      ((X.2.2.1 j j).2 _ _).2.2 (eq_zero_of_isWittEquivalence hy)
    exact ⟨x, y, 1, fun _ => PUnit.unit, fun _ => f, fun _ => g, fun _ => S, fun _ => R,
      (Fin.sum_univ_one _).trans h⟩

/-- The category `E` is equivalent to the central endomorphisms. -/
theorem isEquivalence_lift : X.1.central.lift.IsEquivalence :=
  let x := X.1.toGrayCat.unit 0
  have h := ((X.2.2.1 0 0).2 x x).1.isNondegenerateOver_left
  (isDeterminedAt X 0).isEquivalence_lift ⟨h.fullyFaithful.1, h.fullyFaithful.2, h.essImage_eq⟩

end FurtherNotions.MugerFibre
