import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Degrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelZero

/-!
# The pieces of the weight filtration on the open cell

The pieces for levels other than zero vanish where the matrices of all letters are invertible.

## Main results

* `FurtherNotions.WebsterWilliamson.HasRankDegrees.isZero_restriction`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ι : Type*} [Fintype ι] {m : ι → ℕ}

/-- A piece of a level other than zero vanishes where all matrices are invertible. -/
theorem HasRankDegrees.isZero_restriction
    {φ : ∀ t, QuotientStack.Map S (matrixStack (m t) k)} {ε : ι → ℤˣ} {I : ι → ℕ}
    {X : Plus (Charts.WeilSheaf S F R)} (hX : HasRankDegrees φ ε I X) (hI : I ≠ 0)
    {V : OpenPart S} (hV : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ V.1 L →
      ∀ t, IsUnit (matrixStack.points L ((φ t).onPoints x))) (n : ℤ) :
    IsZero ((Charts.restriction F R V).obj ((Plus.homologyFunctor _ n).obj X)) := by
  obtain ⟨O, -, hO⟩ := OpenPart.exists_union (∅ : Set (OpenPart S))
  obtain ⟨e⟩ := nonempty_closedPart_iso_id F R (U := O) (fun L _ _ x hx ↦ by
    obtain ⟨_, h, -⟩ := hO L x hx
    exact h) false
  refine (hX.restriction (U := O) (V := V) (a := m) (fun L _ _ x hx _ t ↦ ?_) (j := n)
    fun h ↦ absurd (funext fun t ↦ ?_) hI).of_iso
      ((Plus.homologyFunctor _ n ⋙ Charts.restriction F R V).mapIso (e.symm.app X))
  · exact (Matrix.rank_of_isUnit _ (hV L x hx t)).trans (Fintype.card_fin _)
  · simpa using h t

end FurtherNotions.WebsterWilliamson
