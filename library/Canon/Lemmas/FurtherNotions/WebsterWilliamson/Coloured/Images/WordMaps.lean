import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LetterMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Web
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Degrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.CrossingCell

/-!
# The pieces of the weight filtration of a coloured braid word

The matrices of the letters of a coloured braid word are square blocks of the matrices of a web. So
for all levels of the letters there are direct images of constant sheaves with maps between them.
They are the pieces of the weight filtration of the sheaf of the word.

## Main definitions

* `FurtherNotions.WebsterWilliamson.wordPiece k F ℓ O I`: the pieces.
* `FurtherNotions.WebsterWilliamson.wordArrow O c hN t I J`: the maps.

## Main results

* `FurtherNotions.WebsterWilliamson.isLetterFamily_wordArrow`: the maps of the letters commute.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts Soergel Braid.BraidGroup

variable {n : ℕ} (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- Different letters have different edges. -/
theorem injective_letterCorner :
    Function.Injective fun t ↦ (colouredWeb μ w).right (letterCorner μ w t).vertex := by
  intro s t h
  have h₁ : letterMiddle w s = letterMiddle w t := add_right_cancel h
  have h₂ := congrArg Fin.val h₁
  exact Fin.ext (by simp only [letterMiddle] at h₂; lia)

/-- The columns of the matrix of a letter are one strand. -/
theorem letterCorner_edge_col (t : Fin w.length) (i j : Fin _) :
    (colouredWeb μ w).edge ((colouredWeb μ w).right (letterCorner μ w t).vertex)
      ((letterCorner μ w t).col i) =
    (colouredWeb μ w).edge ((colouredWeb μ w).right (letterCorner μ w t).vertex)
      ((letterCorner μ w t).col j) := by
  refine intervals_eq_iff.2 ?_
  rintro c ⟨b, rfl | hb, hc⟩
  · have h : wordColours μ w 0 (letterMiddle w t + 1) =
        Singular.endColours (w.take t) μ ∘ adjSwap n w[t].1 :=
      (congrArg _ (letterMiddle_add_one t)).trans
        ((wordColours_letterStart μ w 0 t.succ).trans (endColours_take_succ μ t))
    have key (i) : InStrand (wordColours μ w 0 (letterMiddle w t + 1)) (lo n w[t].1)
        ((letterCorner μ w t).col i) := by
      rw [h]
      exact (inStrand_iff (Singular.colour_swap_lo _ _) ((Equiv.sum_comp (adjSwap n _) _).trans
        (Singular.sum_endColours μ rfl _)) _).2 ⟨i, rfl⟩
    exact intervals_eq_iff.1 (intervals_eq_of_inStrand (key i) (key j)) c hc
  · obtain rfl := add_right_cancel hb
    exact intervals_eq_iff.1 (((letterCorner μ w t).vertex_eq i i).symm.trans
      ((letterCorner μ w t).vertex_eq i j)) c hc

variable {μ w} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (O : Type) [CommRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

variable (k F ℓ) in
/-- The pieces of the weight filtration of the sheaf of a coloured diagram, over a finite extension
of the `ℓ`-adic integers. -/
def wordPiece (I : Levels μ w) : Plus (WeilSheaf ((colouredWeb μ w).stack k) F O) :=
  (scalarExtension _ F ℤ_[ℓ] O).mapDerivedPlus.obj
    (levelImage k F ℓ (injective_letterCorner μ w) (letterSign w) fun t ↦ I t)

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] (hN : ClosedBaseChange (∑ r, μ r) k F ℓ)

/-- The maps of a letter. -/
def wordArrow (t : Fin w.length) (I J : Levels μ w) :
    wordPiece k F ℓ O I ⟶ wordPiece k F ℓ O J :=
  (scalarExtension _ F ℤ_[ℓ] O).mapDerivedPlus.map
    (letterArrow (injective_letterCorner μ w) _ c (letterCorner_edge_col μ w) hN t _ _)

/-- The maps of the letters commute, if the pieces have the degrees that the ranks of the matrices
determine. -/
theorem isLetterFamily_wordArrow (h : ∀ I : Levels μ w, HasRankDegrees
      (fun t ↦ (letterCorner μ w t).map k) (letterSign w) (fun t ↦ I t) (wordPiece k F ℓ O I)) :
    IsLetterFamily (letterSign w) (fun I t ↦ ((I t : ℕ) : ℤ)) (wordArrow O c hN) := by
  refine isLetterFamily_of_comm (wellFounded_openPart_web _ k) h (fun t I J hIJ ↦ ?_)
    fun t s I J _ ↦ ?_
  · exact (congrArg _ (letterArrow_eq_zero_of_ne _ c _ hN hIJ)).trans (Functor.map_zero _ _ _)
  · have h := congrArg (scalarExtension _ F ℤ_[ℓ] O).mapDerivedPlus.map (sum_letterArrow_comm
      (σ := letterSign w) (injective_letterCorner μ w) c (letterCorner_edge_col μ w) hN t s I J)
    simp only [Functor.map_sum, Functor.map_comp] at h
    exact h

end FurtherNotions.WebsterWilliamson
