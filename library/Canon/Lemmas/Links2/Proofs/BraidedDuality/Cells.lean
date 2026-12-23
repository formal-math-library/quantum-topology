import Canon.BraidedDualizability.Invertible.Proofs.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Existence

/-!
# Dualities of braided tensor categories and inverse central algebras

The dualities of the proofs (`Canon.BraidedDuality`) give the evaluation and the coevaluation twice:
over the products of `A` and its dual `D`, and over the factors. Over the factors they are central
algebras between `A` and the braiding reverse of `D`, and the zigzag identities say that these are
inverse to each other. So `D` is a dual of `A` in the sense of the proofs exactly if the official
cells between `A` and the braiding reverse of `D` contain two central algebras that are inverse to
each other.

## Main results

* `Published2.Links.BraidedDuality.exists_braidedDuality_iff`
-/

universe u

open CategoryTheory Canon.Bridge.PrTensorCells BraidedDualizability PrTensor

namespace Published2.Links.BraidedDuality

variable {k : Type u} [Field k]

/-- A duality of the proofs between `A` and `D` exists exactly if there are central algebras from `A`
to the braiding reverse of `D` and back whose composites are equivalent to the regular central
algebras, the identity 1-morphisms. -/
theorem exists_braidedDuality_iff (A D : BrTensCat k) :
    (∃ B : Canon.BraidedDuality (br A), B.dual = br D) ↔
      ∃ (C : CentralAlg A D.bop) (C' : CentralAlg D.bop A) (E : CentralAlg A A)
        (E' : CentralAlg D.bop D.bop),
        Nonempty (CentralAlg.Composite C C' E) ∧
          IsEquivalentOne ⊤ (X := ⟨A, trivial⟩) (Y := ⟨A, trivial⟩) ⟨E, trivial⟩
            ⟨CentralAlg.regular A, trivial⟩ ∧
          Nonempty (CentralAlg.Composite C' C E') ∧
            IsEquivalentOne ⊤ (X := ⟨D.bop, trivial⟩) (Y := ⟨D.bop, trivial⟩) ⟨E', trivial⟩
              ⟨CentralAlg.regular D.bop, trivial⟩ := by
  constructor
  · rintro ⟨⟨X, P, π, Q, ρ, ev, coev, C, C', hev, hcoev, E, c, hE, E', c', hE'⟩, rfl : X = br D⟩
    let eC := (algBackIso (A := A) (B := D.bop) C).symm
    let eC' := (algBackIso (A := D.bop) (B := A) C').symm
    let eE := (algBackIso (A := A) (B := A) E).symm
    let eE' := (algBackIso (A := D.bop) (B := D.bop) E').symm
    refine ⟨algBack C, algBack C', algBack E, algBack E',
      ⟨compositeBack (eE.compositionTarget (eC'.compositionSnd (eC.compositionFst c)))⟩, ?_,
      ⟨compositeBack (eE'.compositionTarget (eC.compositionSnd (eC'.compositionFst c')))⟩, ?_⟩
    · exact (Invertible.isEquivalentOne_iff _ _).2 ((regularIso A).areEquivalent_right
        (eE.areEquivalent_left ⟨hE⟩))
    · exact (Invertible.isEquivalentOne_iff _ _).2 ((regularIso D.bop).areEquivalent_right
        (eE'.areEquivalent_left ⟨hE'⟩))
  · rintro ⟨C, C', E, E', ⟨c⟩, hE, ⟨c'⟩, hE'⟩
    obtain ⟨P, ⟨π⟩⟩ := (br A).exists_product (br D)
    obtain ⟨Q, ⟨ρ⟩⟩ := (br D).exists_product (br A)
    obtain ⟨ev, hev, -⟩ := π.exists_evaluation (alg C)
    obtain ⟨coev, hcoev, -⟩ := ρ.exists_coevaluation (alg C')
    obtain ⟨f⟩ := (regularIso A).symm.areEquivalent_right ((Invertible.isEquivalentOne_iff _ _).1 hE)
    obtain ⟨f'⟩ := (regularIso D.bop).symm.areEquivalent_right ((Invertible.isEquivalentOne_iff _ _).1 hE')
    exact ⟨{
      dual := br D
      evSource := P
      evSourceProduct := π
      coevTarget := Q
      coevTargetProduct := ρ
      ev := ev
      coev := coev
      evFactors := alg C
      coevFactors := alg C'
      evFlip := hev
      coevFlip := hcoev
      zigzagComposite := alg E
      zigzagComposition := algComposition c
      zigzag := f
      zigzagDualComposite := alg E'
      zigzagDualComposition := algComposition c'
      zigzagDual := f' }, rfl⟩

end Published2.Links.BraidedDuality
