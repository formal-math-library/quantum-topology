import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.RowExtension

/-!
# Functors that preserve colimits in each variable and their restrictions

Let restriction along `j : X ⟶ A` and along `j' : X' ⟶ A'` be equivalences from the functors to
`E` that preserve small colimits to some class of functors, as for Ind-completions and the right
exact functors.  Then a functor on `A' × A` that preserves small colimits in each variable is
determined by its restriction to `X' × X`, as one sees one variable at a time.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 7.3.1.

## Main results

* `InfinityCat.areNaturallyEquivalent_of_biRestriction`: uniqueness.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

namespace InfinityCat

variable {X X' A A' E : SSet.{u}} [Quasicategory E] {j : X ⟶ A} {j' : X' ⟶ A'}
  {Q : Set (((ihom X).obj E) _⦋0⦌)} {Q' : Set (((ihom X').obj E) _⦋0⦌)}
  {R : (fullSubcomplex _ (cocontinuousMaps.{w} A E) : SSet.{u}) ⟶ fullSubcomplex _ Q}
  {R' : (fullSubcomplex _ (cocontinuousMaps.{w} A' E) : SSet.{u}) ⟶ fullSubcomplex _ Q'}

/-- **Uniqueness.**  Two functors that preserve small colimits in each variable and have naturally
equivalent restrictions along `j' × j` are naturally equivalent. -/
theorem areNaturallyEquivalent_of_biRestriction
    (hR : R ≫ (fullSubcomplex _ Q).ι = (fullSubcomplex _ _).ι ≫ (pre j).app E)
    (hRe : IsEquivalence R)
    (hR' : R' ≫ (fullSubcomplex _ Q').ι = (fullSubcomplex _ _).ι ≫ (pre j').app E)
    (hRe' : IsEquivalence R') {e e' : A' ⊗ A ⟶ E}
    (he : PreservesColimitsInEachVariable.{w} e) (he' : PreservesColimitsInEachVariable.{w} e')
    (h : AreNaturallyEquivalent ((j' ⊗ₘ j) ≫ e) ((j' ⊗ₘ j) ≫ e')) :
    AreNaturallyEquivalent e e' := by
  have hres : AreNaturallyEquivalent ((j' ▷ A) ≫ e) ((j' ▷ A) ≫ e') := by
    refine areNaturallyEquivalent_of_rowRestriction hR hRe (fun x => ?_) (fun x => ?_) ?_
    · rw [diagramVertex_mem_cocontinuousMaps_iff, lift_whiskerRight_assoc, SSet.const_comp]
      exact he.2 _
    · rw [diagramVertex_mem_cocontinuousMaps_iff, lift_whiskerRight_assoc, SSet.const_comp]
      exact he'.2 _
    · rwa [← Category.assoc, ← Category.assoc, ← MonoidalCategory.tensorHom_def']
  have key : AreNaturallyEquivalent ((β_ A A').hom ≫ e) ((β_ A A').hom ≫ e') := by
    refine areNaturallyEquivalent_of_rowRestriction hR' hRe' (fun a => ?_) (fun a => ?_) ?_
    · rw [diagramVertex_mem_cocontinuousMaps_iff, ← Category.assoc, lift_braiding_hom]
      exact he.1 a
    · rw [diagramVertex_mem_cocontinuousMaps_iff, ← Category.assoc, lift_braiding_hom]
      exact he'.1 a
    · simpa only [BraidedCategory.braiding_naturality_right_assoc] using
        hres.comp_left (β_ A X').hom
  simpa only [SymmetricCategory.symmetry_assoc] using key.comp_left (β_ A' A).hom

end InfinityCat
