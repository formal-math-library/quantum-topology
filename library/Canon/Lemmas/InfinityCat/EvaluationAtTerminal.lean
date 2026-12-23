import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullSubfamily

/-!
# Evaluation into a terminal infinity-category

When the functor from `U` to a terminal simplicial set preserves small colimits, evaluation at any
object of `U` is an equivalence from the colimit-preserving functors to that simplicial set.

## Main results

* `InfinityCat.isEquivalence_evaluation_of_isTerminal`: that equivalence.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Evaluation at an object is an equivalence from the colimit-preserving functors into a
terminal simplicial set onto it. -/
theorem isEquivalence_evaluation_of_isTerminal {U X : SSet.{u}} (hX : Limits.IsTerminal X)
    (S : U _⦋0⦌) (hc : ∀ f : U ⟶ X, SSet.PreservesSmallColimits.{w} f) :
    IsEquivalence ((cocontinuousFunctors.{w} U X).ι ≫
      lift (SSet.const S) (𝟙 _) ≫ (ihom.ev U).app X) := by
  have : Quasicategory X := ⟨fun _ _ _ _ _ => ⟨hX.from _, hX.hom_ext _ _⟩⟩
  have hI : ∀ {T : SSet.{u}} (f g : T ⟶ (ihom U).obj X), f = g := fun f g =>
    MonoidalClosed.uncurry_injective (hX.hom_ext _ _)
  let q : X ⟶ (cocontinuousFunctors.{w} U X : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry (snd U X))
      (range_le_fullSubcomplex (P := {g | SSet.PreservesSmallColimits.{w}
        (lift (𝟙 U) (SSet.stdSimplex.isTerminalObj₀.from U) ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g))}) _ fun _ => hc _)
  have : IsIso ((cocontinuousFunctors.{w} U X).ι ≫
      lift (SSet.const S) (𝟙 _) ≫ (ihom.ev U).app X) :=
    ⟨⟨q, (cancel_mono (cocontinuousFunctors.{w} U X).ι).1 (hI _ _), hX.hom_ext _ _⟩⟩
  have : Quasicategory (cocontinuousFunctors.{w} U X : SSet.{u}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  exact isEquivalence_of_isIso_map
    (show (cocontinuousFunctors.{w} U X : SSet.{u}) ⟶ X from (cocontinuousFunctors.{w} U X).ι ≫
      lift (SSet.const S) (𝟙 _) ≫ (ihom.ev U).app X)

end InfinityCat
