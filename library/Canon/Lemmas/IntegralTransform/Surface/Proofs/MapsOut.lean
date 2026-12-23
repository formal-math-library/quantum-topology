import Canon.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.IntegralTransform.Surface.Proofs.OpenGluing

/-!
# Maps out of a homotopy pushout

When a simplicial set receives a weak homotopy equivalence from a pushout along a monomorphism,
the simplicial sets of maps out of it into a Kan complex form a homotopy pullback square: this is
how gluing of spaces becomes a fibre product of mapping objects.

## Main results

* `IntegralTransform.Surface.isHomotopyPullback_pre_desc`
-/

universe u

open CategoryTheory MonoidalCategory Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace IntegralTransform.Surface

variable {A B C P D : SSet.{u}} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ P} {l : C ⟶ P}

/-- **Maps out of a homotopy pushout** along a monomorphism, into a Kan complex, form a homotopy
pullback square. -/
theorem isHomotopyPullback_pre_desc [Mono i] (sq : IsPushout i j k l) (q : P ⟶ D)
    (hq : HigherCat.IsWeakEquivalence q) {a : B ⟶ D} {b : C ⟶ D} (ha : k ≫ q = a)
    (hb : l ≫ q = b) (W : SSet.{u}) [SSet.KanComplex W] :
    IsHomotopyPullback ((MonoidalClosed.pre a).app W) ((MonoidalClosed.pre b).app W)
      ((MonoidalClosed.pre i).app W) ((MonoidalClosed.pre j).app W) := by
  subst ha hb
  have pb := Canon.isPullback_pre_app sq W
  have := HigherCat.fibration_pre_app i W
  have e : ∀ {X : SSet.{u}} (f : X ⟶ P), (MonoidalClosed.pre (f ≫ q)).app W =
      (MonoidalClosed.pre q).app W ≫ (MonoidalClosed.pre f).app W := fun f => by
    rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  have w : (MonoidalClosed.pre (k ≫ q)).app W ≫ (MonoidalClosed.pre i).app W =
      (MonoidalClosed.pre (l ≫ q)).app W ≫ (MonoidalClosed.pre j).app W := by
    rw [e, e, Category.assoc, Category.assoc, pb.w]
  refine IsHomotopyPullback.of_isWeakEquivalence_lift w ?_
  have hlift : hoPullback.lift w = (MonoidalClosed.pre q).app W ≫ hoPullback.lift pb.w := by
    apply hoPullback.hom_ext <;>
      simp only [Category.assoc, hoPullback.lift_fst, hoPullback.lift_snd, hoPullback.lift_path, e]
  exact hlift ▸ (hq.pre_app W).comp (isWeakEquivalence_hoPullback_lift_of_fibration_fst pb)

end IntegralTransform.Surface
