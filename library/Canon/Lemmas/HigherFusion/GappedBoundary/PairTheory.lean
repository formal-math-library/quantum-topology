/-
The symmetric monoidal 3-category of pairs of cells of another one.
-/
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# Pairs of cells

For a symmetric monoidal complete 3-fold Segal space `D` the values at `⟨j⟩ ∧ ⟨2⟩` form another one,
that of pairs of cells, with maps to `D` along every morphism from `⟨2⟩` to `⟨1⟩`.

## Main definitions

* `HigherFusion.PairScalars.pairTheory`, `HigherFusion.PairScalars.pairLeg`: pairs and their maps.
-/

open CategoryTheory HigherCat

noncomputable section

namespace HigherFusion.PairScalars

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The values at `⟨j⟩ ∧ ⟨2⟩`. -/
abbrev pairTheory : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  SegalGamma.smashRight.obj (2 : ℕ) ⋙ D

/-- The values at `⟨j⟩ ∧ ⟨2⟩` form a symmetric monoidal complete space. -/
theorem isSymmetricMonoidalComplete_pairTheory (hD : IsSymmetricMonoidalComplete D) :
    IsSymmetricMonoidalComplete (pairTheory D) :=
  ⟨hD.1.smashRight_obj_comp (fun m K => (hD.2 m).2.1 K.unop) 2, fun _ => hD.2 _⟩

/-- The map along a morphism from `⟨2⟩` to `⟨1⟩`. -/
abbrev pairLeg (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) : pairTheory D ⟶ D :=
  Functor.whiskerRight (SegalGamma.smashRight.map g ≫ SegalGamma.smashRightOneIso.hom) D

/-- The map along a morphism at `⟨1⟩`, when smashing with `⟨1⟩` keeps its values. -/
theorem pairLeg_app_one (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
    (hg : ∀ j, (((SegalGamma.smashRight.map g).app (1 : ℕ)).hom.toFun j).val =
      (g.hom.toFun j).val) : (pairLeg D g).app (1 : ℕ) = D.map g :=
  congrArg D.map (SegalGamma.hom_ext fun x => Fin.ext
    ((SegalGamma.smashRightOneIso_hom_app_hom_toFun_val 1 _).trans (hg x)))

/-- The map at `⟨0⟩` is the identity. -/
theorem pairLeg_app_zero (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
    (pairLeg D g).app (0 : ℕ) = 𝟙 _ :=
  (congrArg D.map (SegalGamma.hom_zero_ext _ (𝟙 _))).trans (D.map_id _)

end HigherFusion.PairScalars

end
