/-
Averaging natural transformations of module functors to module transformations.
-/
import Canon.Lemmas.TensorCat.Dual.Averaging
import Canon.Lemmas.TensorCat.TCSep.CenterAverage
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Averages of natural transformations of module functors

Let a monoidal category `𝒞` with an averaging datum act on `M` and `N`, and let `ψ` be a
natural transformation between functors `M ⥤ N` that commute with the actions.  Conjugating
`ψ` by the lineators gives a family over `𝒞` whose average commutes with the lineators and is
`ψ` when `ψ` itself does.  Averaging commutes with transformations that commute with the
lineators and with finite sums.

## Main definitions and results

* `FusionFieldTheory.Dualizable.linearAverage`: the average.
* `FusionFieldTheory.Dualizable.linearAverage_lineator`: it commutes with the lineators.
* `FusionFieldTheory.Dualizable.linearAverage_eq_self`: it fixes the transformations that do.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace FusionFieldTheory.Dualizable

universe v u v₁ u₁ v₂ u₂

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
  {M : Type u₁} [Category.{v₁} M] [MonoidalLeftAction 𝒞 M]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction 𝒞 N]
  {F F' G G' : M ⥤ N} [F.LeftLinear 𝒞] [F'.LeftLinear 𝒞] [G.LeftLinear 𝒞] [G'.LeftLinear 𝒞]

variable (𝒞) in
/-- A natural transformation is linear when it commutes with the lineators. -/
def IsLinearTransformation (η : F ⟶ G) : Prop :=
  ∀ (c : 𝒞) (m : M), δₗ F c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δₗ G c m

variable (𝒞) in
/-- The conjugates of a natural transformation by the lineators. -/
@[simps]
def linearFamily (ψ : F ⟶ G) : ActionFamily 𝒞 F G where
  app c m := δₗ F c m ≫ c ⊴ₗ ψ.app m ≫ μₗ G c m
  naturality_left {c c'} g m := by
    rw [δₗ_naturality_left_assoc, ← MonoidalLeftAction.action_exchange_assoc]
    simp only [Category.assoc, μₗ_naturality_left]
  naturality_right c {m m'} h := by
    rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, ψ.naturality,
      MonoidalLeftAction.actionHomRight_comp_assoc]
    simp only [Category.assoc, μₗ_naturality_right]

variable (D : AveragingDatum 𝒞)

/-- The average of a natural transformation over the action. -/
def linearAverage (ψ : F ⟶ G) : F ⟶ G where
  app m := (linearFamily 𝒞 ψ).avg D m
  naturality _ _ h := (linearFamily 𝒞 ψ).avg_naturality D h

variable (F) in
/-- The lineator at a fixed object of the acting category. -/
@[simps]
def lineatorHom (U : 𝒞) :
    MonoidalLeftAction.actionLeft M U ⋙ F ⟶ F ⋙ MonoidalLeftAction.actionLeft N U where
  app m := δₗ F U m
  naturality _ _ h := δₗ_naturality_right F U h

variable (F) in
/-- The inverse of the lineator at a fixed object of the acting category. -/
@[simps]
def lineatorInv (U : 𝒞) :
    F ⋙ MonoidalLeftAction.actionLeft N U ⟶ MonoidalLeftAction.actionLeft M U ⋙ F where
  app m := μₗ F U m
  naturality _ _ h := μₗ_naturality_right F U h

/-- The shifted family is the family moved across the shifting object. -/
theorem linearFamily_shift (ψ : F ⟶ G) (U : 𝒞) :
    (linearFamily 𝒞 ψ).shift U = (((linearFamily 𝒞 ψ).mapFunctor
      (MonoidalLeftAction.actionLeft N U)).precomp (lineatorHom F U)).postcomp
        (lineatorInv G U) := by
  ext d m
  have hF : F.map (αₗ U d m).inv ≫ δₗ F (U ⊗ d) m =
      δₗ F U (d ⊙ₗ m) ≫ U ⊴ₗ δₗ F d m ≫ (αₗ U d (F.obj m)).inv := by
    simp
  have hG : μₗ G (U ⊗ d) m ≫ G.map (αₗ U d m).hom =
      (αₗ U d (G.obj m)).hom ≫ U ⊴ₗ μₗ G d m ≫ μₗ G U (d ⊙ₗ m) := by
    simp [μₗ_associativity]
  change F.map (αₗ U d m).inv ≫ (δₗ F (U ⊗ d) m ≫ (U ⊗ d) ⊴ₗ ψ.app m ≫ μₗ G (U ⊗ d) m) ≫
      G.map (αₗ U d m).hom =
    (δₗ F U (d ⊙ₗ m) ≫ U ⊴ₗ (δₗ F d m ≫ d ⊴ₗ ψ.app m ≫ μₗ G d m)) ≫ μₗ G U (d ⊙ₗ m)
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% hF, hG, MonoidalLeftAction.tensor_actionHomRight]
  simp

/-- The average commutes with the lineator at an object with a dual. -/
theorem linearAverage_lineator (ψ : F ⟶ G) (U U' : 𝒞) [ExactPairing U U'] (m : M)
    (hF : D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 (U ⊙ₗ m) ⋙ F))
    (hFU : D.IsUniversalFor
      (MonoidalLeftAction.actionRight 𝒞 m ⋙ MonoidalLeftAction.actionLeft M U ⋙ F)) :
    δₗ F U m ≫ U ⊴ₗ (linearAverage D ψ).app m =
      (linearAverage D ψ).app (U ⊙ₗ m) ≫ δₗ G U m := by
  have h := (linearFamily 𝒞 ψ).avg_shift D U U' m hF hFU
  rw [linearFamily_shift, ActionFamily.avg_postcomp, ActionFamily.avg_precomp,
    ActionFamily.avg_mapFunctor] at h
  change (δₗ F U m ≫ U ⊴ₗ (linearAverage D ψ).app m) ≫ μₗ G U m =
    (linearAverage D ψ).app (U ⊙ₗ m) at h
  rw [← h, Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]

/-- The average fixes linear transformations. -/
theorem linearAverage_eq_self {η : F ⟶ G} (hη : IsLinearTransformation 𝒞 η) :
    linearAverage D η = η := by
  have h : linearFamily 𝒞 η = ActionFamily.ofNatTrans η := by
    ext c m
    simp [reassoc_of% (hη c m)]
  ext m
  change (linearFamily 𝒞 η).avg D m = _
  rw [h, ActionFamily.avg_ofNatTrans]

/-- Averaging commutes with linear transformations on both sides. -/
theorem linearAverage_comp {a : F' ⟶ F} (ψ : F ⟶ G) {b : G ⟶ G'}
    (ha : IsLinearTransformation 𝒞 a) (hb : IsLinearTransformation 𝒞 b) :
    linearAverage D (a ≫ ψ ≫ b) = a ≫ linearAverage D ψ ≫ b := by
  have hb' : ∀ (c : 𝒞) (m : M), c ⊴ₗ b.app m ≫ μₗ G' c m = μₗ G c m ≫ b.app (c ⊙ₗ m) := by
    intro c m
    rw [← cancel_mono (δₗ G' c m)]
    simp [← hb c m]
  have h : linearFamily 𝒞 (a ≫ ψ ≫ b) = ((linearFamily 𝒞 ψ).precomp a).postcomp b := by
    ext c m
    simp only [linearFamily_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
      ActionFamily.postcomp_app, ActionFamily.precomp_app, Category.assoc]
    rw [reassoc_of% (ha c m), hb' c m]
  ext m
  change (linearFamily 𝒞 (a ≫ ψ ≫ b)).avg D m = _
  rw [h, ActionFamily.avg_postcomp, ActionFamily.avg_precomp]
  exact Category.assoc _ _ _

/-- Averaging commutes with finite sums. -/
theorem linearAverage_sum [Preadditive N]
    [∀ c : 𝒞, (MonoidalLeftAction.actionLeft N c).Additive] {ι : Type*} (s : Finset ι)
    (ψ : ι → (F ⟶ G)) :
    linearAverage D (∑ j ∈ s, ψ j) = ∑ j ∈ s, linearAverage D (ψ j) := by
  have h : ∀ (c : 𝒞) (n : M),
      c ⊴ₗ (∑ j ∈ s, (ψ j).app n) = ∑ j ∈ s, c ⊴ₗ (ψ j).app n := fun c _ =>
    (MonoidalLeftAction.actionLeft N c).map_sum _ s
  ext m
  rw [NatTrans.app_sum]
  simp only [linearAverage, ActionFamily.avg, ActionFamily.theta, ActionFamily.conj,
    linearFamily_app, NatTrans.app_sum, h, Preadditive.comp_sum, Preadditive.sum_comp,
    Category.assoc]

end FusionFieldTheory.Dualizable
