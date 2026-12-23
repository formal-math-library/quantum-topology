/-
A right linear structure on a right exact functor from its values on generators.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.Dual.DenseLeftLinear
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Right linear structures on right exact functors, determined on generators

This is the mirror image of `TensorCat.IsRexDense.exists_leftLinear`, obtained from it for the
monoidal opposites, which act on the left where the categories act on the right.

* `FurtherTheorems.CentreMonoidality.isRexDense_mopLift`: a dense functor is dense between the
  monoidal opposites.
* `FurtherTheorems.CentreMonoidality.exists_rightLinear`: a right exact functor that commutes with
  the right actions on generators commutes with them.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ u

namespace FurtherTheorems.CentreMonoidality

section Mop

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] {U : X ⥤ B} [U.Monoidal]
  {Y : Type u₃} [Category.{v₃} Y] {P : Type u₄} [Category.{v₄} P] [MonoidalRightAction B P]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- A functor linear over `U` for right actions is linear over `U` between the monoidal opposites
for the corresponding left actions. -/
def leftLinearOverMop [MonoidalRightAction X Y] {V : Y ⥤ P} (r : RightLinearOver U V) :
    LeftLinearOver U.mopLift V where
  iso x y := r.iso y x.unmop
  naturality_left f y := r.naturality_right y f.unmop
  naturality_right x _ _ g := r.naturality_left g x.unmop
  associativity x x' y := r.associativity y x'.unmop x.unmop
  unitality y := r.unitality y

/-- A functor linear for the left actions of the monoidal opposite is linear for the right
actions. -/
@[reducible]
def rightLinearOfMop [MonoidalRightAction B Y] (Φ : Y ⥤ P) [Φ.LeftLinear Bᴹᵒᵖ] :
    Φ.RightLinear B where
  μᵣ p b := μₗ Φ (mop b) p
  δᵣ p b := δₗ Φ (mop b) p
  μᵣ_naturality_right p _ _ f := μₗ_naturality_left Φ f.mop p
  μᵣ_naturality_left f b := μₗ_naturality_right Φ (mop b) f
  μᵣ_associativity p b b' := μₗ_associativity Φ (mop b') (mop b) p
  μᵣ_unitality p := μₗ_unitality (C := Bᴹᵒᵖ) Φ p
  δᵣ_naturality_right p _ _ f := δₗ_naturality_left Φ f.mop p
  δᵣ_naturality_left f b := δₗ_naturality_right Φ (mop b) f
  δᵣ_associativity p b b' := δₗ_associativity Φ (mop b') (mop b) p
  δᵣ_unitality_inv p := δₗ_unitality_inv (C := Bᴹᵒᵖ) Φ p
  μᵣ_comp_δᵣ p b := Functor.LeftLinear.μₗ_comp_δₗ Φ (mop b) p
  δᵣ_comp_μᵣ p b := Functor.LeftLinear.δₗ_comp_μₗ Φ (mop b) p

end Mop

section Dense

attribute [local instance] mopPreadditiveStructure mopLinearStructure

variable {k : Type w} [Field k] {X : Type u₁} [Category.{v₁} X]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] {U : X ⥤ B}

/-- A functor that is dense for right exact functors is dense between the monoidal opposites. -/
theorem isRexDense_mopLift [MonoidalCategory X] [MonoidalCategory B] (hU : IsRexDense k U) :
    IsRexDense k U.mopLift := by
  refine ⟨fun b => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · obtain ⟨x, π, hπ⟩ := hU.1 b.unmop
    have : (mopFunctor B).IsEquivalence := (mopEquiv B).isEquivalence_functor
    exact ⟨mop x, π.mop, (mopFunctor B).map_epi π⟩
  · obtain ⟨γ, hγ⟩ := hU.2 L (mopFunctor B ⋙ F) (mopFunctor B ⋙ G)
      ((isRightExactLinear_mopFunctor B).comp hF) ((isRightExactLinear_mopFunctor B).comp hG)
      { app := fun x => τ.app (mop x), naturality := fun _ _ f => τ.naturality f.mop }
    exact ⟨{ app := fun b => γ.app b.unmop, naturality := fun _ _ f => γ.naturality f.unmop },
      fun x => hγ x.unmop⟩

variable [MonoidalCategory X] [MonoidalCategory B] [U.Monoidal]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalRightAction X Y]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalRightAction B P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalRightAction B Q]
  {V : Y ⥤ P} {Φ : P ⥤ Q}

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- Let the linear monoidal category `B` act on `P` and on `Q` from the right, right exactly and
linearly in each variable, let `U : X ⥤ B` be a monoidal functor and `V : Y ⥤ P` a functor that
commutes with the actions through `U`, both dense for right exact functors, and let `Φ : P ⥤ Q` be a
right exact linear functor such that `V ⋙ Φ` commutes with the actions through `U`. Then `Φ`
commutes with the actions of `B`, by lineators that compose with those of `V` to those of
`V ⋙ Φ`. -/
theorem exists_rightLinear (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hQ : ∃ a : Abelian Q, a.toPreadditive = ‹Preadditive Q›)
    (hP : IsRightExactBilinear k (MonoidalRightAction.curriedAction B P))
    (hQa : IsRightExactBilinear k (MonoidalRightAction.curriedAction B Q))
    (hΦ : IsRightExactLinear k Φ) (r : RightLinearOver U V) (g : RightLinearOver U (V ⋙ Φ)) :
    ∃ _ : Φ.RightLinear B, ∀ (y : Y) (x : X),
      Φ.map (r.iso y x).hom ≫ δᵣ Φ (V.obj y) (U.obj x) = (g.iso y x).hom := by
  have h : ∀ {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalRightAction B R],
      IsRightExactBilinear k (MonoidalRightAction.curriedAction B R) →
        IsRightExactBilinear k (MonoidalLeftAction.curriedAction Bᴹᵒᵖ R) := fun hR =>
    ⟨fun b => hR.1 b.unmop, fun p => (isRightExactLinear_unmopFunctor B).comp (hR.2 p)⟩
  obtain ⟨_, hδ⟩ := (isRexDense_mopLift hU).exists_leftLinear hV hQ (h hP) (h hQa) hΦ
    (leftLinearOverMop r) (leftLinearOverMop g)
  exact ⟨rightLinearOfMop Φ, fun y x => hδ (mop x) y⟩

end Dense

end FurtherTheorems.CentreMonoidality
