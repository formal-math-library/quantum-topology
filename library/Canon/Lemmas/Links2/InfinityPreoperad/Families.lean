import Canon.ChainFactorization.HigherCentre
import Canon.Published2.InfinityPreoperad

/-!
# Families of maps over the smash product

For an ∞-preoperad `X` and a map `q : C ⟶ N(Fin_*)` we form the simplicial set of pairs of a simplex
`s` of `N(Fin_*)` and a family of maps from `X` to `C` that lies over `x ↦ s ∧ x`.

## Main definitions

* `Published2.InfinityPreoperad.smashMap X`: the map that sends `⟨m⟩` to `x ↦ ⟨m⟩ ∧ x`.
* `Published2.InfinityPreoperad.families X q`: the simplicial set of these pairs.
* `Published2.InfinityPreoperad.families.restrict q f`: composition with a morphism of
  ∞-preoperads.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial SSet
  InfinityCat ChainFactorization

noncomputable section

namespace Published2.InfinityPreoperad

variable {C : SSet.{u}}

/-- The map from `N(Fin_*)` to the maps from `X` to `N(Fin_*)` that sends the pointed set `⟨m⟩` to
the map `x ↦ ⟨m⟩ ∧ x`. -/
def smashMap (X : InfinityPreoperad.{u}) : NFin.{u} ⟶ (ihom X.carrier).obj NFin.{u} :=
  curry ((β_ X.carrier NFin.{u}).hom ≫ smashProj (𝟙 _) X.proj)

/-- The simplices of `N(Fin_*)` with families of maps from `X` to `C`, the family over a simplex `s`
lying over `x ↦ s ∧ x`. -/
abbrev families (X : InfinityPreoperad.{u}) (q : C ⟶ NFin.{u}) : SSet.{u} :=
  pullback ((ihom X.carrier).map q) X.smashMap

/-- A morphism of ∞-preoperads is compatible with the smash product. -/
theorem smashMap_pre {X Y : InfinityPreoperad.{u}} (f : X ⟶ Y) :
    Y.smashMap ≫ (pre f.map).app NFin.{u} = X.smashMap := by
  rw [smashMap, curry_pre_app, smashMap]
  congr 1
  rw [BraidedCategory.braiding_naturality_left_assoc, smashProj, smashProj, ← f.map_proj]
  simp

/-- Composition with a morphism of ∞-preoperads, on all families of maps. -/
def families.restrict {X Y : InfinityPreoperad.{u}} (q : C ⟶ NFin.{u}) (f : X ⟶ Y) :
    families Y q ⟶ families X q :=
  pullback.map _ _ _ _ ((pre f.map).app C) (𝟙 _) ((pre f.map).app NFin.{u})
    ((pre f.map).naturality q) ((smashMap_pre f).trans (Category.id_comp _).symm)

/-- The maps of a restricted family are the composites. -/
@[reassoc (attr := simp)]
theorem families.restrict_fst {X Y : InfinityPreoperad.{u}} (q : C ⟶ NFin.{u}) (f : X ⟶ Y) :
    families.restrict q f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre f.map).app C :=
  pullback.lift_fst _ _ _

/-- A restricted family lies over the same simplex of pointed finite sets. -/
@[reassoc (attr := simp)]
theorem families.restrict_snd {X Y : InfinityPreoperad.{u}} (q : C ⟶ NFin.{u}) (f : X ⟶ Y) :
    families.restrict q f ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

end Published2.InfinityPreoperad
