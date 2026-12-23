/-
The sections of maps into a mapping object that are moved at each point.
-/
import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.SectionsAdjunct

/-!
# Sections of moved maps

A map into the maps from `N` to `W` may be moved at each point of `N`, by a map out of `W ×_S N`.
Its adjunct and its sections are then moved at the point of `N` where they are taken.

## Main results

* `InfinityCat.mappingFibration.adjunctMap_postcompAt`
* `InfinityCat.mappingFibration.sectionsAdjunct_postcompAt`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W W' T K : Over S}
  (g : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W')

/-- Evaluation of a map that is moved at each point. -/
theorem evalOn_moved {A L : SSet.{u}} (σ : A ⟶ S) (w : arrowTriples σ N.hom ⟶ W.left)
    (hw : w ≫ W.hom = arrowTriples.hom σ N.hom) (P : L ⟶ arrowTriples T.hom N.hom) (c : L ⟶ A)
    (hc : c ≫ σ = (P ≫ triplePoint T.hom N.hom) ≫ T.hom) :
    evalOn σ (pullback.lift w (tripleEnd σ N.hom) hw ≫ g.left) P c hc =
      pullback.lift (evalOn σ w P c hc) (P ≫ tripleEnd T.hom N.hom)
        ((evalOn_hom σ w hw P c hc).trans (Category.assoc _ _ _).symm) ≫ g.left := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (pullback.hom_ext ?_ ?_))
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    rfl
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact triplesLift_end _ _ _ _ _ _ _

/-- **The adjunct of a map moved at each point** is the adjunct, moved at the end of the triple. -/
theorem adjunctMap_postcompAt (f : T ⟶ mappingFibration N W) :
    adjunctMap (f ≫ postcompAt g) =
      pullback.lift (adjunctMap f) (tripleEnd T.hom N.hom) (adjunctMap_hom f) ≫ g.left := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  let P := SSet.yonedaEquiv.symm p
  let x : MappingSimplex N W n :=
    f.left.app n (SSet.yonedaEquiv (P ≫ triplePoint T.hom N.hom))
  let l := pullback.lift (adjunctMap f) (tripleEnd T.hom N.hom) (adjunctMap_hom f)
  have hx : x.base = (P ≫ triplePoint T.hom N.hom) ≫ T.hom := base_app f _
  have hP : P ≫ adjunctMap f = valueAt T P x hx :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg ((adjunctMap f).app n) (Equiv.apply_symm_apply _ p)))
  refine (congrArg SSet.yonedaEquiv ((evalOn_moved g x.base x.map.left (Over.w x.map) P (𝟙 _)
    ((Category.id_comp _).trans hx)).trans ?_)).trans ((SSet.yonedaEquiv_comp P (l ≫ g.left)).trans
      (congrArg _ (Equiv.apply_symm_apply _ p)))
  refine Eq.trans (congrArg (· ≫ g.left) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)
  · exact (pullback.lift_fst _ _ _).trans (hP.symm.trans
      ((congrArg (P ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd _ _ _).trans
      ((congrArg (P ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm)

variable (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S)) (u : K ⟶ N)
  (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

/-- **The sections of a map moved at each point** are the sections, moved at the transported
points. -/
theorem sectionsAdjunct_postcompAt (f : T ⟶ mappingFibration N W) :
    sectionsAdjunct ρ hρ u α β hα hβ hαβ (f ≫ postcompAt g) =
      pullback.lift (sectionsAdjunct ρ hρ u α β hα hβ hαβ f) (movedPoint ρ u α β hβ hαβ)
        ((sectionsAdjunct_hom ρ hρ u α β hα hβ hαβ f).trans
          (movedPoint_hom ρ hρ u α β hβ hαβ).symm) ≫ g.left := by
  refine (congrArg (sectionsTriple ρ hρ u α β hα hβ hαβ ≫ ·) (adjunctMap_postcompAt g f)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (pullback.hom_ext ?_ ?_))
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    rfl
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact triplesLift_end _ _ _ _ _ _ _

end InfinityCat.mappingFibration

end
