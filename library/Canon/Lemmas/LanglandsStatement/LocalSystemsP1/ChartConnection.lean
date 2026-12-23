import Canon.DerivedGeometry.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamOpens
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.NerveElementsPullback
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ConnectionMap

/-!
# The universal connection over animated algebras

Let `F` be a functor of points with a natural unit on reduced algebras, such as a chart of the
projective line on which the coordinate is invertible.  A point of the product of `[g/G]` and the
de Rham prestack of `F` over animated algebras lies over a discrete algebra `R`, so it is a tangent
vector with values in `R` and a unit of the reduced algebra of `R`, and the universal connection
takes it to a point of `pt/G`.  At the origin this is the projection.

## Main definitions

* `LanglandsStatement.ProjectiveLine.chartConnection`

## Main results

* `LanglandsStatement.ProjectiveLine.zero_comp_chartConnection`
* `LanglandsStatement.ProjectiveLine.exists_reducedPiZero_functor`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry InfinityCat
open Simplicial

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k]

variable (k) in
/-- On discrete algebras the reduced components are a functor isomorphic to the reduced quotient,
so a natural unit on reduced algebras is a natural unit on them. -/
theorem exists_reducedPiZero_functor :
    ∃ Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k,
      animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ ∧
        Nonempty (Ψ ≅ CommAlgCat.nilradicalReduction k) := by
  obtain ⟨Φ, ⟨η⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  refine ⟨Φ ⋙ CommAlgCat.nilradicalReduction k, ?_,
    ⟨Functor.isoWhiskerRight η (CommAlgCat.nilradicalReduction k)⟩⟩
  rw [animatedAlgebras.reducedPiZero, reassoc_of% hΦ]
  rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
variable {F : CommAlgCat.{u} k ⥤ Type u} {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (φ : Ψ ⋙ F ⟶ reducedUnitsFunctor k)

/-- The point of the domain of the universal connection of a vector and a point of the chart. -/
def connectionPoints :
    ((ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H) ⋙ Ψ) ⋙ F).Elements ⥤
      ActedFunctor.QuotientPoint (connectionDomain k H) where
  obj a := ⟨a.1.base, (a.1.point, φ.app a.1.base a.2)⟩
  map {a b} f :=
    { base := f.1.base
      elem := f.1.elem
      act_map := Prod.ext f.1.act_map <| by
        refine (NatTrans.naturality_apply φ f.1.base a.2).symm.trans ?_
        exact congrArg (φ.app b.1.base) f.2 }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A chain in `[g/G]` and a chain of points of the de Rham prestack over the same animated
algebras lie over the same reduced algebras. -/
theorem chartConnection_condition
    (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ) :
    pullback.fst (adjointQuotient k H).animatedPoints.hom
          (ClassicalPrestack.ofFunctor F).deRham.obj.hom ≫
        nerveMap (ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H) ⋙ Ψ) =
      (pullback.snd _ _ ≫ deRhamPoints (ClassicalPrestack.ofFunctor F)) ≫
        nerveMap (CategoryOfElements.π F) := by
  have h : (fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫
        (ClassicalPrestack.ofFunctor F).pointsProjection =
      (ClassicalPrestack.ofFunctor F).deRham.obj.hom ≫ animatedAlgebras.reducedPiZero k := by
    ext d ⟨z, hz⟩
    exact hz
  symm
  refine (Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) h).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ animatedAlgebras.reducedPiZero k) pullback.condition.symm)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg ((adjointQuotient k H).pointsProjection ≫ ·) hΨ

variable [Algebra ℚ k]
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)

/-- The universal connection on the product of `[g/G]` and the de Rham prestack of a chart with a
unit. -/
def chartConnection :
    Over.mk (pullback.snd (adjointQuotient k H).animatedPoints.hom
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom ≫
          (ClassicalPrestack.ofFunctor F).deRham.obj.hom) ⟶
      (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints :=
  Over.homMk
    (nerveElementsOfPair (ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H) ⋙ Ψ)
        (pullback.fst _ _) (pullback.snd _ _ ≫ deRhamPoints _)
        (chartConnection_condition hΨ) ≫
      nerveMap (connectionPoints φ ⋙ (connectionMap k H).toFunctor))
    (by
      refine Eq.trans ?_ pullback.condition
      refine Eq.trans ?_ (congrArg (· ≫ (adjointQuotient k H).animatedPoints.hom)
        (nerveElementsOfPair_π _ _ _ (chartConnection_condition hΨ)))
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm)

/-- At the origin the universal connection is the projection. -/
theorem zero_comp_chartConnection :
    pullback.map (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints.hom
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom
        (adjointQuotient k H).animatedPoints.hom (ClassicalPrestack.ofFunctor F).deRham.obj.hom
        (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H)).left (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ (chartConnection φ hΨ).left =
      pullback.fst _ _ := by
  ext n s
  let x : pullback (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints.hom
      (ClassicalPrestack.ofFunctor F).deRham.obj.hom ⟶
        (ClassicalPrestack.classifying (affineGroupFunctor k H)).points := pullback.fst _ _
  have key : ∀ (a₀ : ComposableArrows (ActedFunctor.QuotientPoint
      (ActedFunctor.point (affineGroupFunctor k H))) n.unop.len)
      (a : ComposableArrows (ActedFunctor.QuotientPoint (adjointActedFunctor k H)) n.unop.len)
      (b : ComposableArrows F.Elements n.unop.len)
      (h : a ⋙ (ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H) ⋙ Ψ) =
        b ⋙ CategoryOfElements.π F),
      a = a₀ ⋙ (adjointQuotientZero k H).toFunctor →
      chainOfPair _ a b h ⋙ connectionPoints φ ⋙ (connectionMap k H).toFunctor = a₀ := by
    intro a₀ a b h ha
    subst ha
    refine CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j g ↦ heq_of_eq ?_
    exact ActedFunctor.QuotientPoint.Hom.ext rfl
      (elem_universalConnection_of_form_eq_zero _ form_tangentVector_one)
  let m := pullback.map (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints.hom
    (ClassicalPrestack.ofFunctor F).deRham.obj.hom
    (adjointQuotient k H).animatedPoints.hom (ClassicalPrestack.ofFunctor F).deRham.obj.hom
    (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H)).left (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  refine key (x.app n s) _ _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (chartConnection_condition hΨ) n) (m.app n s)) ?_
  have hm : m ≫ pullback.fst (adjointQuotient k H).animatedPoints.hom
      (ClassicalPrestack.ofFunctor F).deRham.obj.hom =
        x ≫ (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H)).left :=
    pullback.lift_fst _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hm n) s

end LanglandsStatement.ProjectiveLine
