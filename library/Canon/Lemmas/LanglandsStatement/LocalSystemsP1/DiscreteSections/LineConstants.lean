/-
The trivial torsors over an algebra as constant families on the line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Sections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TrivialFamilySections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified.Components
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.UniversalConnection

/-!
# Constant families on the line

Pushed to the values of the points of a chart, the trivial torsors over an algebra `A` are the
constant family with the group of `A` acting by constants.  On the line these constants are all
automorphisms of the constant family, so the family of sections of the pushed trivial torsors is
fully faithful.

## Main definitions

* `DerivedGeometry.TorsorValues.constantHom`: a map of these sections as one of constant families.

## Main results

* `LanglandsStatement.ProjectiveLine.full_curried_line`,
  `LanglandsStatement.ProjectiveLine.faithful_curried_line`
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.DeRhamLine
open DerivedGeometry.DeRhamLine.LinePoint DerivedGeometry.ClassicalPrestack
open HopfAlgebra HopfAlgebra.AffineTorsor InfinityCat LanglandsStatement.ProjectiveLine
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k) (A : CommAlgCat.{u} k)

/-- Along a map of points the pushed trivial torsors keep the trivialisation. -/
theorem pushedTrivial_map_toAlgHom
    (a : ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A)
    {z w : E.FullSubcategory} (f : z ⟶ w) :
    ((pushedTrivial (H := H) hc e A).map ((f, 𝟙 a) : (z, a) ⟶ (w, a))).map.toAlgHom =
      ((TorsorFamily.constant H A E).map f).toAlgHom := by
  let m := (ActedFunctor.PointsOver.push (ActedFunctor.point (affineGroupFunctor k H))
    (chartArrow hc e A)).map ((f, 𝟙 a) : (z, a) ⟶ (w, a))
  have hm : classifyingTrivialMap k H m = (TorsorFamily.constant H A E).map f := by
    refine hom_trivial_ext ((classifyingTrivialMap_spec k H m).trans (Eq.trans ?_
      (TorsorFamily.existsUnique_constantMap H (valuesMap A f.hom)).choose_spec.1.symm))
    refine (congrArg (fun g ↦ translateLeft g _) ?_).trans (translateLeft_one _)
    exact (congrArg (·⁻¹) (map_one _)).trans inv_one
  exact congrArg AffineTorsor.Hom.toAlgHom hm

/-- **A map of pushed trivial torsors as a map of constant families.** -/
def constantHom {a b : AsSmall.{u + 1}
      (ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A)}
    (g : (curried (pushedTrivial_forget (H := H) hc e A)).obj a ⟶
      (curried (pushedTrivial_forget (H := H) hc e A)).obj b) :
    TorsorFamily.constant H A E ⟶ TorsorFamily.constant H A E where
  app z :=
    { toAlgHom := (downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.toAlgHom
      isEquivariant := (downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.isEquivariant
      map_algebraMap x := by
        refine ((downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.map_algebraMap x).trans ?_
        refine (congrArg (algebraMap (A ⊗[k] z.obj.alg)
          ((TorsorFamily.constant H A E).torsor z).A) ?_ :)
        exact DFunLike.congr_fun
          (congrArg CommAlgCat.Hom.hom (congrArg downSmall.{u}.map (g.w (upSmall.{u}.obj z)))) x }
  naturality {z w} f := by
    refine ((congrArg (fun t ↦ AlgHom.comp t _)
      (pushedTrivial_map_toAlgHom hc e A (downSmall.{u}.obj b) f)).symm.trans ?_).trans
        (congrArg (fun t ↦ AlgHom.comp _ t)
          (pushedTrivial_map_toAlgHom hc e A (downSmall.{u}.obj a) f))
    exact congrArg (fun m : ((pushedTrivial (H := H) hc e A).obj (z, downSmall.{u}.obj a)) ⟶
        (pushedTrivial (H := H) hc e A).obj (w, downSmall.{u}.obj b) ↦ m.map.toAlgHom)
      (congrArg downSmall.{u}.map (g.app.naturality (upSmall.{u}.map f))).symm

/-- **The sections of the pushed trivial torsors are those of the constant family.** -/
theorem nonempty_hom_curried_constant (a : AsSmall.{u + 1}
      (ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A)) :
    Nonempty ((TorsorFamily.toSmallSection H A E).obj (TorsorFamily.constant H A E) ⟶
      (curried (pushedTrivial_forget (H := H) hc e A)).obj a) := by
  let m (z : E.FullSubcategory) :
      (TorsorFamily.constant H A E).toSectionObj.obj z ⟶
        (pushedTrivial (H := H) hc e A).obj (z, downSmall.{u}.obj a) := 𝟙 _
  exact ⟨⟨{ app := fun x ↦ upSmall.{u}.map (m (downSmall.{u}.obj x))
            naturality := fun x y g ↦ by
              refine (upSmall.{u}.map_comp _ _).symm.trans (Eq.trans ?_ (upSmall.{u}.map_comp _ _))
              refine congrArg upSmall.{u}.map ((Category.comp_id _).trans
                (Eq.trans ?_ (Category.id_comp _).symm))
              exact LocallyTrivialTorsor.Hom.ext rfl (pushedTrivial_map_toAlgHom hc e A
                (downSmall.{u}.obj a) (downSmall.{u}.map g)).symm },
    fun _ ↦ rfl⟩⟩

/-- Such maps are determined by their maps of constant families. -/
theorem constantHom_injective {a b : AsSmall.{u + 1}
      (ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A)} :
    Function.Injective (constantHom (H := H) (a := a) (b := b) hc e A) := fun g g' h ↦
  SectionCat.Hom.ext <| NatTrans.ext <| funext fun x ↦ ULift.ext _ _ <|
    LocallyTrivialTorsor.Hom.ext
      ((congrArg downSmall.{u}.map (g.w x)).trans (congrArg downSmall.{u}.map (g'.w x)).symm)
      (congrArg (fun α : TorsorFamily.constant H A E ⟶ TorsorFamily.constant H A E ↦
        (α.app (downSmall.{u}.obj x)).toAlgHom) h)

/-- The constant of an element over the algebra is its image. -/
theorem constantHom_map_mapTrivialisation {a b : AsSmall.{u + 1}
      (ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A)}
    (m : a ⟶ b) (z : E.FullSubcategory) :
    ((constantHom hc e A ((curried (pushedTrivial_forget (H := H) hc e A)).map m)).app
        z).mapTrivialisation (trivialisation k H (A ⊗[k] z.obj.alg)) =
      translateLeft (HopfAlgebra.pointsMap k H Algebra.TensorProduct.includeLeft
          ((downSmall.{u}.map m).elem : Points k H A)⁻¹)
        (trivialisation k H (A ⊗[k] z.obj.alg)) := by
  refine AffineTorsor.Hom.ext ?_
  refine (congrArg AffineTorsor.Hom.toAlgHom (classifyingTrivialMap_spec k H
    ((ActedFunctor.PointsOver.push (ActedFunctor.point (affineGroupFunctor k H))
      (chartArrow hc e A)).map ((𝟙 z, downSmall.{u}.map m) :
        (z, downSmall.{u}.obj a) ⟶ (z, downSmall.{u}.obj b))))).trans ?_
  refine congrArg AffineTorsor.Hom.toAlgHom (congrArg (fun g ↦ translateLeft g _) ?_)
  exact (map_inv _ _).symm

/-- The same with the inverse of the element named. -/
theorem constantHom_map_eq {a b : AsSmall.{u + 1}
      (ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A)}
    (m : a ⟶ b) (z : E.FullSubcategory) (x : Points k H A)
    (hx : ((downSmall.{u}.map m).elem : Points k H A)⁻¹ = x) :
    ((constantHom hc e A ((curried (pushedTrivial_forget (H := H) hc e A)).map m)).app
        z).mapTrivialisation (trivialisation k H (A ⊗[k] z.obj.alg)) =
      translateLeft (HopfAlgebra.pointsMap k H Algebra.TensorProduct.includeLeft x)
        (trivialisation k H (A ⊗[k] z.obj.alg)) := by
  subst hx
  exact constantHom_map_mapTrivialisation hc e A m z

/-- Families of pushed trivial torsors are full, when a map of constant families is a constant at
a point and is determined there. -/
theorem full_curried_of_constant (z₀ : E.FullSubcategory)
    (hex : ∀ α : TorsorFamily.constant H A E ⟶ TorsorFamily.constant H A E, ∃ g : Points k H A,
      (α.app z₀).mapTrivialisation (trivialisation k H (A ⊗[k] z₀.obj.alg)) =
        translateLeft (HopfAlgebra.pointsMap k H Algebra.TensorProduct.includeLeft g)
          (trivialisation k H (A ⊗[k] z₀.obj.alg)))
    (huniq : ∀ α β : TorsorFamily.constant H A E ⟶ TorsorFamily.constant H A E,
      (α.app z₀).mapTrivialisation (trivialisation k H (A ⊗[k] z₀.obj.alg)) =
        (β.app z₀).mapTrivialisation (trivialisation k H (A ⊗[k] z₀.obj.alg)) → α = β) :
    (curried (pushedTrivial_forget (H := H) hc e A)).Full where
  map_surjective {a b} g := by
    obtain ⟨g₀, hg₀⟩ := hex (constantHom hc e A g)
    let m : downSmall.{u}.obj a ⟶ downSmall.{u}.obj b := ⟨(g₀⁻¹ : Points k H A), rfl⟩
    refine ⟨upSmall.{u}.map m, constantHom_injective hc e A (huniq _ _ ?_)⟩
    exact (constantHom_map_eq hc e A (upSmall.{u}.map m) z₀ g₀ (inv_inv g₀)).trans hg₀.symm

/-- They are faithful, when constants are determined by their values at a point. -/
theorem faithful_curried_of_constant (z₀ : E.FullSubcategory)
    (hinj : Function.Injective (HopfAlgebra.pointsMap k H
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] z₀.obj.alg))) :
    (curried (pushedTrivial_forget (H := H) hc e A)).Faithful where
  map_injective {a b m m'} h := by
    have h₁ := constantHom_map_mapTrivialisation hc e A m z₀
    have h₂ := constantHom_map_mapTrivialisation hc e A m' z₀
    have h₃ := h₁.symm.trans ((congrArg (fun g ↦ ((constantHom hc e A g).app z₀).mapTrivialisation
      (trivialisation k H (A ⊗[k] z₀.obj.alg))) h).trans h₂)
    refine ULift.ext _ _ (ActedFunctor.PointsOver.hom_ext (inv_injective
      (hinj ((existsUnique_translateLeft_eq _ _).unique h₃ rfl))))

end DerivedGeometry.TorsorValues

namespace LanglandsStatement.ProjectiveLine

open DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (A : CommAlgCat.{u} k)

attribute [local instance] algebraRatOf

/-- **Every map of pushed trivial torsors on the line is a constant.** -/
theorem full_curried_line :
    (curried (pushedTrivial_forget (H := H) (isReducedCoordinate_chartLine k) e A)).Full :=
  full_curried_of_constant _ e A (TorsorFamily.chartPt isChartPoint_taut)
    (fun α ↦ (TorsorFamily.existsUnique_constant_of_hom_line α).exists) fun α β h ↦ by
      obtain ⟨g, hg, -⟩ := TorsorFamily.existsUnique_constant_of_hom_line α
      exact (TorsorFamily.existsUnique_hom_line_of_constant g).unique hg (h.symm.trans hg)

omit [CharZero k] in
/-- **Distinct constants act differently.** -/
theorem faithful_curried_line :
    (curried (pushedTrivial_forget (H := H) (isReducedCoordinate_chartLine k) e A)).Faithful :=
  faithful_curried_of_constant _ e A (TorsorFamily.chartPt isChartPoint_taut)
    (pointsMap_includeLeft_injective (Polynomial.aeval (0 : k)))

end LanglandsStatement.ProjectiveLine

end
