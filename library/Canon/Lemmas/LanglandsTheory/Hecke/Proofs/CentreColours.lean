import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.LanglandsTheory.Hecke.CentrePoints
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.SheafSigns
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# The centre of a prestack in groupoids, on sheaves and on colours

Elements of the centre act on the homotopy category of sheaves on the de Rham prestack and,
through the dg points they move, on the sections over all tuples.  The comparison with the
monoidal homotopy category carries one action to the other, so a sheaf is fixed when its colour,
or anything isomorphic to it, is.

## Main results

* `LanglandsTheory.Hecke.toSheafColours_map_hoCentre`: **the two actions agree**.
* `LanglandsTheory.Hecke.hoCentre_app_eq_id_of_iso`: fixed sheaves from fixed sections.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (qcohMonoidal qcohHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {M : Type (u + 1)}
  [Monoid M] (φ : M →* X.baseCenter)

omit [CharZero k] in
/-- The nerve of a morphism of monoids takes elements to their images. -/
theorem centreChains_elementEdge (m : M) :
    (centreChains φ).app (op ⦋1⦌) (MonoidAction.elementEdge m).edge =
      (MonoidAction.elementEdge (φ m)).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A family of maps, uncurried, on simplices. -/
theorem uncurry_app_apply {K S E : SSet.{u + 1}} (F : S ⟶ (ihom K).obj E)
    (d : SimplexCategoryᵒᵖ) (z : K.obj d) (s : S.obj d) :
    (MonoidalClosed.uncurry F).app d (z, s) = (F.app d s).app d (𝟙 d) z :=
  rfl

/-- A curried map, on simplices. -/
theorem curry_app_apply {K S E : SSet.{u + 1}} (g : K ⊗ S ⟶ E) (d : SimplexCategoryᵒᵖ) (s : S.obj d)
    (d' : SimplexCategoryᵒᵖ) (f : d ⟶ d') (z : K.obj d') :
    ((MonoidalClosed.curry g).app d s).app d' f z = g.app d' (z, S.map f s) :=
  rfl

/-- The action of a monoid through the centre on sheaves is that through the dg points it moves. -/
theorem qcohAction_centrePoints_apply (d : SimplexCategoryᵒᵖ)
    (s : (Prestack.QCoh X.deRham : SSet.{u + 1}).obj d) (τ : (nerve (SingleObj M)).obj d) :
    (qcohAction X.deRham (centrePoints φ) (lift_basePoint_centrePoints φ) (centrePoints_algebra φ)).app
        d (s, τ) = X.centreAction.app d (s, (centreChains φ).app d τ) := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  · apply Functor.HomObj.ext
    funext d' f
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (curry_app_apply (movePoint (moduleFamilyProj k)
      (Prestack.dgPoints.algebra X.deRham) (centrePoints φ) ≫ MonoidalClosed.uncurry
        ((coCartesianSections (moduleFamilyProj k)
          (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1})).ι ≫ fst _ _))
      d (s.1, τ) d' f x).trans ?_
    refine (uncurry_app_apply ((coCartesianSections (moduleFamilyProj k)
      (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1})).ι ≫ fst _ _) d'
      (movedPoint φ (x, (nerve (SingleObj M)).map f τ))
      ((sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra X.deRham)).map f s.1)).trans ?_
    refine Eq.trans (b := s.1.1.1.app d' (f ≫ 𝟙 d')
      (movedPoint φ (x, (nerve (SingleObj M)).map f τ))) rfl ?_
    refine Eq.trans ?_ (b := s.1.1.1.app d' f
        (⟨(⟨(X.centreMove ((nerve (SingleObj X.baseCenter)).map f ((centreChains φ).app d τ))
            x.1.1.1.1, x.1.1.1.2), (X.centreMove_pointsProjection _ _).trans x.1.1.2⟩,
              x.1.2), x.2⟩ : (Prestack.dgPoints X.deRham : SSet.{u + 1}).obj d')) rfl
    rw [Category.comp_id]
    refine congrArg (fun z => s.1.1.1.app d' f z) (Subtype.ext (Prod.ext (Subtype.ext
      (Prod.ext ?_ rfl)) rfl))
    exact congrArg (fun t => X.centreMove t x.1.1.1.1)
      (NatTrans.naturality_apply (centreChains φ) f τ)
  · rfl

/-- The edge of an element on sheaves is that of its image in the centre. -/
theorem qcohActEdge_centrePoints (m : M) (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    qcohActEdge X.deRham (centrePoints φ) (lift_basePoint_centrePoints φ) (centrePoints_algebra φ)
        m F =
      MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction (φ m) F := by
  refine SSet.Edge.ext ?_
  refine (qcohAction_centrePoints_apply φ (op ⦋1⦌) (SSet.Edge.id F).edge
    (MonoidAction.elementEdge m).edge).trans ?_
  exact congrArg (fun e => X.centreAction.app (op ⦋1⦌) ((SSet.Edge.id F).edge, e))
    (centreChains_elementEdge φ m)

variable [Quasicategory (DGAlgebra k)]

/-- **The comparison with the monoidal homotopy category carries the action of the centre on
sheaves to that on sections.** -/
theorem toSheafColours_map_hoCentre [Quasicategory (Prestack.QCoh X.deRham : SSet.{u + 1})]
    (m : M) (N : qcohHo.obj (op X.deRham)) :
    ((toSheafColours X.deRham).map ((X.hoCentre (φ m)).app N)).1 =
      (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra X.deRham) (centrePoints φ)
        (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) m).app
          ((toSheafColours X.deRham).obj N).1 := by
  obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  have h := congrArg Subtype.val (underlyingToColours_map_actEdge X.deRham (centrePoints φ)
    (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) (isCoCartesianFamily_moduleFamilyProj k)
    m F)
  refine Eq.trans ?_ h
  refine congrArg (fun e => ((sheafToColours (isCoCartesianFamily_moduleFamilyProj k)
    X.deRham).map (edgeHoClass e)).1) (qcohActEdge_centrePoints φ m F).symm

/-- A sheaf is fixed when something isomorphic to its colour is. -/
theorem hoCentre_app_eq_id_of_iso [Quasicategory (Prestack.QCoh X.deRham : SSet.{u + 1})]
    (m : M) (N : qcohHo.obj (op X.deRham))
    {s : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra X.deRham)}
    (i : ((toSheafColours X.deRham).obj N).1 ≅ s)
    (h : (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra X.deRham) (centrePoints φ)
        (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) m).app s = 𝟙 _) :
    (X.hoCentre (φ m)).app N = 𝟙 N := by
  have : (toSheafColours X.deRham).Faithful :=
    (isEquivalence_underlyingToColours (sheafTensor X.deRham)).faithful
  refine (toSheafColours X.deRham).map_injective (Subtype.ext ?_)
  rw [toSheafColours_map_hoCentre, CategoryTheory.Functor.map_id]
  have hn := ((sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra X.deRham)
    (centrePoints φ) (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) m)).naturality i.hom
  rw [h] at hn
  refine (Iso.eq_comp_inv i).2 hn.symm |>.trans ?_
  exact (congrArg (· ≫ i.inv) (Category.comp_id _)).trans i.hom_inv_id

end LanglandsTheory.Hecke

end
