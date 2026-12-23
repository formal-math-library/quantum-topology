/-
The trivial family of maps out of a chart on the points of the classifying stack.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.CurriedSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TrivialTorsorPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.GluedMap

/-!
# The trivial family on the trivial torsors

A map from `BG` to the maps out of a chart whose adjunct is the projection takes the trivial torsor
over an algebra `A` to the constant sections.  When the pushed trivial torsors are a fully faithful
family of sections, it is a weak equivalence between the components at `A` that they reach.

## Main results

* `DerivedGeometry.TorsorValues.isWeakEquivalence_restrictFull_trivialFamily`
* `DerivedGeometry.TorsorValues.π₀_mk_pushedSections_trivialFamily`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.CatTransfer DerivedGeometry.DeRhamLine
open DerivedGeometry.DeRhamLine.LinePoint DerivedGeometry.ClassicalPrestack
open HigherCat (restrictFull liftFull reached)

noncomputable section

namespace DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  (A : CommAlgCat.{u} k)

/-- The trivial torsors pushed to the values. -/
abbrev pushedTrivial : E.FullSubcategory ×
    ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A ⥤
      LocallyTrivialTorsor k H :=
  ActedFunctor.PointsOver.push _ (chartArrow hc e A) ⋙ torsorClassifyingFunctor k H

/-- They lie over the values. -/
theorem pushedTrivial_forget :
    pushedTrivial (H := H) hc e A ⋙ LocallyTrivialTorsor.forget k H =
      CategoryTheory.Prod.fst _ _ ⋙ chartValues hc e A :=
  rfl

/-- **The trivial family at the pushed trivial torsors is their family of sections**, up to a
homotopy over the values. -/
theorem exists_homotopy_pushedTrivial {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (f : BG.obj ⟶ mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj)
    (hf : (uncurry f).left = pullback.fst _ _) :
    ∃ K : nerve (E.FullSubcategory ×
        ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A) ⊗ Δ[1] ⟶
        BG.obj.left,
      SSet.ι₀ ≫ K = pushedFamily hc e hΨ A (ActedFunctor.point (affineGroupFunctor k H)) η f ∧
      SSet.ι₁ ≫ K = (nerveProdIso E.FullSubcategory _).hom ≫
          (nerve E.FullSubcategory ◁ (nerveToAsSmall _ ≫
            nerveMap (curried (pushedTrivial_forget (H := H) hc e A)) ≫
              toMapOver (chartValues hc e A) ψ)) ≫ mapOver.ev _ BG.obj.hom ∧
      K ≫ BG.obj.hom = fst _ _ ≫
        nerveMap (ActedFunctor.PointsOver.push (ActedFunctor.point (affineGroupFunctor k H))
          (chartArrow hc e A) ⋙ ActedFunctor.QuotientPoint.forget
            (ActedFunctor.point (affineGroupFunctor k H))) ≫
          animatedAlgebras.ofAlgebraFunctor k := by
  have := animatedAlgebras.quasicategory k
  let P := ActedFunctor.point (affineGroupFunctor k H)
  let C := ActedFunctor.PointsOver P A
  obtain ⟨-, K, hK₀, hK₁, hK, -⟩ := areNaturallyEquivalentOver_symm
    BG.property.isCoCartesianFibration hψη
  let pf := ActedFunctor.PointsOver.push P (chartArrow hc e A)
  have hpf : pushedFamily hc e hΨ A P η f = nerveMap pf ≫ η.left := by
    let b := nerveMap (CategoryTheory.Prod.fst E.FullSubcategory C ⋙ valuedPoints hc e A) ≫
      elementPoints hΨ
    let m : nerve (E.FullSubcategory × C) ⟶
        pullback BG.obj.hom (ClassicalPrestack.ofFunctor F).deRham.obj.hom :=
      pullback.lift (nerveMap pf ≫ η.left) b (by
        exact ((Category.assoc _ _ _).trans (congrArg (nerveMap pf ≫ ·) (Over.w η))).trans
          (((Category.assoc _ _ _).symm.trans rfl).trans
            (valuedPoints_elementPoints_hom hc e hΨ A P).symm))
    have hm : pushedFamily hc e hΨ A P η f = m ≫ (uncurry f).left := by
      simp only [pushedFamily, uncurry, Over.comp_left, Over.homMk_left]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ (mappingFibration.eval _ _).left) (pullback.hom_ext ?_ ?_)
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, m]
        exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _).symm
      · simp only [Category.assoc, pullback.lift_snd, m]
        exact pullback.lift_snd _ _ _
    exact hm.trans ((congrArg (m ≫ ·) hf).trans (pullback.lift_fst _ _ _))
  refine ⟨(nerveMap pf ▷ Δ[1]) ≫ K,
    (SSet.ι₀_comp_assoc _ _).trans ((congrArg (nerveMap pf ≫ ·) hK₀).trans hpf.symm), ?_, ?_⟩
  · have e₁ : SSet.ι₁ ≫ (nerveMap pf ▷ Δ[1]) ≫ K =
        nerveMap pf ≫ (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left :=
      (SSet.ι₁_comp_assoc _ _).trans (congrArg (nerveMap pf ≫ ·) hK₁)
    have e₂ : nerveMap pf ≫
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left =
          nerveMap (pushedTrivial (H := H) hc e A) ≫ ψ.left := by
      rw [Over.comp_left]
      exact (Category.assoc (nerveMap pf) (nerveMap (torsorClassifyingFunctor k H)) ψ.left).symm
    have e₃ := whiskerLeft_curried_toMapOver_ev (pushedTrivial_forget (H := H) hc e A) ψ
    exact e₁.trans (e₂.trans e₃.symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hK).trans
      ((whiskerRight_fst_assoc _ _ _).trans ?_))
    refine congrArg (fst _ _ ≫ ·) ?_
    refine (congrArg (nerveMap pf ≫ ·) (Over.w η)).trans ?_
    exact (Category.assoc _ _ _).symm

/-- The sections of the trivial family at a point over `A` are those of the pushed trivial
torsor. -/
theorem π₀_mk_pushedSections_trivialFamily {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (f : BG.obj ⟶ mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj)
    (hf : (uncurry f).left = pullback.fst _ _)
    (a : ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A) :
    SSet.π₀.mk ((pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η ≫
        SSet.overFibreMap f _ ≫ pushedSections hc e A hΨ BG.obj).app _ (nerveEquiv.symm a)) =
      SSet.π₀.mk ((toMapOver (chartValues hc e A) ψ).app (op ⦋0⦌) (nerveEquiv.symm
        ((curried (pushedTrivial_forget (H := H) hc e A)).obj (upSmall.{u}.obj a)))) := by
  obtain ⟨K, hK₀, hK₁, hK⟩ := exists_homotopy_pushedTrivial hc e hΨ A η hψη f hf
  refine (π₀_mk_pushedSections hc e hΨ A _ η f K hK₀ hK₁ hK _).trans ?_
  exact congrArg (fun t ↦ SSet.π₀.mk ((toMapOver (chartValues hc e A) ψ).app (op ⦋0⦌) t))
    (ComposableArrows.ext₀ rfl)

/-- **The trivial family at an algebra.** -/
theorem isWeakEquivalence_restrictFull_trivialFamily {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (f : BG.obj ⟶ mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj)
    (hf : (uncurry f).left = pullback.fst _ _)
    (hps : HigherCat.IsWeakEquivalence (pushedSections hc e A hΨ BG.obj))
    [(curried (pushedTrivial_forget (H := H) hc e A)).Full]
    [(curried (pushedTrivial_forget (H := H) hc e A)).Faithful] :
    HigherCat.IsWeakEquivalence (restrictFull (SSet.overFibreMap f _)
      (HigherCat.app_mem_reached_comp
        (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η)
        (SSet.overFibreMap f
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))))) := by
  have := animatedAlgebras.quasicategory k
  let C := ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A
  let Φ := curried (pushedTrivial_forget (H := H) hc e A)
  let D := chartValues hc e A
  obtain ⟨K, hK₀, hK₁, hK⟩ := exists_homotopy_pushedTrivial hc e hΨ A η hψη f hf
  refine isWeakEquivalence_restrictFull_overFibreMap hc e hΨ A _ η f BG.property BG.property
    (leftFibrations_hom BG.property) hps K hK₀ hK₁ hK
    (isWeakEquivalence_liftFull_trivialTorsors η hψ hψη A) ?_
  have := BG.property.kanComplex_mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k)
  let _ : Groupoid.{u + 1} (Sections H (chartValues hc e A)) :=
    Groupoid.ofIsIso fun g ↦ isIso_sections_hom g
  exact HigherCat.isWeakEquivalence_liftFull_isIso_comp (nerveToAsSmall C)
    (HigherCat.isWeakEquivalence_liftFull_reached_nerveMap_comp Φ
      (isWeakEquivalence_toMapOver D ψ hψ))

end DerivedGeometry.TorsorValues

end
