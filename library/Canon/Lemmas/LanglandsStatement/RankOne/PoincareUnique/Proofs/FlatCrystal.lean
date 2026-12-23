import Canon.Lemmas.ClassicalLanglands.Fourier.Spencer
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.PointPairs
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.FlatLine
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.ReducedPoints
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.SingleInverse
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.SingleLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ForgetfulComparison

/-!
# Flat line bundles on a group as crystals

Crystals on a smooth scheme are complexes of D-modules, and pullback to the stack of the scheme
forgets the action. A crystal whose pullback to the stack is trivial is therefore a D-module in one
degree that is free of rank one on the functions. On a smooth connected commutative group
whose functions are constants such a crystal is trivial if it is trivial over all points but one of
a smooth projective curve that generates the group.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `SatakeTheory.ExtendsReductionPoints.exists_single`: the D-module of a flat line bundle;
* `SatakeTheory.nonempty_hoObj_iso_structureSheaf`: the flat line bundle is trivial.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack
open ClassicalLanglands hiding schemePrestack
open AlgebraicGeometry.Scheme.Modules (qcProp)
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral.RankOne
open scoped MonObj

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- A crystal whose pullback to the stack of the scheme is trivial is a flat line bundle. -/
theorem ExtendsReductionPoints.exists_single
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ExtendsReductionPoints E)
    (X : (smoothSeparatedFiniteType k).FullSubcategory) [(E X).IsEquivalence]
    {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))
    {M : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ g : F.obj X.obj ⟶ (schemePrestack X.obj).deRham, IsReduction θ g →
      Nonempty (hoObj ((underlyingPullback g).app _ M) ≅ hoObj (structureSheaf (F.obj X.obj)))) :
    ∃ N : DModule X.obj,
      Nonempty (hoObj M ≅ (E X).obj ((singleFunctor _ 0).obj N)) ∧
      Nonempty (SheafOfModules.unit X.obj.left.ringCatSheaf ≅ (forgetAction X.obj).obj N.obj) := by
  let := HasDerivedCategory.standard (qcProp X.obj.left).FullSubcategory
  obtain ⟨s, hs⟩ := exists_isToDeRham (F.obj X.obj)
  obtain ⟨e, φ, he, hse, -, hφ⟩ := exists_deRham_classicalPoints (θ.app X.obj)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ X.obj))
  obtain ⟨i⟩ := hM (s ≫ φ) (left_comp_points_eq_reduceElements he hse hφ hs)
  obtain ⟨E₀, _, ⟨j⟩, ⟨j₀⟩, -⟩ :=
    hE.exists_forget X hθ hs (CoarseFunctor.toDgPoints_comp_dgPointsMap hse hφ)
  let K := (E X).objPreimage (hoObj M)
  let l : (E X).obj K ≅ hoObj M := (E X).objObjPreimageIso (hoObj M)
  obtain ⟨N, ⟨a⟩, ⟨b⟩⟩ := DerivedCategory.exists_single_of_mapDerivedCategory_iso
    (forgetQuasicoherent X.obj) (fun {M} h => by
      have : IsIso ((forgetQuasicoherent X.obj).map (0 : M ⟶ M)) :=
        ⟨0, h.eq_of_src _ _, h.eq_of_src _ _⟩
      have := isIso_of_reflects_iso (0 : M ⟶ M) (forgetQuasicoherent X.obj)
      exact Limits.IsZero.of_mono_zero M M)
    (E₀.preimageIso (j.app K ≪≫
      (hoFunctor.map (underlyingPullback (s ≫ φ))).toFunctor.mapIso l ≪≫ i ≪≫ j₀.symm))
  exact ⟨N, ⟨l.symm ≪≫ (E X).mapIso a⟩, ⟨(qcProp _).ι.mapIso b.symm⟩⟩

/-- **A flat line bundle on a group that is trivial on the group and over all points of a
generating curve but one is trivial.** -/
theorem nonempty_hoObj_iso_structureSheaf [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (G : (smoothSeparatedFiniteType k).FullSubcategory)
    [GrpObj G.obj] [IsCommMonObj G.obj] [IsIntegral G.obj.left] {f : X ⟶ G.obj} {m : ℕ}
    (hgen : ∀ a : 𝟙_ _ ⟶ G.obj, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a)
    (hG : Function.Surjective (algebraMap k Γ(G.obj.left, ⊤)))
    {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))
    {M : (QCoh (schemePrestack G.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ g : F.obj G.obj ⟶ (schemePrestack G.obj).deRham, IsReduction θ g →
      Nonempty (hoObj ((underlyingPullback g).app _ M) ≅ hoObj (structureSheaf (F.obj G.obj))))
    {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X) [IsOpenImmersion j.left] {y : X.left}
    (hy : IsClosed ({y} : Set X.left)) (hj : ∀ x, x ≠ y → x ∈ Set.range j.left)
    (hU : Nonempty (hoObj ((underlyingPullback ((schemeDeRham k).map (j ≫ f))).app _ M) ≅
      hoObj (structureSheaf (schemePrestack U₀).deRham))) :
    Nonempty (hoObj M ≅ hoObj (structureSheaf (schemePrestack G.obj).deRham)) := by
  let := fun X : (smoothSeparatedFiniteType k).FullSubcategory =>
    HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, -, hpull, -, hO, -, hext⟩ := exists_monoidal_isCrystalComparison k
  have hEq := fun X => (hE X).isEquivalence
  obtain ⟨N, ⟨a⟩, ⟨ε⟩⟩ := hext.exists_single G hθ hM
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let V : (smoothSeparatedFiniteType k).FullSubcategory := ⟨U₀, by
    rw [smoothSeparatedFiniteType, ← Over.w j]
    exact ⟨inferInstance, inferInstance, inferInstance⟩⟩
  obtain ⟨p⟩ := hpull (X := G) (Y := V) (ObjectProperty.homMk (j ≫ f))
  obtain ⟨κ, ⟨eκ⟩⟩ := exists_fromKFlat_single_iso N
    ((Scheme.Modules.isInvertible_unit _).of_iso ε)
  obtain ⟨t⟩ := nonempty_transferKFlat_single_iso (Y := V.obj) (j ≫ f) eκ
  obtain ⟨u⟩ := hU
  obtain ⟨o⟩ := hO V
  let b : (E V).obj (DerivedCategory.Q.obj ((fromKFlat _).obj ((transferKFlat (j ≫ f)).obj κ))) ≅
      (E V).obj ((singleFunctor _ 0).obj (DModule.structureSheaf V.obj)) :=
    p.app κ ≪≫ (hoFunctor.map (underlyingPullback ((schemeDeRham k).map (j ≫ f)))).toFunctor.mapIso
      ((E G).mapIso (DerivedCategory.Q.mapIso eκ) ≪≫ a.symm) ≪≫ u ≪≫ o.symm
  let c : (transferDModule (j ≫ f)).obj N ≅ DModule.structureSheaf V.obj :=
    (singleFunctor (DModule V.obj) 0).preimageIso
      (DerivedCategory.Q.mapIso t.symm ≪≫ (E V).preimageIso b)
  obtain ⟨d⟩ := nonempty_iso_structureModule hgen hG ε j hy hj
    ((isQuasicoherentDModule V.obj).ι.mapIso c)
  obtain ⟨o'⟩ := hO G
  exact ⟨a ≪≫ (E G).mapIso ((singleFunctor _ 0).mapIso
    (ObjectProperty.isoMk _ d.symm : N ≅ DModule.structureSheaf G.obj)) ≪≫ o'⟩

end SatakeTheory
