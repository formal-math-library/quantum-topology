import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.ReplacementSquares
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryPushforward

/-!
# Base change of pointwise pushforward, over any commutative ring

Let quasi-coherent sheaves on prestacks over a commutative ring be, compatibly with pullback, those
of a family of modules over animated algebras, and let `z : P ⟶ Z` be a left fibration on points
along which pushforward is pointwise.  Then pushforward along `z` commutes with pullback along
every map to `Z`, in the strict pullback square (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `FurtherTheorems.PerfectTransforms.isExchangeEquivalence_descended_of_isPullback`: for the sheaves of
  the family.
* `FurtherTheorems.PerfectTransforms.isExchangeEquivalence_qc_of_isPullback`: for quasi-coherent
  sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators DerivedGeometry
open DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] [Quasicategory (animatedAlgebras k)]
  (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) {M : SSet.{u + 1}}
  {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}}
  (D : ∀ Y : Prestack k,
    (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ QCTensor Y)
  (hD : ∀ Y : Prestack k,
    IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
  (hnat : ∀ {X Y : Prestack k} (f : X ⟶ Y),
    D Y ≫ qcPullback f = FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f) ≫ D X)
  (hp : FamilySheaves.IsModuleFamily q₂) {P P' Z Z' : Prestack k} {z : P ⟶ Z} {s : Z' ⟶ Z}
  {a : P' ⟶ P} {z' : P' ⟶ Z'} (hz : leftFibrations (Hom.points z))
  (hsq : IsPullback (Hom.points a) (Hom.points z') (Hom.points z) (Hom.points s))
  (hext : FamilySheaves.HasPointwisePushforward q₂ Z.proj (Hom.points z))

include hp hz hsq hext in
/-- **Base change of descended sheaves** along any map, from pointwise pushforward. -/
theorem isExchangeEquivalence_descended_of_isPullback
    {G : underlyingQCat (FamilySheaves.sheaves hp.family P.proj) ⟶
      underlyingQCat (FamilySheaves.sheaves hp.family Z.proj)}
    (adj : InfinityCat.Adjunction
      (FamilySheaves.pullbackFunctor hp.family (Hom.points z) (Hom.points_proj _)) G)
    {G' : underlyingQCat (FamilySheaves.sheaves hp.family P'.proj) ⟶
      underlyingQCat (FamilySheaves.sheaves hp.family Z'.proj)}
    (adj' : InfinityCat.Adjunction
      (FamilySheaves.pullbackFunctor hp.family (Hom.points z') (Hom.points_proj _)) G') :
    IsExchangeEquivalence adj adj'
      (FamilySheaves.pullbackFunctor hp.family (Hom.points s) (Hom.points_proj s))
      (FamilySheaves.pullbackFunctor hp.family (Hom.points a) (Hom.points_proj a))
      (fst _ Δ[1] ≫ (FamilySheaves.pullbackFunctor hp.family (Hom.points s) (Hom.points_proj s) ≫
        FamilySheaves.pullbackFunctor hp.family (Hom.points z') (Hom.points_proj _)).hom) := by
  have := pointSlice.quasicategory_base Z
  have := pointSlice.quasicategory_base (pathReplacement s)
  have hW : IsPullback (Limits.pullback.fst (Hom.points z) (Hom.points (pathReplacement.proj s)))
      (Limits.pullback.snd (Hom.points z) (Hom.points (pathReplacement.proj s))) (Hom.points z)
      (Hom.points (pathReplacement.proj s)) := IsPullback.of_hasPullback _ _
  have hs : Hom.points (pathReplacement.incl s) ≫ Hom.points (pathReplacement.proj s) =
      Hom.points s := congrArg Hom.points (pathReplacement.incl_proj s)
  let j := hW.lift (Hom.points a) (Hom.points z' ≫ Hom.points (pathReplacement.incl s))
    (by rw [Category.assoc, hs, hsq.w])
  have hj₂ : j ≫ Limits.pullback.fst (Hom.points z) (Hom.points (pathReplacement.proj s)) =
      Hom.points a := hW.lift_fst _ _ _
  have hj : IsPullback j (Hom.points z')
      (Limits.pullback.snd (Hom.points z) (Hom.points (pathReplacement.proj s)))
      (Hom.points (pathReplacement.incl s)) := by
    refine IsPullback.of_right ?_ (hW.lift_snd _ _ _) hW
    rw [hj₂, hs]
    exact hsq
  have key : ∀ (wP : P.points ⟶ animatedAlgebras k) (hP : Hom.points z ≫ Z.proj = wP)
      (wZ : Z'.points ⟶ animatedAlgebras k) (hZ : Hom.points s ≫ Z.proj = wZ)
      (w : P'.points ⟶ animatedAlgebras k) (hw : Hom.points z' ≫ wZ = w)
      (ha : Hom.points a ≫ wP = w)
      {G : underlyingQCat (FamilySheaves.sheaves hp.family wP) ⟶
        underlyingQCat (FamilySheaves.sheaves hp.family Z.proj)}
      (adj : InfinityCat.Adjunction
        (FamilySheaves.pullbackFunctor hp.family (Hom.points z) hP) G)
      {G' : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
        underlyingQCat (FamilySheaves.sheaves hp.family wZ)}
      (adj' : InfinityCat.Adjunction
        (FamilySheaves.pullbackFunctor hp.family (Hom.points z') hw) G'),
      IsExchangeEquivalence adj adj' (FamilySheaves.pullbackFunctor hp.family (Hom.points s) hZ)
        (FamilySheaves.pullbackFunctor hp.family (Hom.points a) ha)
        (fst _ Δ[1] ≫ (FamilySheaves.pullbackFunctor hp.family (Hom.points s) hZ ≫
          FamilySheaves.pullbackFunctor hp.family (Hom.points z') hw).hom) := by
    rintro _ rfl _ rfl _ rfl ha G adj G' adj'
    exact FamilySheaves.isExchangeEquivalence_of_factor hp.family hext
      (pathReplacement.leftFibrations_points s) hW
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hW hz)
      (pathReplacement.trivialFibrations_points_snd s)
      (congrArg Hom.points (pathReplacement.incl_snd s))
      (by rw [Hom.points_proj, Hom.points_proj, Hom.points_proj]) hj hs hj₂ hsq.w adj adj'
  exact key _ (Hom.points_proj _) _ (Hom.points_proj s) _ (Hom.points_proj _) (Hom.points_proj _)
    adj adj'

include hq hD hnat hp hz hsq hext in
/-- **Base change of quasi-coherent sheaves** along any map, from pointwise pushforward. -/
theorem isExchangeEquivalence_qc_of_isPullback
    {G : underlyingQCat (qcMonoidal hq P) ⟶ underlyingQCat (qcMonoidal hq Z)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq z)) G)
    {G' : underlyingQCat (qcMonoidal hq P') ⟶ underlyingQCat (qcMonoidal hq Z')}
    (adj' : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq z')) G') :
    IsExchangeEquivalence adj adj'
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq s))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq a))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq s) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq z')).hom) := by
  have := fun W : Prestack k => (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have := fun W : Prestack k =>
    (hp.family.isSymmetricMonoidal_sections W.proj).isCoCartesianFibration.1
  have := fun W : Prestack k => (underlyingQCat (qcMonoidal hq W)).property
  have := fun W : Prestack k =>
    (underlyingQCat (FamilySheaves.sheaves hp.family W.proj)).property
  let E := fun W : Prestack k => (ObjectProperty.homMk (InfinityCat.underlyingMap (D W) (hD W).1) :
    underlyingQCat (FamilySheaves.sheaves hp.family W.proj) ⟶ underlyingQCat (qcMonoidal hq W))
  have hE : ∀ W, InfinityCat.IsEquivalence (E W).hom := fun W =>
    (hD W).isEquivalence_underlyingMap
  have hc : ∀ {A B : Prestack k} (q : A ⟶ B),
      (FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)).hom ≫
          (E A).hom =
        (E B).hom ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq q)).hom :=
    fun q => (underlyingMap_descended_comp_qcPullback D hD hnat hp q).symm
  have hc' : ∀ {A B : Prestack k} (q : A ⟶ B), AreNaturallyEquivalent
      ((FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)).hom ≫
        (E A).hom)
      ((E B).hom ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq q)).hom) :=
      fun q => by
    rw [hc q]
    exact areNaturallyEquivalent_refl _
  obtain ⟨G₁, ⟨adj₁⟩, -⟩ := exists_rightAdjoint_square
    (FamilySheaves.pullbackFunctor hp.family (Hom.points z) (Hom.points_proj _)) adj (hE Z) (hE P)
    (hc' z)
  obtain ⟨G₁', ⟨adj₁'⟩, -⟩ := exists_rightAdjoint_square
    (FamilySheaves.pullbackFunctor hp.family (Hom.points z') (Hom.points_proj _)) adj' (hE Z')
    (hE P') (hc' z')
  have w : a ≫ z = z' ≫ s := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hsq.w)
  have w₁ := underlyingFunctor_square (isSymmetricMonoidalFunctor_qcPullback hq z)
    (isSymmetricMonoidalFunctor_qcPullback hq s) (isSymmetricMonoidalFunctor_qcPullback hq a)
    (isSymmetricMonoidalFunctor_qcPullback hq z') (by rw [← qcPullback_comp, ← qcPullback_comp, w])
  have w₂ := underlyingFunctor_square
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family (Hom.points z) (Hom.points_proj _))
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family (Hom.points s) (Hom.points_proj s))
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family (Hom.points a) (Hom.points_proj _))
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family (Hom.points z')
      (Hom.points_proj _)) (FamilySheaves.pullback_square hsq.w.symm)
  exact adj₁.isExchangeEquivalence_of_equivalences adj (hE Z) (hE P) adj₁' adj' (hE Z') (hE P')
    (hc z') (hc s) (hc a) (hc z) (congrArg (·.hom) w₁.symm) (congrArg (·.hom) w₂.symm)
    (isExchangeEquivalence_descended_of_isPullback hp hz hsq hext adj₁ adj₁')

end FurtherTheorems.PerfectTransforms
