import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedEquivalence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.NaturalityPostcomposition
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryFactorisation
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LinearValues
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.PointSections
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.SimplicialSlices
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.UniversalSections
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.UniversalSquares

/-!
# Gluing universal arrows to restriction of linearity

Let `f : X ⟶ Y` be a map of prestacks.  For `t : T ⟶ X`, functors from sheaves on `X` to sheaves on
`T` that are linear over sheaves on `X` are linear over sheaves on `Y`.  If this restriction of
linearity has universal arrows whenever `T` has an initial point, and pullback keeps them universal,
the same holds for all `T`: linear functors are sections over the points of `T`, and their universal
arrows are those that are universal at every point.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.HasStableUniversalArrows`
* `FurtherTheorems.PerfectTransforms.HasInitialPoint`
* `FurtherTheorems.PerfectTransforms.HasStableUniversalArrows.glue`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair DerivedGeometry DerivedGeometry.Prestack IntegralKernel

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {T T' X Y : Prestack k}

/-- Linear functors between categories of sheaves form a quasicategory. -/
theorem quasicategory_linearQC (f : X ⟶ Y) (g : T ⟶ Y) :
    Quasicategory (linearQC f g : SSet.{u + 1}) :=
  have hm (Z : Prestack k) := FurtherTheory.SimplicialModules.isDeltaMonoidal_qc Z
  have := ((isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
    g).isLeftTensored_module (hm Y) (hm T)).isIsofibration.2.2.1
  quasicategory_cocontinuousLinearFunctors

/-- The functor `P` between linear functors is composition with pullback along `h`. -/
def IsPullbackComposition (f : X ⟶ Y) {g : T ⟶ Y} {g' : T' ⟶ Y} (h : T' ⟶ T)
    (P : (linearQC f g : SSet.{u + 1}) ⟶ linearQC f g') : Prop :=
  ∃ S, IsInducedModuleMap (associativeMonoidal (qcProj T)) (associativeMonoidal (qcProj T'))
      (qcMonoidalPullback g) (qcMonoidalPullback g') (qcMonoidalPullback h) S ∧
    P ≫ (linearQC f g').ι = (linearQC f g).ι ≫ (ihom _).map S

variable (f : X ⟶ Y)
  (s : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X)))

/-- Over the prestacks in `C`, functors that are linear over sheaves on `Y` have universal arrows to
functors that are linear over sheaves on `X`, and pullback keeps these universal. -/
def HasStableUniversalArrows (C : Prestack k → Prop) : Prop :=
  ∀ ⦃T : Prestack k⦄, C T → ∀ (t : T ⟶ X)
    (J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f (t ≫ f)),
    IsRestrictedFamily s (qcRestriction t f) (𝟙 _) J →
    ∀ F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌,
      (∃ (N : _) (θ : Edge F (J.app _ N)), IsUniversalArrow J θ) ∧
      ∀ ⦃T' : Prestack k⦄, C T' → ∀ (t' : T' ⟶ X) (h : T' ⟶ T), h ≫ t = t' →
        ∀ (J' : (linearQC (𝟙 X) t' : SSet.{u + 1}) ⟶ linearQC f (t' ≫ f)),
        IsRestrictedFamily s (qcRestriction t' f) (𝟙 _) J' →
        ∀ P Q, IsPullbackComposition f h P → IsPullbackComposition (𝟙 X) h Q →
          KeepsUniversalArrows J J' P Q F

variable {f s} (hs : s ≫ leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
      (qcMonoidalPullback (𝟙 X)) =
    leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ≫
      qcMonoidalPullback f)

/-- Restriction of linearity on sections. -/
theorem comp_sheafSections_of_isRestrictedFamily {t : T ⟶ X}
    {J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f (t ≫ f)}
    (hJ : IsRestrictedFamily s (qcRestriction t f) (𝟙 _) J) :
    J ≫ sheafSections f t rfl = unitSections t ≫ sectionsOverMap (unitRestriction_proj hs)
      (isCoCartesianEdge_unitRestriction hs) (simplicialPointsMap t) :=
  comp_sheafSections_of_unit hs rfl (qcRestriction_arrow f t) (hJ.trans (Category.id_comp _))

/-- A universal arrow is universal at a point that is initial. -/
theorem isUniversalAt_of_isStronglyInitial {t : T ⟶ X}
    {J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f (t ≫ f)}
    (hJ : IsRestrictedFamily s (qcRestriction t f) (𝟙 _) J)
    {y : (simplicialPointsOf T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y.1.1)
    {F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌} {N : (linearQC (𝟙 X) t : SSet.{u + 1}) _⦋0⦌}
    {θ : Edge F (J.app _ N)} (hθ : IsUniversalArrow J θ) :
    IsUniversalAt (unitRestriction_proj hs) (isCoCartesianEdge_unitRestriction hs) _ y
      (carriedEdge (comp_sheafSections_of_isRestrictedFamily hs hJ) θ) := by
  have := quasicategory_linearQC f (t ≫ f)
  have := quasicategory_linearQC (𝟙 X) t
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have := (isCoCartesianFibration_sheafFunctorsProj f).1
  have := (isCoCartesianFibration_unitFunctorsProj X).1
  have := quasicategory_fibre (sheafFunctorsProj f) ((Prestack.simplicialPointsMap t).app _ y)
  have := quasicategory_fibre (unitFunctorsProj X) ((Prestack.simplicialPointsMap t).app _ y)
  have hB := isEquivalence_unitSections_value t hy
  have hA := isFullyFaithful_sheafSections_value t hy f rfl
  have h : J ≫ sheafSections f t rfl ≫
      sectionsOverValue (sheafFunctorsProj f) (Prestack.simplicialPointsMap t) y =
      (unitSections t ≫ sectionsOverValue (unitFunctorsProj X) (Prestack.simplicialPointsMap t) y) ≫
        fibreMap _ (unitRestriction_proj hs) _ := by
    rw [reassoc_of% (comp_sheafSections_of_isRestrictedFamily hs hJ),
      sectionsOverMap_comp_sectionsOverValue, Category.assoc]
  exact ⟨carriedEdge h θ, rfl, (isUniversalArrow_carriedEdge_iff h hB hA θ).2 hθ⟩

/-- A map of prestacks over `X` on simplicial points. -/
theorem simplicialPointsMap_comp_eq {t : T ⟶ X} {t' : T' ⟶ X} {h : T' ⟶ T} (ht : h ≫ t = t') :
    Prestack.simplicialPointsMap h ≫ Prestack.simplicialPointsMap t =
      Prestack.simplicialPointsMap t' := by
  rw [← simplicialPointsMap_comp, ht]

variable {t : T ⟶ X} {t' : T' ⟶ X} {h : T' ⟶ T} (ht : h ≫ t = t')
  {J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f (t ≫ f)}
  (hJ : IsRestrictedFamily s (qcRestriction t f) (𝟙 _) J)
  {J' : (linearQC (𝟙 X) t' : SSet.{u + 1}) ⟶ linearQC f (t' ≫ f)}
  (hJ' : IsRestrictedFamily s (qcRestriction t' f) (𝟙 _) J')
  {P : (linearQC f (t ≫ f) : SSet.{u + 1}) ⟶ linearQC f (t' ≫ f)}
  (hP : IsPullbackComposition f h P)
  {Q : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC (𝟙 X) t'} (hQ : IsPullbackComposition (𝟙 X) h Q)

include hP in
/-- Composition with pullback restricts sections. -/
theorem comp_sheafSections_of_isPullbackComposition :
    P ≫ sheafSections f t' rfl = sheafSections f t rfl ≫
      restriction _ (Prestack.simplicialPointsMap h) (simplicialPointsMap_comp_eq ht) := by
  obtain ⟨S, hS, hPS⟩ := hP
  exact (comp_sheafSections_of_pullback f rfl h ht rfl hS (s := 𝟙 _)
    (hPS.trans (Category.id_comp _).symm)).trans (Category.id_comp _)

include hQ in
/-- Composition with pullback restricts sections of functors linear over sheaves on `X`. -/
theorem comp_unitSections_of_isPullbackComposition :
    Q ≫ unitSections t' = unitSections t ≫
      restriction _ (Prestack.simplicialPointsMap h) (simplicialPointsMap_comp_eq ht) := by
  obtain ⟨S, hS, hQS⟩ := hQ
  exact (comp_unitSections_of_pullback h ht hS (s := 𝟙 _)
    (hQS.trans (Category.id_comp _).symm)).trans (Category.id_comp _)

include hs ht hJ hJ' hP hQ in
/-- Restriction of linearity commutes with pullback. -/
theorem isRestrictedFamily_comp_eq : J ≫ P = Q ≫ J' := by
  have := (isFullInclusion_sheafSections f t' rfl).mono
  rw [← cancel_mono (sheafSections f t' rfl), Category.assoc, Category.assoc,
    comp_sheafSections_of_isPullbackComposition ht hP,
    comp_sheafSections_of_isRestrictedFamily hs hJ',
    reassoc_of% (comp_sheafSections_of_isRestrictedFamily hs hJ),
    reassoc_of% (comp_unitSections_of_isPullbackComposition ht hQ),
    restriction_comp_sectionsOverMap]

include ht hP hQ in
/-- Universality at a point of `T'` is universality at its image. -/
theorem isUniversalAt_carriedEdge_iff {F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌}
    {N : (linearQC (𝟙 X) t : SSet.{u + 1}) _⦋0⦌} (θ : Edge F (J.app _ N))
    {θ' : Edge (P.app _ F) (J'.app _ (Q.app _ N))} (hθ : θ'.edge = P.app _ θ.edge)
    (y : (simplicialPointsOf T' : SSet.{u + 1}) _⦋0⦌) :
    IsUniversalAt (unitRestriction_proj hs) (isCoCartesianEdge_unitRestriction hs) _ y
        (carriedEdge (comp_sheafSections_of_isRestrictedFamily hs hJ') θ') ↔
      IsUniversalAt (unitRestriction_proj hs) (isCoCartesianEdge_unitRestriction hs) _
        ((Prestack.simplicialPointsMap h).app _ y)
        (carriedEdge (comp_sheafSections_of_isRestrictedFamily hs hJ) θ) := by
  refine isUniversalAt_restriction_iff (Prestack.simplicialPointsMap h)
    (simplicialPointsMap_comp_eq ht) ?_ _ ?_
  · rw [← NatTrans.comp_app_apply, ← comp_unitSections_of_isPullbackComposition ht hQ,
      NatTrans.comp_app_apply]
  · rw [carriedEdge_edge, carriedEdge_edge, hθ, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, comp_sheafSections_of_isPullbackComposition ht hP]

variable (f) in
/-- Linear functors to sheaves on `T` may be followed by pullback to `T'`. -/
theorem exists_comp_eq_of_isInducedModuleMap {g : T ⟶ Y} {g' : T' ⟶ Y} (hg : h ≫ g = g') {S}
    (hS : IsInducedModuleMap (associativeMonoidal (qcProj T)) (associativeMonoidal (qcProj T'))
      (qcMonoidalPullback g) (qcMonoidalPullback g') (qcMonoidalPullback h) S) :
    ∃ P : (linearQC f g : SSet.{u + 1}) ⟶ linearQC f g',
      P ≫ (linearQC f g').ι = (linearQC f g).ι ≫ (ihom _).map S := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hm (Z : Prestack k) := FurtherTheory.SimplicialModules.isDeltaMonoidal_qc Z
  have hgv : qcMonoidalPullback g ≫ qcMonoidalPullback h = qcMonoidalPullback g' := by
    rw [← qcMonoidalPullback_comp, hg]
  have hl : ∀ {g'} (_ : qcMonoidalPullback g ≫ qcMonoidalPullback h = g') {S}
      (_ : IsInducedModuleMap (associativeMonoidal (qcProj T)) (associativeMonoidal (qcProj T'))
        (qcMonoidalPullback g) g' (qcMonoidalPullback h) S),
      IsLinearFunctor (associativeMonoidal (qcProj Y))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj T)) (qcMonoidalPullback g))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj T')) g') S := by
    rintro _ rfl S hS
    exact IsMonoidalFunctor.isLinearFunctor_moduleMap hS.1 hS.2
      (isMonoidalFunctor_qcMonoidalPullback hq h) (isMonoidalFunctor_qcMonoidalPullback hq g)
      (hm Y).isCoCartesianFibration (hm T).isCoCartesianFibration (hm T').isCoCartesianFibration
  exact ⟨cocontinuousPostcomposition (hl hgv hS) (hS.preservesSmallColimits_underlying (hm Y) (hm T)
    (hm T') (isMonoidalFunctor_qcMonoidalPullback hq g) (isMonoidalFunctor_qcMonoidalPullback hq h)
    hgv _ (FurtherTheory.SimplicialModules.preservesSmallColimits_kernelPullback h)), rfl⟩

variable (f) in
/-- Composition of linear functors with pullback to `T'`. -/
theorem exists_isPullbackComposition {g : T ⟶ Y} {g' : T' ⟶ Y} (hg : h ≫ g = g') :
    ∃ P : (linearQC f g : SSet.{u + 1}) ⟶ linearQC f g', IsPullbackComposition f h P := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hm (Z : Prestack k) := FurtherTheory.SimplicialModules.isDeltaMonoidal_qc Z
  obtain ⟨S, hS, -⟩ := IsInducedModuleMap.exists_of_monoidalFunctor
    (hm Y).isCoCartesianFibration (hm T).isCoCartesianFibration (hm T').isCoCartesianFibration
    (isMonoidalFunctor_qcMonoidalPullback hq g) (isMonoidalFunctor_qcMonoidalPullback hq h)
    (g' := qcMonoidalPullback g') (by rw [← qcMonoidalPullback_comp, hg])
  obtain ⟨P, hP⟩ := exists_comp_eq_of_isInducedModuleMap f hg hS
  exact ⟨P, S, hS, hP⟩

include hs in
/-- Universal arrows to restriction of linearity whose images under pullback are universal. -/
theorem HasStableUniversalArrows.exists_isUniversalArrow
    (H : HasStableUniversalArrows f s fun _ => True) (t : T ⟶ X)
    {J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f (t ≫ f)}
    (hJ : IsRestrictedFamily s (qcRestriction t f) (𝟙 _) J)
    (F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌) : ∃ (N : _) (θ : Edge F (J.app _ N)),
      IsUniversalArrow J θ ∧ ∀ {T' : Prestack k} {t' : T' ⟶ X} (h : T' ⟶ T), h ≫ t = t' →
        ∀ {J' : (linearQC (𝟙 X) t' : SSet.{u + 1}) ⟶ linearQC f (t' ≫ f)},
        IsRestrictedFamily s (qcRestriction t' f) (𝟙 _) J' →
        ∀ {S}, IsInducedModuleMap _ _ (qcMonoidalPullback (t ≫ f))
          (qcMonoidalPullback (t' ≫ f)) (qcMonoidalPullback h) S →
        ∃ (F' : _) (N' : _) (θ' : Edge F' (J'.app _ N')),
          IsUniversalArrow J' θ' ∧ θ'.edge.1 = ((ihom _).map S).app _ θ.edge.1 := by
  obtain ⟨⟨N, θ, hθ⟩, hst⟩ := H trivial t J hJ F
  refine ⟨N, θ, hθ, fun {T' t'} h ht {J'} hJ' {S} hS => ?_⟩
  obtain ⟨P, hP⟩ := exists_comp_eq_of_isInducedModuleMap f
    (by rw [← ht, Category.assoc]) hS
  obtain ⟨Q, hQ⟩ := exists_isPullbackComposition (𝟙 X) ht
  have hsq := isRestrictedFamily_comp_eq hs ht hJ hJ' ⟨S, hS, hP⟩ hQ
  exact ⟨_, _, carriedEdge hsq θ, hst trivial t' h ht J' hJ' P Q ⟨S, hS, hP⟩ hQ N θ _ rfl hθ,
    congrArg (fun φ : (linearQC f (t ≫ f) : SSet.{u + 1}) ⟶ _ => φ.app _ θ.edge) hP⟩

/-- Prestacks with an initial point, presented by a simplicial algebra. -/
def HasInitialPoint (T : Prestack k) : Prop :=
  ∃ y : (simplicialPointsOf T : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y.1.1

variable (hsa : s ≫ leftModuleOfFunctor.arrow _ _ = leftModuleOfFunctor.arrow _ _)
  (H : HasStableUniversalArrows f s HasInitialPoint)

include hsa H

/-- Over a prestack with an initial point, a universal arrow is universal at every point. -/
theorem isUniversalAt_of_hasInitialPoint (hT : HasInitialPoint T)
    {F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌} {N : (linearQC (𝟙 X) t : SSet.{u + 1}) _⦋0⦌}
    {θ : Edge F (J.app _ N)} (hθ : IsUniversalArrow J θ)
    (y : (simplicialPointsOf T : SSet.{u + 1}) _⦋0⦌) :
    IsUniversalAt (unitRestriction_proj hs) (isCoCartesianEdge_unitRestriction hs) _ y
      (carriedEdge (comp_sheafSections_of_isRestrictedFamily hs hJ) θ) := by
  obtain ⟨V, σ, d, hd, hy⟩ := exists_slice_edge T (SSet.const y)
  obtain ⟨J', hJ'⟩ := exists_scalarRestriction hsa hs (σ ≫ t)
  obtain ⟨P, hP⟩ := exists_isPullbackComposition f (h := σ) (Category.assoc σ t f).symm
  obtain ⟨Q, hQ⟩ := exists_isPullbackComposition (𝟙 X) (h := σ) (g := t) rfl
  have hsq := isRestrictedFamily_comp_eq hs rfl hJ hJ' hP hQ
  have hu := (H hT t J hJ F).2 ⟨_, hy⟩ _ σ rfl J' hJ' P Q hP hQ N θ (carriedEdge hsq θ) rfl hθ
  have key := (isUniversalAt_carriedEdge_iff hs rfl hJ hJ' hP hQ θ rfl _).1
    (isUniversalAt_of_isStronglyInitial hs hJ' hy hu)
  rwa [← NatTrans.comp_app_apply, hd, SSet.const_app_vertex] at key

/-- Every linear functor has universal arrows over the edges of the simplicial points. -/
theorem hasUniversalArrowsOverEdges_sheafSections (t : T ⟶ X)
    (F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌) :
    HasUniversalArrowsOverEdges (unitRestriction_proj hs) (isCoCartesianEdge_unitRestriction hs)
      (Prestack.simplicialPointsMap t) ((sheafSections f t rfl).app _ F) := by
  refine hasUniversalArrowsOverEdges_of_local fun d => ?_
  obtain ⟨V, σ, d', hd, hy⟩ := exists_slice_edge T d
  obtain ⟨J, hJ⟩ := exists_scalarRestriction hsa hs (σ ≫ t)
  obtain ⟨P, hP⟩ := exists_isPullbackComposition f (h := σ) (Category.assoc σ t f).symm
  obtain ⟨N, θ, hθ⟩ := (H ⟨_, hy⟩ (σ ≫ t) J hJ (P.app _ F)).1
  refine ⟨_, Prestack.simplicialPointsMap σ, _, simplicialPointsMap_comp_eq rfl, d', _, _,
    carriedEdge (comp_sheafSections_of_isRestrictedFamily hs hJ) θ, hd, ?_,
    fun i => isUniversalAt_of_hasInitialPoint hs hJ hsa H ⟨_, hy⟩ hθ _⟩
  rw [← NatTrans.comp_app_apply, ← comp_sheafSections_of_isPullbackComposition rfl hP,
    NatTrans.comp_app_apply]

include hs hJ

/-- **The pointwise criterion** for universal arrows to restriction of linearity. -/
theorem isUniversalArrow_iff_forall_isUniversalAt {F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌}
    {N : (linearQC (𝟙 X) t : SSet.{u + 1}) _⦋0⦌} (θ : Edge F (J.app _ N)) :
    IsUniversalArrow J θ ↔ ∀ y,
      IsUniversalAt (unitRestriction_proj hs) (isCoCartesianEdge_unitRestriction hs) _ y
        (carriedEdge (comp_sheafSections_of_isRestrictedFamily hs hJ) θ) := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf T
  have hp := isCoCartesianFibration_unitFunctorsProj X
  have hq := isCoCartesianFibration_sheafFunctorsProj f
  have := quasicategory_linearQC f (t ≫ f)
  have := quasicategory_linearQC (𝟙 X) t
  have := quasicategory_sectionsOver hq.1 (Prestack.simplicialPointsMap t)
  have := quasicategory_sectionsOver hp.1 (Prestack.simplicialPointsMap t)
  have := isIso_unitSections t
  rw [← isUniversalArrow_carriedEdge_iff (comp_sheafSections_of_isRestrictedFamily hs hJ)
    (isEquivalence_of_isIso _) (LanglandsSpectral.isFullyFaithful_of_isFullInclusion
      (isFullInclusion_sheafSections f t rfl))]
  exact isUniversalArrow_sectionsOverMap_iff hq hp
    (hasUniversalArrowsOverEdges_sheafSections hs hsa H t F) _

/-- Every linear functor has a universal arrow to restriction of linearity. -/
theorem exists_isUniversalArrow_of_hasInitialPoint (F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (N : _) (θ : Edge F (J.app _ N)), IsUniversalArrow J θ := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf T
  have hp := isCoCartesianFibration_unitFunctorsProj X
  have hq := isCoCartesianFibration_sheafFunctorsProj f
  have := quasicategory_linearQC f (t ≫ f)
  have := quasicategory_linearQC (𝟙 X) t
  have := quasicategory_sectionsOver hq.1 (Prestack.simplicialPointsMap t)
  have := quasicategory_sectionsOver hp.1 (Prestack.simplicialPointsMap t)
  have := isIso_unitSections t
  obtain ⟨A, e, he, -⟩ := exists_isUniversalArrow_sectionsOverMap hq hp
    (hasUniversalArrowsOverEdges_sheafSections hs hsa H t F)
  exact exists_isUniversalArrow_of_square (comp_sheafSections_of_isRestrictedFamily hs hJ)
    (isEquivalence_of_isIso _) (LanglandsSpectral.isFullyFaithful_of_isFullInclusion
      (isFullInclusion_sheafSections f t rfl)) he

omit hJ

/-- **Gluing universal arrows.**  If they exist and are stable over prestacks with an initial point,
they exist and are stable over all prestacks. -/
theorem HasStableUniversalArrows.glue : HasStableUniversalArrows f s fun _ => True :=
  fun _ _ _ _ hJ F => ⟨exists_isUniversalArrow_of_hasInitialPoint hs hJ hsa H F,
    fun _ _ _ _ ht _ hJ' _ _ hP hQ _ θ θ' hθ' hθ =>
      (isUniversalArrow_iff_forall_isUniversalAt hs hJ' hsa H θ').2 fun y =>
        (isUniversalAt_carriedEdge_iff hs ht hJ hJ' hP hQ θ hθ' y).2
          ((isUniversalArrow_iff_forall_isUniversalAt hs hJ hsa H θ).1 hθ _)⟩

end FurtherTheorems.PerfectTransforms

end
