import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpectrum
import Canon.Lemmas.LanglandsStatement.Whittaker.CoordinateEtale
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CrystalMultiples
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.FramedCrystal
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekCrystalsInverseImage
import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekFinite
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothBaseChange
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Shriek images of sheaves with unit values on de Rham prestacks, and their base change

Along maps of smooth affine schemes with coordinates over a field of characteristic zero, a sheaf
on the de Rham prestack whose values at the dg points are those of the structure sheaf has a
shriek image, and pullback along a smooth map keeps it: such a sheaf is the crystal of a module
finite over the algebra, and pullback of crystals is derived inverse image.

## Main results

* `DerivedGeometry.hasUnitValues_underlyingPullback`: pullback keeps unit values.
* `DerivedGeometry.exists_isUniversalArrowTo_deRhamPullback`: the shriek image.
* `DerivedGeometry.isKeptUniversalAlong_deRham`: base change along smooth maps.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry
open LanglandsStatement (schemeDeRham)

namespace DerivedGeometry

section Values

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}

/-- A sheaf whose value at every dg point is that of the structure sheaf. -/
abbrev HasUnitValues (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ d : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
    Nonempty (LeftClass.hoObj ((InfinityCat.underlyingMap (evaluation Y d)
        (evaluation_proj Y d)).app _ x) ≅
      LeftClass.hoObj ((InfinityCat.underlyingMap (evaluation Y d)
        (evaluation_proj Y d)).app _ (structureSheaf Y)))

/-- Pullback followed by evaluation is evaluation at the image. -/
theorem underlyingPullback_comp_evaluation (f : X ⟶ Y)
    (d : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    underlyingPullback f ≫ InfinityCat.underlyingMap (evaluation X d) (evaluation_proj X d) =
      InfinityCat.underlyingMap (evaluation Y ((dgPointsMap f).app _ d))
        (evaluation_proj Y ((dgPointsMap f).app _ d)) := by
  refine (cancel_mono ((underlying (modProj ((dgPoints.algebra X).app _ d))).ι ≫
    (Mod ((dgPoints.algebra X).app _ d)).ι)).1 ?_
  refine (Category.assoc _ _ _).trans ?_
  refine ((congrArg (underlyingPullback f ≫ ·) (InfinityCat.underlyingMap_ι_assoc _ _ _)).trans
    ?_).trans (InfinityCat.underlyingMap_ι_assoc _ (evaluation_proj Y _) _).symm
  have h : underlyingPullback f ≫ (underlying (qcohProj X)).ι =
      (underlying (qcohProj Y)).ι ≫ pullback f := Subcomplex.lift_ι _ _
  exact ((Category.assoc _ _ _).symm.trans ((eq_whisker h _).trans (Category.assoc _ _ _))).trans
    (congrArg ((underlying (qcohProj Y)).ι ≫ ·) (pullback_evaluation_ι f d))

/-- Pullback keeps unit values. -/
theorem hasUnitValues_underlyingPullback (f : X ⟶ Y) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : HasUnitValues x) : HasUnitValues ((underlyingPullback f).app _ x) := by
  intro d
  obtain ⟨i⟩ := hx ((dgPointsMap f).app _ d)
  have h := fun v => ConcreteCategory.congr_hom
    (NatTrans.congr_app (underlyingPullback_comp_evaluation f d) (op ⦋0⦌)) v
  rw [← underlyingPullback_structureSheaf f]
  exact ⟨eqToIso (congrArg LeftClass.hoObj (h x)) ≪≫ i ≪≫
    (eqToIso (congrArg LeftClass.hoObj (h (structureSheaf Y)))).symm⟩

/-- Pullback of sheaves up to homotopy keeps the class of those with unit values. -/
theorem exists_hasUnitValues_sheafPullback (f : X ⟶ Y) {M : qcohHo.obj (op Y)}
    (h : ∃ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌, HasUnitValues x ∧ Nonempty (SSet.hoObj x ≅ M)) :
    ∃ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      HasUnitValues x ∧ Nonempty (SSet.hoObj x ≅ (sheafPullback f).obj M) := by
  obtain ⟨x, hx, ⟨i⟩⟩ := h
  have e : sheafPullback f = (hoFunctor.map (underlyingPullback f)).toFunctor := rfl
  have i' := (sheafPullback f).mapIso i
  refine ⟨(underlyingPullback f).app _ x, hasUnitValues_underlyingPullback f hx, ⟨?_ ≪≫ i'⟩⟩
  exact eqToIso ((congrArg (fun F => F.obj (SSet.hoObj x)) e).trans rfl).symm

end Values

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The de Rham prestack of the spectrum, as a functor of the algebra. -/
abbrev deRhamSpec : (CommAlgCat.{u} k)ᵒᵖ ⥤ Prestack k :=
  algSpec (CommRingCat.of k) ⋙ Scheme.schemePoints (CommRingCat.of k) ⋙ deRhamOfFunctor

/-- Isomorphic to a sheaf with unit values. -/
abbrev IsUnitValued (B : Type u) [CommRing B] [Algebra k B] (M : AlgSheaves (deRhamSpec k) B) :
    Prop :=
  ∃ x : (Prestack.QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k B))) : SSet.{u + 1}) _⦋0⦌,
    HasUnitValues x ∧ Nonempty (SSet.hoObj x ≅ M)

/-- Pullback keeps the class of sheaves with unit values. -/
theorem isUnitValued_algPullback (B B' : Type u) [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] [Algebra B B'] [IsScalarTower k B B'] (M : AlgSheaves (deRhamSpec k) B)
    (h : IsUnitValued B M) : IsUnitValued B' ((algPullback (deRhamSpec k) B B').obj M) := by
  exact exists_hasUnitValues_sheafPullback
    ((deRhamSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B B')).op) h

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hT : InfinityCat.IsEquivalence (toAnimated k))

/-- The equivalence of a localisation of complexes commutes with shifts. -/
theorem nonempty_shift_iso_of_isLocalizationAt {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    [IsGrothendieckAbelian.{u} A] [HasDerivedCategory.{u} A] {C : SSet.{u + 1}}
    (hC : IsStableCategory C) {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    {E : DerivedCategory A ⥤ hoFunctor.obj C}
    (hE : Nonempty (DerivedCategory.Q ⋙ E ≅
      nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map L)))
    (K : DerivedCategory A) (n : ℤ) :
    Nonempty (E.obj (K⟦n⟧) ≅ (shiftFunctor (SatakeTheory.StableHomotopy hC) n).obj (E.obj K)) := by
  obtain ⟨e⟩ := hE
  let := suspensionHasShift hC
  let K₀ := DerivedCategory.Q.objPreimage K
  let i : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
  let j : DerivedCategory.Q.obj (K₀⟦n⟧) ≅ (DerivedCategory.Q.obj K₀)⟦n⟧ :=
    (DerivedCategory.Q.commShiftIso n).app K₀
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n _ _).1
    (isShift_app_of_derived_iso.{u, u} hC hL j)
  exact ⟨E.mapIso ((shiftFunctor _ n).mapIso i.symm ≪≫ j.symm) ≪≫ e.app _ ≪≫ a.symm ≪≫
    (shiftFunctor (hoFunctor.obj C) n).mapIso ((e.app K₀).symm ≪≫ E.mapIso i)⟩

/-- A functor on the derived category of modules over the operators that extends the crystals of
the sections of complexes at the points of finite type. -/
def ExtendsCrystalSections {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (E : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      AlgSheaves (deRhamSpec k) R) : Prop :=
  ∃ c : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
      Prestack.QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))),
    AreNaturallyEquivalent
      (c ≫ restrictSchemeDeRham (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))))
      (SmoothCrystals.PointModels.crystalSections
        (SmoothCrystals.PointModels.isResolved_standard k R) ≫
          restrictFiniteType k R) ∧
    Nonempty (DerivedCategory.Q ⋙ E ≅
      nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map c))

theorem ExtendsCrystalSections.of_iso {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    {E E' : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      AlgSheaves (deRhamSpec k) R} (h : ExtendsCrystalSections E) (e : E ≅ E') :
    ExtendsCrystalSections E' :=
  h.imp fun _ hc => ⟨hc.1, hc.2.map fun i => Functor.isoWhiskerLeft _ e.symm ≪≫ i⟩

open SmoothCrystals in
attribute [local instance] functionsModule in
include hT in
/-- The equivalences with modules over the operators, chosen for all algebras, and what they
satisfy. -/
theorem exists_crystalEquivalences :
    ∃ E : ∀ (R : Type u) [CommRing R] [Algebra k R],
        DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ AlgSheaves (deRhamSpec k) R,
      (∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
        (_ : CoordinateSystem k R (Fin n)), (E R).IsEquivalence) ∧
      (∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
        [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
        (_ : CoordinateSystem k A (Fin n)) (_ : CoordinateSystem k B (Fin d)),
          ∃ (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
              DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
            (_ : G.CommShift ℤ) (_ : G.IsTriangulated)
            (_ : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) G)
            (e : G.obj (DerivedCategory.freeObject (differentialOperators k A)) ≅
              transferObject k A B),
            (∀ r : differentialOperators k A,
              G.map ((DerivedCategory.singleFunctor _ 0).map
                  (FilteredAlgebra.rightScalar (MulOpposite.op r))) ≫ e.hom =
                e.hom ≫ (DerivedCategory.singleFunctor _ 0).map (DifferentialFrame.transferAction
                  (differentialOperators k B) (transferOperators k A B) (MulOpposite.op r))) ∧
            Nonempty (DerivedCategory.Q ⋙ G ≅
              (CochainComplex.SemifreeResolution.functor (differentialOperators k A) ⋙
                (SmoothCrystals.inverseImage k A B).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
                  DerivedCategory.Q) ∧
            Nonempty (G ⋙ E B ≅ E A ⋙ algPullback (deRhamSpec k) A B)) ∧
      (∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.Smooth k B] {d : ℕ}
        (_ : CoordinateSystem k B (Fin d)) (M : AlgSheaves (deRhamSpec k) B), IsUnitValued B M →
          ∃ N : ModuleCat.{u} (differentialOperators k B), Module.Finite B N ∧
            Nonempty ((E B).obj ((DerivedCategory.singleFunctor _ 0).obj N) ≅ M)) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
        (_ : CoordinateSystem k R (Fin n))
        (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (m : ℤ),
          Nonempty ((E R).obj (K⟦m⟧) ≅ (shiftFunctor (SatakeTheory.StableHomotopy
            (Prestack.isStableCategory_qcoh _)) m).obj ((E R).obj K))) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
        (_ : CoordinateSystem k R (Fin n)) {m : ℤ}
        {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
        (f : (DerivedCategory.singleFunctor _ m).obj
          (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) ⟶ K) (a : k),
          (E R).map (a • f) = (E R).map f ≫ SatakeTheory.sectionScalar _ a) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
        (_ : CoordinateSystem k R (Fin n)), ExtendsCrystalSections (E R) := by
  classical
  have key : ∀ (R : Type u) [CommRing R] [Algebra k R],
      ∃ E : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
          AlgSheaves (deRhamSpec k) R,
        ∀ [Algebra.Smooth k R] {n : ℕ} (_ : CoordinateSystem k R (Fin n)),
          ∃ c : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
              Prestack.QCoh (schemeDeRham
                ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))),
            E.IsEquivalence ∧
            AreNaturallyEquivalent
              (c ≫ restrictSchemeDeRham
                (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))))
              (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
                restrictFiniteType k R) ∧
            Nonempty (DerivedCategory.Q ⋙ E ≅
              nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map c)) ∧
            ∀ (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (m : ℤ),
              Nonempty (E.obj (K⟦m⟧) ≅ (shiftFunctor (SatakeTheory.StableHomotopy
                (Prestack.isStableCategory_qcoh _)) m).obj (E.obj K)) := by
    intro R _ _
    by_cases h : Algebra.Smooth k R ∧ ∃ n : ℕ, Nonempty (CoordinateSystem k R (Fin n))
    · obtain ⟨hs, n, ⟨c⟩⟩ := h
      obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
      have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
      have := isSeparated_algSpec (CommAlgCat.of k R)
      obtain ⟨E, c, hE, hc, hQ, hL⟩ := exists_derivedCategory_equivalence_schemeDeRham σ
        (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))) hT
      exact ⟨E, fun _ => ⟨c, hE, hc, hQ, nonempty_shift_iso_of_isLocalizationAt _ hL hQ⟩⟩
    · exact ⟨(Functor.const _).obj (SSet.hoObj (Prestack.structureSheaf _)),
        fun {_} {_} c => absurd ⟨inferInstance, _, ⟨c⟩⟩ h⟩
  choose E hE using key
  refine ⟨E, fun R _ _ _ n c => (hE R c).choose_spec.1, ?_, ?_,
    fun R _ _ _ n c => (hE R c).choose_spec.2.2.2, fun R _ _ _ n c _ _ f a => ?_,
    fun R _ _ _ n c => ⟨_, (hE R c).choose_spec.2.1, (hE R c).choose_spec.2.2.1⟩⟩
  · intro A B _ _ _ _ _ _ _ _ n d cA cB
    obtain ⟨a, -, ha, ⟨ea⟩, -⟩ := hE A cA
    obtain ⟨b, -, hb, ⟨eb⟩, -⟩ := hE B cB
    have := locallyOfFiniteType_algSpec (CommAlgCat.of k B)
    have := isSeparated_algSpec (CommAlgCat.of k B)
    exact exists_inverseImage_crystals
      (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)))) (𝟙 _)
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (structureMap k A B)).op)
      ((Category.id_comp _).trans (Category.comp_id _).symm) hT ha ea hb eb
  · intro B _ _ _ d cB M hM
    obtain ⟨x, hx, ⟨i⟩⟩ := hM
    obtain ⟨b, -, hb, eb, -⟩ := hE B cB
    obtain ⟨σ, _, _, _, _⟩ := cB.exists_formallyEtale
    have := locallyOfFiniteType_algSpec (CommAlgCat.of k B)
    have := isSeparated_algSpec (CommAlgCat.of k B)
    obtain ⟨N, hN, ⟨j⟩⟩ := exists_finite_single_iso_schemeDeRham (σ := σ)
      (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)))) hT hb eb hx
    exact ⟨N, hN, ⟨j.symm ≪≫ i⟩⟩
  · obtain ⟨b, -, hb, eb, -⟩ := hE R c
    obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
    have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
    have := isSeparated_algSpec (CommAlgCat.of k R)
    exact map_smul_freeObject σ
      (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))) hT hb eb f a

include hT in
/-- **A sheaf with unit values has a shriek image** along a map of smooth algebras with
coordinates. -/
theorem exists_isUniversalArrowTo_deRhamPullback {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth k A]
    [Algebra.Smooth k B] {n d : ℕ} (cA : CoordinateSystem k A (Fin n))
    (cB : CoordinateSystem k B (Fin d)) {M : AlgSheaves (deRhamSpec k) B} (hM : IsUnitValued B M) :
    ∃ (N : AlgSheaves (deRhamSpec k) A) (η : M ⟶ (algPullback (deRhamSpec k) A B).obj N),
      (algPullback (deRhamSpec k) A B).IsUniversalArrowTo η := by
  obtain ⟨E, hE, hG, hN, -⟩ := exists_crystalEquivalences hT
  obtain ⟨N, _, ⟨i⟩⟩ := hN B cB M hM
  obtain ⟨G, _, _, _, e, he, -, ⟨eK⟩⟩ := hG A B cA cB
  let := SmoothCrystals.functionsModule N
  obtain ⟨S, η₀, hη₀, -, -⟩ := cA.exists_shriek_of_finite cB G e he N
    fun b m => (SmoothCrystals.mulOperator_smul N b m).symm
  have := hE A cA
  have := hE B cB
  exact ⟨_, i.inv ≫ (E B).map η₀ ≫ eK.hom.app S,
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_iff eK η₀).2 hη₀)⟩

include hT in
/-- **Base change of shriek images along smooth maps.** -/
theorem isKeptUniversalAlong_deRham {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B]
    {n d : ℕ} (cA : CoordinateSystem k A (Fin n)) (cB : CoordinateSystem k B (Fin d))
    {M : AlgSheaves (deRhamSpec k) B} (hM : IsUnitValued B M) {N : AlgSheaves (deRhamSpec k) A}
    {η : M ⟶ (algPullback (deRhamSpec k) A B).obj N}
    (hη : (algPullback (deRhamSpec k) A B).IsUniversalArrowTo η) {A₂ B₂ : Type u} [CommRing A₂]
    [Algebra k A₂] [CommRing B₂] [Algebra k B₂] [Algebra A A₂] [IsScalarTower k A A₂]
    [Algebra A₂ B₂] [IsScalarTower k A₂ B₂] [Algebra B B₂] [IsScalarTower k B B₂] [Algebra A B₂]
    [IsScalarTower A A₂ B₂] [IsScalarTower A B B₂] [Algebra.IsPushout A A₂ B B₂]
    [Algebra.Smooth A A₂] {n₂ d₂ : ℕ} (cA₂ : CoordinateSystem k A₂ (Fin n₂))
    (cB₂ : CoordinateSystem k B₂ (Fin d₂)) :
    IsKeptUniversalAlong (deRhamSpec k) A B A₂ B₂ η := by
  obtain ⟨E, hE, hG, hN, -⟩ := exists_crystalEquivalences hT
  refine isKeptUniversal_of_smooth_of_derived (deRhamSpec k) E hE hG IsUnitValued
    (fun B B' _ _ _ _ _ _ M => isUnitValued_algPullback B B' M) ?_ cA cB hM hη cA₂ cB₂
  intro B _ _ _ d cB M hM
  obtain ⟨N, _, ⟨i⟩⟩ := hN B cB M hM
  let := SmoothCrystals.functionsModule N
  have hs : ∀ (b : B) (m : N), b • m = cB.differentialFrame.coeff b • m :=
    fun b m => (SmoothCrystals.mulOperator_smul N b m).symm
  exact ⟨_, fun P _ _ _ hP => cB.prop_shift_single_of_finite N hs 0 P hP,
    ⟨(E B).mapIso ((shiftFunctorZero _ ℤ).app _) ≪≫ i⟩,
    fun A _ _ _ _ _ n cA G _ _ _ e he =>
      cB.exists_shriek_shift_of_finite N hs 0 cA G e he⟩

end DerivedGeometry

end
