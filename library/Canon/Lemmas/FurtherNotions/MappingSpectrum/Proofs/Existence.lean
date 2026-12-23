import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyTransposition
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InducedFunctor
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.FurtherNotions.MappingSpectrum.RelativeInnerHom
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowFibre

/-!
# Relative inner Homs exist

Let `U` be presentable, let `D` have a functor of mapping spaces, and let `a : U × C ⟶ D` preserve
small colimits in the first variable.  The right adjoints of the functors `a (-, c)` make up a
relative inner Hom `Cᵒᵖ × D ⟶ U`.  Neither `C` nor `D` need be presentable.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.1.

## Main results

* `FurtherNotions.exists_isRelativeInnerHom_of_isLeftAdjoint`: from right adjoints of the `a (-, c)`.
* `FurtherNotions.hasSmallFillers_of_isClassifiedBySpaces`: a functor of mapping spaces makes a
  quasicategory locally small.
* `FurtherNotions.exists_isRelativeInnerHom`: for functors that preserve small colimits.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace FurtherNotions

open InfinityCat InfinityFoundations SSet.TwistedArrow

variable {U C D : SSet.{w + 1}} [Quasicategory U] [Quasicategory C] [Quasicategory D]

/-- If every functor `a (-, c)` has a right adjoint, then `a` has a relative inner Hom. -/
theorem exists_isRelativeInnerHom_of_isLeftAdjoint (a : U ⊗ C ⟶ D)
    (ha : ∀ c : C _⦋0⦌, ∃ R, IsLeftAdjoint (lift (𝟙 U) (SSet.const c) ≫ a) R) :
    ∃ m : C.op ⊗ D ⟶ U, IsRelativeInnerHom a m := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory U.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  -- the right adjoints, made up in the opposites
  let g : U.op ⊗ (C ⊗ D.op).op ⟶ D.op :=
    (U.op ◁ opFunctor.map (fst C D.op)) ≫ opTensor U C ≫ opFunctor.map a
  have hg : ∀ y : (C ⊗ D.op : SSet.{w + 1}) _⦋0⦌,
      sliceAt g y = opFunctor.map (lift (𝟙 U) (SSet.const y.1) ≫ a) := fun y => by
    simp only [sliceAt, g, Functor.map_comp, ← Category.assoc, lift_whiskerLeft, const_comp]
    rfl
  obtain ⟨V, ψ, hψ, hψu⟩ := exists_arrowFamily (f := snd C D.op) (g := g) fun y => by
    obtain ⟨R, hR⟩ := ha y.1
    obtain ⟨u, -, -, hu⟩ := hR.op
    obtain ⟨e, -, he⟩ := hu y.2
    rw [hg]
    exact ⟨_, e, he⟩
  let m : C.op ⊗ D ⟶ U :=
    C.op ◁ toOpOp D ≫ opTensor C D.op ≫ opFunctor.map V ≫ opFunctorCompOpFunctorIso.hom.app U
  refine ⟨m, ?_⟩
  obtain ⟨χ, hχ⟩ := hψu.exists_isEquivalenceOver hψ
  let p := pullback.snd U.op.twistedDiagonal (opFunctor.map V ▷ U.op)
  let q := arrowsBetween.proj (snd C D.op) g ≫ (β_ U.op (C ⊗ D.op).op).hom
  have hp : leftFibrations p := MorphismProperty.of_isPullback
    (P := leftHornInclusions.{w + 1}.rlp) (IsPullback.of_hasPullback _ _)
    (TwistedArrow.leftFibrations_twistedDiagonal _)
  have hq : leftFibrations q :=
    (MorphismProperty.cancel_right_of_respectsIso leftHornInclusions.{w + 1}.rlp _ _).2
      leftFibrations_arrowsBetween
  obtain ⟨e, he⟩ := hχ.exists_symm hp hq
  -- the exchange of the ends
  let κ : (U ⊗ C).op ⊗ D ⟶ (C ⊗ D.op).op ⊗ U.op :=
    lift (lift (fst _ _ ≫ opFunctor.map (snd U C)) (snd _ _ ≫ toOpOp D) ≫ opTensor C D.op)
      (fst _ _ ≫ opFunctor.map (fst U C))
  have hD := (IsPullback.of_hasPullback D.twistedDiagonal (opFunctor.map a ▷ D)).paste_horiz
    (isPullback_flipIso_inv D)
  have eD : opFunctor.map a ▷ D ≫ lift (snd D.op D ≫ toOpOp D) (fst D.op D) =
      (κ ≫ (β_ U.op (C ⊗ D.op).op).inv) ≫
        lift (snd _ _ ≫ opFunctor.map (snd C D.op)) g := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [κ, Category.assoc, lift_fst, whiskerRight_snd_assoc, braiding_inv_snd_assoc,
        lift_fst_assoc]
      rw [opTensor_snd, lift_snd]
    · simp only [κ, g, Category.assoc, lift_snd, whiskerRight_fst, lift_braiding_inv_assoc,
        lift_whiskerLeft_assoc]
      rw [opTensor_fst, lift_fst]
      rfl
  rw [eD] at hD
  have hU := (IsPullback.of_hasPullback U.twistedDiagonal (relativeHomEnds m)).paste_horiz
    (isPullback_flipIso_inv U)
  have eU : relativeHomEnds m ≫ lift (snd U.op U ≫ toOpOp U) (fst U.op U) =
      κ ≫ opFunctor.map V ▷ U.op := by
    have hV : opFunctor.map V ≫ opFunctorCompOpFunctorIso.hom.app U ≫ toOpOp U =
        opFunctor.map V :=
      (congrArg (opFunctor.map V ≫ ·) (Iso.hom_inv_id_app opFunctorCompOpFunctorIso U)).trans
        (Category.comp_id _)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [κ, m, relativeHomEnds, Category.assoc, whiskerRight_fst, lift_fst, lift_snd_assoc,
        lift_fst_assoc]
      rw [hV]
      rfl
    · simp only [κ, relativeHomEnds, Category.assoc, lift_snd, whiskerRight_snd, lift_fst]
  rw [eU] at hU
  have hJ := (IsPullback.of_right (h₁₁ := pullback.lift _ (pullback.snd _ _ ≫ κ ≫ _)
      (hD.w.trans (Category.assoc _ _ _).symm)) (by rw [pullback.lift_fst]; exact hD)
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)).paste_horiz
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := arrowsBetween.proj (snd C D.op) g) (f := q)
        (g := (β_ U.op (C ⊗ D.op).op).hom) ⟨Category.id_comp _⟩)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hJ
  have hK := IsPullback.of_right (h₁₁ := pullback.lift _ (pullback.snd _ _ ≫ κ)
    (hU.w.trans (Category.assoc _ _ _).symm)) (by rw [pullback.lift_fst]; exact hU)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  exact he.exists_of_isPullback hq hp hJ hK

/-- A quasicategory with a functor of mapping spaces is locally small. -/
theorem hasSmallFillers_of_isClassifiedBySpaces {k : D.op ⊗ D ⟶ kanComplexNerve.{w}}
    (hk : IsClassifiedBySpaces (twistedDiagonal D) k) : HasSmallFillers.{w} D := by
  refine hasSmallFillers_of_homSpace fun x y => ?_
  have : KanComplex (homSpace D x y) := kanComplex_homSpace_of_quasicategory x y
  let b : (D.op ⊗ D : SSet.{w + 1}) _⦋0⦌ := (opObjEquiv.symm x, y)
  obtain ⟨hp, χ, hχ⟩ := hk
  obtain ⟨e, he⟩ := hχ.exists_symm hp (leftFibrations_classifiedFibration_proj k)
  obtain ⟨φ, ψ, h₁, h₂⟩ := SatakeTheory.exists_isHomotopyEquivalence_mapSpace
    (IsPullback.of_hasPullback (twistedDiagonal D)
      (lift (SSet.const (opObjEquiv.symm x)) (SSet.const y) : Δ[0] ⟶ D.op ⊗ D))
  obtain ⟨i⟩ := SatakeTheory.ClassifiedFibration.exists_iso_fibre k b
  refine hasSmallCells_of_isWeakEquivalence (hasSmallSimplices_kanComplexNerve.small_homSpace
    kanComplexNerve.point (k.app _ b)) (i.inv ≫ leftFibrations.onFibre e he.1 (SSet.const b) ≫ ψ)
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 ?_)
  exact (HigherCat.isWeakEquivalence_of_isIso i.inv).comp ((he.isWeakEquivalence_onFibre _).comp
    (HigherCat.isWeakEquivalence_of_homotopyInverse ψ φ (Quot.sound h₂) (Quot.sound h₁)))

/-- **Relative inner Homs exist.** -/
theorem exists_isRelativeInnerHom (hU : InfinityCat.IsPresentable.{w} U)
    {k : D.op ⊗ D ⟶ kanComplexNerve.{w}}
    (hk : IsClassifiedBySpaces (twistedDiagonal D) k) (a : U ⊗ C ⟶ D)
    (ha : ∀ c : C _⦋0⦌, PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const c) ≫ a)) :
    ∃ m : C.op ⊗ D ⟶ U, IsRelativeInnerHom a m := by
  refine exists_isRelativeInnerHom_of_isLeftAdjoint a fun c => ?_
  let U' : SSet.QCat.{w + 1} := ⟨U, inferInstance⟩
  let D' : SSet.QCat.{w + 1} := ⟨D, inferInstance⟩
  obtain ⟨R, hR⟩ := exists_isLeftAdjoint_of_overObjects
    (ObjectProperty.homMk (lift (𝟙 U) (SSet.const c) ≫ a) : U' ⟶ D') fun d =>
      exists_isStronglyFinal_overObjects hU (hasSmallFillers_of_isClassifiedBySpaces hk)
        (lift (𝟙 U) (SSet.const c) ≫ a) ((preservesSmallColimits_iff _).1 (ha c)) d
  exact ⟨R.hom, hR⟩

end FurtherNotions
