import Canon.Lemmas.DerivedGeometry.PerfectStacks.AmpleGeneration
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AmpleDetection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AmpleSheafCoordinates
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientPerfectStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSheaves
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf
import Canon.Lemmas.LanglandsStatement.RankOne.PointLineBundle
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SkyscraperUnits

/-!
# Inverse powers of an ample line bundle as a detecting family

On a prestack with affine diagonal, a finite affine open cover and a line bundle that is ample on
the classical points, the inverses of the powers of the bundle have shifts detecting zero sheaves.
They are invertible with the unit as value at every rational point, and their pullbacks keep both
properties and detect along a left adjoint whose right adjoint reflects zero objects, as that of
an affine map does.  These are the generators of the comparison of comonads for the Fourier
transform in rank one.

## Main results

* `DerivedGeometry.PerfectStacks.exists_detecting_invertible`: the family.
* `DerivedGeometry.PerfectStacks.exists_detecting_invertible_of_adjunction`: the family upstairs.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace DerivedGeometry.PerfectStacks

open Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- A sheaf with the algebra as module at a point has the unit as monoidal value there. -/
theorem nonempty_value_iso_unit_of_pointValue {X : Prestack k}
    (hY : IsSymmetricMonoidal (qcohProj X)) {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : (dgPoints.algebra X).app _ z = algebraVertex S) {M : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (i : (hoFunctor.map (Prestack.pointValue hS)).toFunctor.obj (hoObj M) ≅
      hoObj (unitObject S)) :
    Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj (homotopyClass hY M)) := by
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨K, hK, ⟨eK⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hS
  have := hK
  exact ⟨K.preimageIso (k₁ ≪≫ i.symm ≪≫ (hoFunctor.map (Prestack.pointValue hS)).toFunctor.mapIso
    (LC.asEquivalence.unitIso.app _) ≪≫ (eK.app _).symm)⟩

/-- A line bundle has the unit as value at a rational point. -/
theorem IsRationalPoint.nonempty_value_iso_unit {X : Prestack k}
    (hY : IsSymmetricMonoidal (qcohProj X)) {L : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle X L) {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hz : IsRationalPoint z) :
    Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj (homotopyClass hY L)) := by
  let S := algebraOf ((dgPoints.algebra X).app _ z)
  have hS : (dgPoints.algebra X).app _ z = algebraVertex S := CoherentNerve.eq_ofNerve_zero _
  obtain ⟨σ, x, hx, -, hσx⟩ := hz.exists_point hS
  have := quasicategory_dgAlgebra k
  have hP := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Prestack.point k)
  obtain ⟨i⟩ := nonempty_iso_structureSheaf_point _ (hL.pullback σ)
  have ho : IsTensorOf (qcohProj (Prestack.point k)) ![] (structureSheaf (Prestack.point k)).1 :=
    (congrArg (fun v => IsTensorOf (qcohProj (Prestack.point k)) v _)
      (funext fun i => i.elim0)).mp
      ((isUnitVertex_structureSheaf_point k).isTensorOf_const hP.isCoCartesianFibration 0)
  obtain ⟨io⟩ : Nonempty (homotopyClass hP (structureSheaf (Prestack.point k)) ≅ 𝟙_ _) :=
    Operators.nonempty_iso_unit_of_isTensorOf (C := qcohTensorCategory (Prestack.point k) hP) ho
      (underlyingColour (C := qcohTensorCategory (Prestack.point k) hP)
        (structureSheaf (Prestack.point k))).2
  obtain ⟨iU⟩ := nonempty_pointValue_iso_unit hP hx
    (Functor.Monoidal.εIso (evaluationColours hP x) ≪≫
      (evaluationColours hP x).mapIso io.symm)
  refine nonempty_value_iso_unit_of_pointValue hY hS ?_
  let e : (hoFunctor.map (Prestack.pointValue hS)).toFunctor ≅
      (hoFunctor.map (underlyingPullback σ)).toFunctor ⋙
        (hoFunctor.map (Prestack.pointValue hx)).toFunctor :=
    eqToIso ((congrArg (fun F => (hoFunctor.map F).toFunctor)
      (underlyingPullback_comp_pointValue σ hx hσx hS).symm).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  exact e.app (hoObj L) ≪≫ (hoFunctor.map (Prestack.pointValue hx)).toFunctor.mapIso i ≪≫ iU

/-- **Inverse powers of an ample line bundle detect.**  They are invertible, are units at the
rational points, and their shifts detect zero sheaves. -/
theorem exists_detecting_invertible {X : Prestack k} (hY : IsSymmetricMonoidal (qcohProj X))
    (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {L : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleOnClassicalPoints X L) :
    ∃ s : ℕ → (QCoh X : SSet.{u + 1}) _⦋0⦌,
      (∀ n, ∃ N, Nonempty (homotopyClass hY (s n) ⊗ N ≅ 𝟙_ _)) ∧
      (∀ n z, IsRationalPoint z →
        Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj (homotopyClass hY (s n)))) ∧
      ∀ Z : hoFunctor.obj (QCoh X : SSet.{u + 1}),
        (∀ n m (y : (QCoh X : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh X : SSet.{u + 1}) m (s n) y →
          Subsingleton (hoObj y ⟶ Z)) → IsZero Z := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hT := isEquivalence_toAnimated k
  let DX := qcohMonoidal hm X
  have hX := isPerfectStack_of_hasFiniteAffineOpenCover X hdiag hcov
  have hst : SSet.IsStableCategory (underlyingSSet DX) := isStableCategory_qcoh X
  have := hst.quasicategory
  obtain ⟨_, _, _, _, _, φ, -, hd⟩ := exists_isTriangulated_hoFunctor (underlyingSSet DX) hst
  obtain ⟨_, _, _, _, _, _, _, LX, _, hLX, hLt, hXt, hcop, hJ, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (C := DX) (isCocomplete_qcoh X)
      (fun _ h => preservesColimitsInEachVariable_qcoh_of_field hm X h) hst.exists_zero φ hd
  have := hLt
  have := hXt
  have := hcop
  have := hJ
  have : LX.IsEquivalence := hLX ▸ isEquivalence_underlyingToColours DX
  let CX := Colours (isOperatorCategory_homotopyIndex DX)
  let _ : ∀ M : CX, (tensorLeft M).CommShift ℤ := fun M =>
    Functor.CommShift.ofIso (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ
  have : ∀ M : CX, (tensorLeft M).IsTriangulated := fun M =>
    have := Functor.CommShift.ofIso_compatibility
      (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ
    Functor.isTriangulated_of_iso (BraidedCategory.tensorLeftIsoTensorRight M).symm
  have : ∀ M : CX, PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (tensorLeft M) := fun M =>
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M).symm
  obtain ⟨A⟩ := nonempty_ampleCoordinates_schemeChartSheaves hY hT hdiag φ LX hLX hcov hL
  let P := linePower (homotopyClass hY L)
  obtain ⟨L', ⟨eL⟩⟩ : ∃ L', Nonempty (homotopyClass hY L ⊗ L' ≅ 𝟙_ CX) := by
    obtain ⟨-, L', -, t, h, h₁⟩ := id hL.1
    obtain ⟨w, -, e, he, hpe⟩ := id h₁
    have := (isStronglyCocartesian_edgeClass (C := DX) (FinPtd.fold.{u + 1} 0) e he
      hpe).toIsHomLift
    have ht := IsHomLift.codomain_eq (homotopyIndex DX.proj) (FinPtd.fold.{u + 1} 0)
      (edgeClass DX e)
    obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf (C := DX) (x := L) (y := L') h ht
    obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf (C := DX) h₁ ht
    exact ⟨_, ⟨a.symm ≪≫ b⟩⟩
  choose N hN using exists_linePower_inverse eL
  let W := fun n => LX.objPreimage (N n)
  let eW : ∀ n, homotopyClass hY (W n).as.as ≅ N n := fun n =>
    eqToIso (congrArg (fun F => F.obj (W n)) hLX.symm) ≪≫ LX.objObjPreimageIso (N n)
  have hone := hX.factorsFiniteSums_of_exactPairing hm LX hLX (𝟙_ CX) (𝟙_ CX)
  refine ⟨fun n => (W n).as.as, fun n => ⟨P n, ⟨whiskerRightIso (eW n) _ ≪≫ β_ _ _ ≪≫
    (hN n).some⟩⟩, fun n z hz => ?_, fun Z hZ => ?_⟩
  · let E := evaluationColours hY z
    obtain ⟨j⟩ := hz.nonempty_value_iso_unit hY hL.1
    have hp : ∀ m, Nonempty (E.obj (P m) ≅ 𝟙_ _) := by
      intro m
      induction m with
      | zero => exact ⟨(Functor.Monoidal.εIso E).symm⟩
      | succ m ih =>
        obtain ⟨i⟩ := ih
        exact ⟨(Functor.Monoidal.μIso E _ _).symm ≪≫ (j.symm ⊗ᵢ i) ≪≫ λ_ _⟩
    obtain ⟨i⟩ := hp n
    exact ⟨Functor.Monoidal.εIso E ≪≫ E.mapIso (hN n).some.symm ≪≫
      (Functor.Monoidal.μIso E _ _).symm ≪≫ whiskerRightIso i _ ≪≫ λ_ _ ≪≫
        E.mapIso (eW n).symm⟩
  · refine IsZero.of_full_of_faithful_of_isZero LX Z
      (A.isZero_of_sections (fun a _ => isUnit_two_schemeRing _) hone fun n m x => ?_)
    let V := N n
    let e : V ⊗ P n ≅ 𝟙_ CX := β_ _ _ ≪≫ (hN n).some
    have : (tensorLeft V).IsEquivalence :=
      isEquivalence_tensorLeft_of_tensorIso e (hN n).some
    let g : V ⟶ (LX.obj Z)⟦m⟧ :=
      (ρ_ V).inv ≫ V ◁ x ≫ (α_ _ _ _).inv ≫ e.hom ▷ _ ≫ (λ_ _).hom
    suffices hg : g = 0 by
      refine (tensorLeft V).map_injective ?_
      rw [Functor.map_zero]
      show V ◁ x = 0
      rw [← cancel_mono ((α_ V (P n) ((LX.obj Z)⟦m⟧)).inv ≫ e.hom ▷ _ ≫ (λ_ _).hom),
        ← cancel_epi (ρ_ V).inv, zero_comp, comp_zero]
      exact hg
    obtain ⟨y, hy⟩ : ∃ y, IsShift (QCoh X : SSet.{u + 1}) (-m) (W n).as.as y :=
      ⟨((W n)⟦-m⟧).as.as, (isShift_iff φ hst (-m) _ _).2 ⟨Iso.refl _⟩⟩
    obtain ⟨iy⟩ := (isShift_iff φ hst (-m) _ y).1 hy
    have hV : ∀ f : V⟦-m⟧ ⟶ LX.obj Z, f = 0 := fun f => by
      let c : LX.obj (hoObj y) ≅ V⟦-m⟧ := LX.mapIso iy.symm ≪≫ (LX.commShiftIso (-m)).app _ ≪≫
        (shiftFunctor CX (-m)).mapIso (LX.objObjPreimageIso (N n))
      obtain ⟨f', hf'⟩ := LX.map_surjective (c.hom ≫ f)
      have hs := hZ n (-m) y hy
      rw [← cancel_epi c.hom, comp_zero, ← hf', hs.elim f' 0, Functor.map_zero]
    refine (shiftFunctor CX (-m)).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono (shiftShiftNeg (LX.obj Z) m).hom, zero_comp]
    exact hV _

/-- **The family upstairs.**  The pullbacks of inverse powers of an ample line bundle along a map
whose pullback has a right adjoint reflecting zero objects detect zero sheaves, are invertible and
are units at the rational points. -/
theorem exists_detecting_invertible_of_adjunction {U X : Prestack k} (π : U ⟶ X)
    (hU : IsSymmetricMonoidal (qcohProj U)) (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {L : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleOnClassicalPoints X L)
    {G : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh X : SSet.{u + 1})}
    (adj : (hoFunctor.map (underlyingPullback π)).toFunctor ⊣ G)
    (hG : ∀ Z, IsZero (G.obj Z) → IsZero Z) :
    ∃ s : ℕ → (QCoh X : SSet.{u + 1}) _⦋0⦌,
      (∀ n, ∃ N, Nonempty (homotopyClass hU ((underlyingPullback π).app _ (s n)) ⊗ N ≅ 𝟙_ _)) ∧
      (∀ n z, IsRationalPoint z → Nonempty (𝟙_ _ ≅
        (evaluationColours hU z).obj (homotopyClass hU ((underlyingPullback π).app _ (s n))))) ∧
      ∀ Z : hoFunctor.obj (QCoh U : SSet.{u + 1}),
        (∀ n m (y : (QCoh X : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh X : SSet.{u + 1}) m (s n) y →
          Subsingleton (hoObj ((underlyingPullback π).app _ y) ⟶ Z)) → IsZero Z := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hX := isSymmetricMonoidal_qcohProj hm X
  obtain ⟨s, hinv, hval, hdet⟩ := exists_detecting_invertible hX hdiag hcov hL
  refine ⟨s, fun n => ?_, fun n z hz => ?_, fun Z hZ => hG Z (hdet _ fun n m y hy => ?_)⟩
  · obtain ⟨N, ⟨e⟩⟩ := hinv n
    let Q := pullbackColourMap hm π
    obtain ⟨i⟩ : Nonempty (Q.obj (homotopyClass hX (s n)) ≅
        homotopyClass hU ((underlyingPullback π).app _ (s n))) :=
      ⟨((underlyingColoursIso (C := qcohTensorCategory X hX) (D := qcohTensorCategory U hU)
        (isSymMonFunctor_pullback hm π)).app (hoObj (s n))).symm⟩
    exact ⟨Q.obj N, ⟨whiskerRightIso i.symm _ ≪≫ Functor.Monoidal.μIso Q _ _ ≪≫ Q.mapIso e ≪≫
      (Functor.Monoidal.εIso Q).symm⟩⟩
  · let S := algebraOf ((dgPoints.algebra U).app _ z)
    have hS : (dgPoints.algebra U).app _ z = algebraVertex S := CoherentNerve.eq_ofNerve_zero _
    have halg : (dgPoints.algebra X).app _ ((dgPointsMap π).app _ z) =
        (dgPoints.algebra U).app _ z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra π) _) z
    have hz' : IsRationalPoint ((dgPointsMap π).app _ z) := by
      refine ⟨?_, ?_⟩
      · show ∀ i : ℤ, _
        rw [halg]
        exact hz.1
      · show Function.Bijective (algebraMap k
          (algebraOf ((dgPoints.algebra X).app _ ((dgPointsMap π).app _ z))).1.zeroHomology)
        rw [halg]
        exact hz.2
    obtain ⟨j⟩ := hval n _ hz'
    obtain ⟨i⟩ := nonempty_pointValue_iso_unit hX (halg.trans hS) j
    refine nonempty_value_iso_unit_of_pointValue hU hS ?_
    let e : (hoFunctor.map (underlyingPullback π)).toFunctor ⋙
        (hoFunctor.map (Prestack.pointValue hS)).toFunctor ≅
          (hoFunctor.map (Prestack.pointValue (halg.trans hS))).toFunctor :=
      eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
        (congrArg (fun F => (hoFunctor.map F).toFunctor)
          (underlyingPullback_comp_pointValue π hS rfl (halg.trans hS))))
    exact e.app (hoObj (s n)) ≪≫ i
  · have : Subsingleton ((hoFunctor.map (underlyingPullback π)).toFunctor.obj (hoObj y) ⟶ Z) :=
      hZ n m y hy
    exact (adj.homEquiv (hoObj y) Z).symm.injective.subsingleton

end DerivedGeometry.PerfectStacks

end
