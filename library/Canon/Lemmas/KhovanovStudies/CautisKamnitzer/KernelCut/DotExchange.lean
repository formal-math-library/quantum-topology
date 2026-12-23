/-
Kernels with lifts exchange dots.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.Theta
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.OpenwiseFlatComplexes
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPushforward
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelCut.TotalOnTransform
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelCut.DerivedSteps
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelCut.InnerTwist
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelModels.RowExchanges
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelShift.Dots
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelShift.ExternalRight
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelLift.TransformLift

/-!
# Kernels with lifts exchange dots

The four steps of the transform of a kernel are induced by functors of complexes whose squares of
twists correspond to those of the derived steps, and the augmentation of the first three keeps
twists.  So the transform of a sheaf with a lift in two directions carries the dot of the one to
that of the other at bounded coherent objects.

## Main results

* `KhovanovStudies.KernelCut.map_obstruction_fourierMukai`
* `KhovanovStudies.KernelCut.exchangesDots_of_isKernelLift`
-/

noncomputable section

open CategoryTheory Category Limits ComplexShape AlgebraicGeometry GradedRingDiagram CautisKamnitzer
open KhovanovStudies.KernelTransform
open KhovanovStudies.KernelLift
open KhovanovStudies.KernelModels (ExchangesDots)

namespace KhovanovStudies.KernelCut

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (P : (X.prod Y).Modules) (m : ℤ)

variable {B' C' : Type*} [Category* B'] [Abelian B'] [Category* C'] [Abelian C']
  {𝔗 : SquareZeroThickening (CochainComplex X.Modules ℤ) B'}
  {𝔖 : SquareZeroThickening (CochainComplex Y.Modules ℤ) C'}

/-- The shift isomorphism of a transform is the one natural in the kernel. -/
theorem fourierMukai_commShiftIso (s : ℤ) (K : DerivedCategory (X.prod Y).Modules)
    (A : DerivedCategory X.Modules) :
    (((fourierMukai X Y).obj K).commShiftIso s).hom.app A =
      ((fourierMukaiObjectShiftIso s X Y).hom.app K).app A :=
  commShiftIso_transform (q := derivedPullback (Map.fst X Y))
    (E := derivedExternalProduct (X.prod Y) (X.prod Y))
    (Δ := derivedPullback (Map.diagonal (X.prod Y))) (π := derivedPushforwardSnd X Y) s
    (derivedTensorShiftLeftIso (X.prod Y) s) (fun x => by
      rw [KernelShift.derivedExternalProduct_flip_commShiftIso_hom_app]
      simp only [derivedTensorShiftLeftIso]
      rfl) A

set_option maxHeartbeats 1000000 in
/-- **A transform whose underived form lifts to two thickenings exchanges their obstructions**, at
the objects of complexes bounded above of modules flat on every open. -/
theorem map_obstruction_fourierMukai
    (L : SquareZeroThickening.Lift 𝔗 𝔖) (𝔠 : 𝔗.Cover) (𝔠' : 𝔖.Cover)
    (e : DerivedCategory.Q ⋙ X.derivedTwist m ≅ 𝔗.T ⋙ DerivedCategory.Q)
    (e' : DerivedCategory.Q ⋙ Y.derivedTwist m ≅ 𝔖.T ⋙ DerivedCategory.Q)
    (hT : 𝔗.T = (X.twist m).mapHomologicalComplex (up ℤ))
    (hT' : 𝔖.T = (Y.twist m).mapHomologicalComplex (up ℤ))
    (hG : L.G = AlternatingCech.totalOn ((Map.fst X Y).pullTensor P ⋙
      sndSystem GradedRingDiagram.chartPos fun hS h => GradedRingDiagram.chartPos_mono hS h)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι))
    (htw : HEq L.twist (AlternatingCech.systemTrans (AlternatingCech.isUpperFamily_nonemptyFamily ι)
      (composeSquares (pullTensorTwistIso (Map.fst X Y) P m)
        (twistSndSystemIso m GradedRingDiagram.chartPos
          fun hS h => GradedRingDiagram.chartPos_mono hS h)).hom))
    (he : HEq e (X.twist m).mapDerivedCategoryFactors)
    (he' : HEq e' (Y.twist m).mapDerivedCategoryFactors)
    (hW : ∀ M, (∀ q, IsOpenwiseFlat (M.X q)) → 𝔖.IsFlat (L.G'.obj (𝔠.presentation M).W))
    {A : DerivedCategory X.Modules} (hA : isBoundedCoherent X A) :
    ((fourierMukai X Y).obj (DerivedCategory.Q.obj
          ((HomologicalComplex.single _ (up ℤ) 0).obj P))).map
        ((𝔠.obstruction (X.derivedTwist m) e).app A) ≫
      ((fourierMukaiObjectTwistShiftIso 2 m X Y).hom.app (DerivedCategory.Q.obj
          ((HomologicalComplex.single _ (up ℤ) 0).obj P))).app A =
    (𝔠'.obstruction (Y.derivedTwist m) e').app (((fourierMukai X Y).obj (DerivedCategory.Q.obj
      ((HomologicalComplex.single _ (up ℤ) 0).obj P))).obj A) := by
  obtain ⟨M, k, hk, -, hflat, ⟨i⟩⟩ := exists_openwiseFlat_complex hA
  rw [fourierMukaiObjectTwistShiftIso_hom_app_app, ← fourierMukai_commShiftIso]
  exact (map_obstruction_transform_totalOn
    (q' := derivedPullback (Map.fst X Y))
    (E' := derivedExternalProduct (X.prod Y) (X.prod Y))
    (Δ' := derivedPullback (Map.diagonal (X.prod Y)))
    (a := (HomologicalComplex.single (X.prod Y).Modules (up ℤ) 0).obj P)
    (σV := (((X.prod Y).prod (X.prod Y)).twist m).mapDerivedCategoryFactors)
    (T := X.twist m) (T₁ := (X.prod Y).twist m) (H := Y.twist m)
    (S := sndSystem (X := X) (Y := Y) GradedRingDiagram.chartPos
      fun hS h => GradedRingDiagram.chartPos_mono hS h)
    (𝔗 := 𝔗) (𝔖 := 𝔖)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (pullbackInduced (Map.fst X Y))
    (externalInduced (X.prod Y) _) (pullbackInduced (Map.diagonal (X.prod Y)))
    (externalRightIso _)
    (e₂ := (derivedExternalProductFlipIso (X.prod Y) _).hom)
    (externalInduced_comp (X.prod Y) _)
    (twistTotalisationBarIso (Map.fst X Y) m).hom (externalTotalTwistLeft (Z := X.prod Y) m).hom
    (twistTotalisationBarIso (Map.diagonal (X.prod Y)) m).hom
    (derivedTwistPullbackIso (Map.fst X Y) m)
    (KernelShift.externalTwistLeftIso (X.prod Y) (X.prod Y) m)
    (derivedTwistPullbackIso (Map.diagonal (X.prod Y)) m)
    (derivedTensorTwistLeftIso (X.prod Y) m)
    (fun x => tensorTwist_hom_app (X.prod Y) m x _)
    (corresponds_pullback (Map.fst X Y) m) (corresponds_external (X.prod Y) _ m)
    (corresponds_pullback (Map.diagonal (X.prod Y)) m)
    (pullTensorTwistIso (Map.fst X Y) P m)
    (twistSndSystemIso m GradedRingDiagram.chartPos
      fun hS h => GradedRingDiagram.chartPos_mono hS h)
    (FloerLinks.augmentThreeSteps (Linear.RightModule.barToTensor (Map.fst X Y).bimodule)
      (totalModuleIso (externalProduct (X.prod Y) (X.prod Y)) P)
      (Linear.RightModule.barToTensor (Map.diagonal (X.prod Y)).bimodule)
      ((Map.fst X Y).diagonalPullTensorIso P))
    (pullTensorAugmentation_twist (Map.fst X Y) P m M)
    (QuasiIsoApp.intro (quasiIso_pullTensorAugment (Map.fst X Y) P M k
      (fun q hq => M.isZero_of_isStrictlyLE k q hq) hflat) :)
    L 𝔠 𝔠' e e' hT hT' hG htw he he' (𝔠.presentation M) (hW M hflat) i :)

end Transform

section Lift

open AlgebraicGeometry GradedRingDiagram IsPrincipalThickening

variable {P Q : Type} [Preorder P] [Preorder Q] {W A : GradedRingDiagram P}
  {W' A' : GradedRingDiagram Q} {app : ∀ U, W.ring U →ₐ[ℂ] A.ring U} {η : ∀ U, W.ring U} {m : ℤ}
  (hη : IsPrincipalThickening app η m) {app' : ∀ U, W'.ring U →ₐ[ℂ] A'.ring U}
  {η' : ∀ U, W'.ring U} (hη' : IsPrincipalThickening app' η' m) {ι : Type} [LinearOrder ι]
  {I : Finset (Finset ι)} (hI : AlternatingCech.IsUpperFamily I)
  {Z Z' : Type*} [Category* Z] [Preadditive Z] [Category* Z'] [Preadditive Z']
  {F : A.Modules ⥤ Z} [F.Additive] {F' : W.Modules ⥤ Z'} [F'.Additive]
  [PreservesFiniteColimits F'] {S : Z ⥤ Finset ι ⥤ A'.Modules} [S.Additive]
  {S' : Z' ⥤ Finset ι ⥤ W'.Modules} [S'.Additive]
  [∀ s, PreservesFiniteColimits (S' ⋙ (evaluation (Finset ι) W'.Modules).obj s)]
  {σ : Z ⥤ Z'} {T : Z ⥤ Z} {T' : Z' ⥤ Z'} (e : hη.comorphism.directImage ⋙ F' ≅ F ⋙ σ)
  (g : σ ⋙ S' ≅ S ⋙ (Functor.whiskeringRight _ _ _).obj hη'.comorphism.directImage)
  (t : A.twist m ⋙ F ≅ F ⋙ T) (r : T ⋙ S ≅ S ⋙ (Functor.whiskeringRight _ _ _).obj (A'.twist m))
  (t' : W.twist m ⋙ F' ≅ F' ⋙ T')
  (r' : T' ⋙ S' ≅ S' ⋙ (Functor.whiskeringRight _ _ _).obj (W'.twist m)) (δ : T' ⟶ 𝟭 Z')
  (hδ : ∀ M, F'.map (hη.actNatTrans.app M) = t'.hom.app M ≫ δ.app (F'.obj M))
  (hr : ∀ Y s, (S'.map (δ.app Y)).app s =
    (r'.hom.app Y).app s ≫ hη'.actNatTrans.app ((S'.obj Y).obj s))
  (v : σ ⋙ T' ⟶ T ⋙ σ)
  (h₁ : ∀ M : A.Modules,
    CategoryStruct.comp (X := F'.obj ((W.twist m).obj (hη.comorphism.directImage.obj M)))
        (Y := F'.obj (hη.comorphism.directImage.obj ((A.twist m).obj M)))
        (Z := σ.obj (T.obj (F.obj M)))
        (F'.map ((hη.comorphism.twistImage m).hom.app M))
        (CategoryStruct.comp (Y := σ.obj (F.obj ((A.twist m).obj M)))
          (e.hom.app ((A.twist m).obj M)) (σ.map (t.hom.app M))) =
      CategoryStruct.comp (Y := T'.obj (F'.obj (hη.comorphism.directImage.obj M)))
        (t'.hom.app (hη.comorphism.directImage.obj M))
        (CategoryStruct.comp (Y := T'.obj (σ.obj (F.obj M)))
          (T'.map (e.hom.app M)) (v.app (F.obj M))))
  (h₂ : ∀ Y : Z, S'.map (v.app Y) ≫ g.hom.app (T.obj Y) ≫
      ((Functor.whiskeringRight _ _ _).obj hη'.comorphism.directImage).map (r.hom.app Y) =
    r'.hom.app (σ.obj Y) ≫
      ((Functor.whiskeringRight _ _ _).obj (W'.twist m)).map (g.hom.app Y) ≫
        Functor.whiskerLeft (S.obj Y) (hη'.comorphism.twistImage m).hom)

/-- The functor of the lift of two squares. -/
theorem squaresLift_G : (hη.squaresLift hη' hI e g t r t' r' δ hδ hr v h₁ h₂).G =
    AlternatingCech.totalOn (F ⋙ S) hI := rfl

/-- The twist of the lift of two squares. -/
theorem squaresLift_twist : HEq (hη.squaresLift hη' hI e g t r t' r' δ hδ hr v h₁ h₂).twist
    (AlternatingCech.systemTrans hI (composeSquares t r).hom) := HEq.rfl

end Lift

/-- A property of kernels kept by isomorphisms passes to the two spellings of degree zero. -/
theorem singleFunctor_of_Q {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (Φ : DerivedCategory C → Prop) (hΦ : ∀ {K L : DerivedCategory C}, (K ≅ L) → Φ K → Φ L) (P : C)
    (h : Φ (DerivedCategory.Q.obj ((HomologicalComplex.single C (up ℤ) 0).obj P))) :
    Φ ((DerivedCategory.singleFunctor C 0).obj P) :=
  hΦ ((DerivedCategory.singleFunctorIsoCompQ C 0).app P).symm h

section Core

variable {w : Fin 2 → ℤ} {N a b : ℕ} {ha : a < N} {hb : b < N} {c : Fin a → ℂ} {c' : Fin b → ℂ}
  {P : (chartPair ha hb 2 w).Modules} {Pt : (deformedPair ha hb c c' 2 w).Modules}
  {p : Pt ⟶ (deformedProductImage ha hb c c' 2 w).directImage.obj P}

/-- **A sheaf with a lift in two directions exchanges their dots** at bounded coherent objects, as
a kernel in degree zero. -/
theorem exchangesDots_of_isKernelLift (hP : IsKernelLift ha hb c c' 2 w p)
    {A : DerivedCategory (chartDiagram ha.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ExchangesDots w ha hb ((DerivedCategory.singleFunctor _ 0).obj P) c c' A :=
  letI := wordOrder a
  singleFunctor_of_Q (C := ((chartDiagram ha.le 2 w).prod (chartDiagram hb.le 2 w)).Modules)
    (fun K => ExchangesDots w ha hb K c c' A)
    (fun f h => KernelShift.exchangesDots_of_iso h f) P
    (map_obstruction_fourierMukai (chartDiagram ha.le 2 w) (chartDiagram hb.le 2 w) P (-2)
      (transformLift ha hb c c' 2 w hP)
      ((deformedFreeCover ha c 2 w).mapComplexes (up ℤ))
      ((deformedFreeCover hb c' 2 w).mapComplexes (up ℤ))
      (deformedTwistFactors ha c 2 w) (deformedTwistFactors hb c' 2 w) rfl rfl
      (squaresLift_G ..) (squaresLift_twist ..)
      HEq.rfl HEq.rfl
      (fun _ _ => isFlat_transformLift ha hb c c' 2 w hP fun _ => isOpenwiseFlat_freeCover _)
      hA)

end Core

end KhovanovStudies.KernelCut

end
