/-
Kernels with lifts exchange dots, from the twist of the augmentation.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.Theta
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.TransformLift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.OpenwiseFlatComplexes
import Canon.Lemmas.FloerLinks.CautisKamnitzer.ExchangeInvariance
import Canon.Lemmas.FloerLinks.CautisKamnitzer.StepsObstruction

/-!
# Kernels with lifts exchange dots, from the twist of the augmentation

If the augmentation of the transform of a sheaf to the underived transform keeps twists and the
underived transform lifts to two thickenings, then the transform carries the obstruction of a
bounded coherent object to that of its image.  So a sheaf with a lift in two directions exchanges
the dots of these directions.

## Main results

* `FloerLinks.fourierMukai_map_obstruction`
* `FloerLinks.exchangesDots_of_isKernelLift`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer

namespace FloerLinks

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (P : (X.prod Y).Modules) (m : ℤ)

attribute [local instance] fourierMukaiComplexCommShift commShift_fourierMukaiComplexNatIso

variable {B' C' : Type*} [Category* B'] [Abelian B'] [Category* C'] [Abelian C']
  {𝔗 : SquareZeroThickening (CochainComplex X.Modules ℤ) B'}
  {𝔖 : SquareZeroThickening (CochainComplex Y.Modules ℤ) C'}

set_option maxHeartbeats 1600000 in
/-- **A transform whose underived form lifts to two thickenings exchanges their obstructions**, at
the objects of complexes bounded above of modules flat on every open. -/
theorem fourierMukai_map_obstruction (hB : AugmentationKeepsTwist X Y P m)
    (L : SquareZeroThickening.Lift 𝔗 𝔖) (𝔠 : 𝔗.Cover)
    (𝔠' : 𝔖.Cover) (e : DerivedCategory.Q ⋙ X.derivedTwist m ≅ 𝔗.T ⋙ DerivedCategory.Q)
    (e' : DerivedCategory.Q ⋙ Y.derivedTwist m ≅ 𝔖.T ⋙ DerivedCategory.Q)
    (hT : 𝔗.T = (X.twist m).mapHomologicalComplex (ComplexShape.up ℤ))
    (hT' : 𝔖.T = (Y.twist m).mapHomologicalComplex (ComplexShape.up ℤ))
    (hG : L.G = AlternatingCech.totalOn ((Map.fst X Y).pullTensor P ⋙
      sndSystem GradedRingDiagram.chartPos fun hS h => GradedRingDiagram.chartPos_mono hS h)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι))
    (htw : HEq L.twist (totalTwist X Y P m))
    (he : HEq e (X.twist m).mapDerivedCategoryFactors)
    (he' : HEq e' (Y.twist m).mapDerivedCategoryFactors)
    (hW : ∀ M, (∀ q, IsOpenwiseFlat (M.X q)) → 𝔖.IsFlat (L.G'.obj (𝔠.presentation M).W))
    {A : DerivedCategory X.Modules} (hA : isBoundedCoherent X A) :
    ((fourierMukai X Y).obj (DerivedCategory.Q.obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj P))).map
        ((𝔠.obstruction (X.derivedTwist m) e).app A) ≫
      ((fourierMukaiObjectTwistShiftIso 2 m X Y).hom.app (DerivedCategory.Q.obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj P))).app A =
    (𝔠'.obstruction (Y.derivedTwist m) e').app (((fourierMukai X Y).obj (DerivedCategory.Q.obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj P))).obj A) := by
  obtain ⟨M, k, hk, -, hflat, ⟨i⟩⟩ := exists_openwiseFlat_complex hA
  rw [fourierMukaiObjectTwistShiftIso_hom_app_app, ← fourierMukai_commShiftIso_hom_app]
  have hiso := isIso_Q_map_toTotalTransform X Y P M k
    (fun q hq => M.isZero_of_isStrictlyLE k q hq) hflat
  have hiη : IsIso ((fourierMukaiComplexNatIso X Y
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj P)).hom.app M) := inferInstance
  exact map_obstruction_of_steps
    (fourierMukaiComplexNatIso X Y ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj P)).hom
    ((Map.fst X Y).pullTensorAugmentation P) (AlternatingCech.totalOnPrecompIso _ _ _).hom
    (totalTwist X Y P m) (X.twist m).mapDerivedCategoryFactors (Y.twist m).mapDerivedCategoryFactors
    _ (mapsConnectingMaps_fourierMukaiComplex X Y _) (commShift_fourierMukaiComplexNatIso X Y _)
    (fun S hS => shortExact_map_fourierMukaiComplex X Y _ hS) L 𝔠 𝔠' e e' hT hT' hG htw he he'
    (exchangesAt_transform Y m X _ M) (hB M) hiη hiso (𝔠.presentation M) (hW M hflat) i

end Transform

section Core

variable {w : Fin 2 → ℤ} {N a b : ℕ} {ha : a < N} {hb : b < N} {c : Fin a → ℂ} {c' : Fin b → ℂ}
  {P : (chartPair ha hb 2 w).Modules} {Pt : (deformedPair ha hb c c' 2 w).Modules}
  {p : Pt ⟶ (deformedProductImage ha hb c c' 2 w).directImage.obj P}

/-- **The kernel of a lift exchanges the dots of the two directions** at bounded coherent
objects, as a sheaf in degree zero. -/
theorem exchangesDots_Q_single
    (hB : letI := wordOrder a
      AugmentationKeepsTwist (chartDiagram ha.le 2 w) (chartDiagram hb.le 2 w) P (-2))
    (hP : IsKernelLift ha hb c c' 2 w p)
    {A : DerivedCategory (chartDiagram ha.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ExchangesDots w ha hb (DerivedCategory.Q.obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj P)) c c' A :=
  letI := wordOrder a
  fourierMukai_map_obstruction (chartDiagram ha.le 2 w) (chartDiagram hb.le 2 w) P (-2) hB
    (transformLift ha hb c c' 2 w hP)
    ((deformedFreeCover ha c 2 w).mapComplexes (ComplexShape.up ℤ))
    ((deformedFreeCover hb c' 2 w).mapComplexes (ComplexShape.up ℤ))
    (deformedTwistFactors ha c 2 w) (deformedTwistFactors hb c' 2 w) rfl rfl
    (by
      unfold transformLift IsPrincipalThickening.squaresLift SquareZeroThickening.squaresLift
        SquareZeroThickening.systemLift
      dsimp only)
    (by
      unfold transformLift IsPrincipalThickening.squaresLift SquareZeroThickening.squaresLift
        SquareZeroThickening.systemLift
      dsimp only
      exact HEq.rfl)
    HEq.rfl HEq.rfl
    (fun _ _ => isFlat_transformLift ha hb c c' 2 w hP fun _ => isOpenwiseFlat_freeCover _)
    hA

/-- The same with the sheaf given by the functor into degree zero. -/
theorem exchangesDots_of_isKernelLift
    (hB : letI := wordOrder a
      AugmentationKeepsTwist (chartDiagram ha.le 2 w) (chartDiagram hb.le 2 w) P (-2))
    (hP : IsKernelLift ha hb c c' 2 w p)
    {A : DerivedCategory (chartDiagram ha.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ExchangesDots w ha hb ((DerivedCategory.singleFunctor _ 0).obj P) c c' A :=
  (exchangesDots_Q_single hB hP hA).of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app P).symm

end Core

end FloerLinks

end
