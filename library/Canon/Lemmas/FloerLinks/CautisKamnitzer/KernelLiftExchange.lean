/-
The underived transform of a sheaf on total complexes.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.SquaresLift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorTwist
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPushforward
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalCommShift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorTransform

/-!
# The underived transform of a sheaf, on total complexes

The transform on complexes of a sheaf in degree zero maps to the total complexes of its underived
transform, which have a twist; the shift isomorphism of a transform is the one natural in the
kernel.  These are the data with which lifts of kernels are shown to exchange dots.

## Main definitions and results

* `FloerLinks.fourierMukai_commShiftIso_hom_app`
* `FloerLinks.toTotalTransform`, `FloerLinks.isIso_Q_map_toTotalTransform`
* `FloerLinks.totalTwist`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace FloerLinks

section Shift

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- The shift isomorphism of a transform is the one natural in the kernel. -/
theorem fourierMukai_commShiftIso_hom_app (s : ℤ) (K : DerivedCategory (X.prod Y).Modules)
    (A : DerivedCategory X.Modules) :
    (((fourierMukai X Y).obj K).commShiftIso s).hom.app A =
      ((fourierMukaiObjectShiftIso s X Y).hom.app K).app A := by
  show ((derivedPullback (Map.fst X Y) ⋙ ((derivedExternalProduct (X.prod Y) (X.prod Y)).flip.obj K ⋙
    derivedPullback (Map.diagonal (X.prod Y))) ⋙ derivedPushforwardSnd X Y).commShiftIso s).hom.app A = _
  simp only [Functor.commShiftIso_comp_hom_app, derivedExternalProduct_flip_commShiftIso_hom_app]
  simp [fourierMukaiObjectShiftIso, Functor.transformCommIso, derivedTensorShiftLeftIso]
  simp only [← Functor.map_comp_assoc]
  refine congrArg (fun t => (derivedPushforwardSnd X Y).map t ≫ _) ?_
  simp only [Functor.map_comp, Category.assoc]
  rfl

variable (P : (X.prod Y).Modules)

/-- The transform on complexes of a sheaf in degree zero maps to the totalisation of its underived
transform. -/
def toTotalTransform :
    (fourierMukaiComplex X Y).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj P) ⟶
      AlternatingCech.totalOn ((Map.fst X Y).pullTensor P ⋙
        sndSystem GradedRingDiagram.chartPos fun hS h => GradedRingDiagram.chartPos_mono hS h)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι) :=
  toPullTensorTransform X Y P ≫ (AlternatingCech.totalOnPrecompIso _ _ _).hom

/-- It is an isomorphism of derived categories at complexes bounded above of modules flat on
every open. -/
theorem isIso_Q_map_toTotalTransform (M : CochainComplex X.Modules ℤ) (k : ℤ)
    (hM : ∀ q, k < q → Limits.IsZero (M.X q)) (hflat : ∀ q, IsOpenwiseFlat (M.X q)) :
    IsIso (DerivedCategory.Q.map ((toTotalTransform X Y P).app M)) := by
  have := isIso_Q_map_toPullTensorTransform X Y P M k hM hflat
  rw [toTotalTransform, NatTrans.comp_app, Functor.map_comp]
  infer_instance

variable (m : ℤ)

/-- The twist of the underived transform, on total complexes. -/
abbrev totalTwist :
    (X.twist m).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        AlternatingCech.totalOn ((Map.fst X Y).pullTensor P ⋙
          sndSystem GradedRingDiagram.chartPos fun hS h => GradedRingDiagram.chartPos_mono hS h)
          (AlternatingCech.isUpperFamily_nonemptyFamily ι) ⟶
      AlternatingCech.totalOn ((Map.fst X Y).pullTensor P ⋙
          sndSystem GradedRingDiagram.chartPos fun hS h => GradedRingDiagram.chartPos_mono hS h)
          (AlternatingCech.isUpperFamily_nonemptyFamily ι) ⋙
        (Y.twist m).mapHomologicalComplex (ComplexShape.up ℤ) :=
  AlternatingCech.systemTrans (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (composeSquares (pullTensorTwistIso (Map.fst X Y) P m)
      (twistSndSystemIso m GradedRingDiagram.chartPos
        fun hS h => GradedRingDiagram.chartPos_mono hS h)).hom

end Shift

end FloerLinks

end
