import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocusLocality
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPartDeformations
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPresentation
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ClassifyingPostnikovLocal

/-!
# The stacks over the bundles met by a family

The stack of bundles with values in a classifying stack of an affine smooth group and the stacks
of bundles with a polar part and with a connection with poles over it are, over the bundles met by
any family, Postnikov local derived stacks.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.isPostnikovLocal_coveredPart`
* `LanglandsSpectral.exists_classifyingData`: a classifying stack is a Postnikov local derived
  stack whose fibres over ordinary algebras are torsors.
* `LanglandsSpectral.PoleChart.isDerivedStack_openParts`,
  `LanglandsSpectral.PoleChart.isPostnikovLocal_openParts`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {D W : Prestack k} (r : D.obj ⟶ W.obj)
  {ι : Type (u + 1)} (u : ι → W.points _⦋0⦌)

/-- **The part over a covered part is Postnikov local with the whole.** -/
theorem isPostnikovLocal_coveredPart (hD : IsPostnikovLocal D.obj) :
    IsPostnikovLocal (coveredPart r u).obj := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations W.property
  have h := (isCoverDetected_coveredLocus (π := animatedAlgebras.piZero k) (q := W.proj)
    (u := u)).preimage r.left
  rw [Over.w r] at h
  exact isPostnikovLocal_of_isCoverDetected D.property hD (coveredPoints_forward r u) h

end

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A classifying stack is a Postnikov local derived stack with torsors as fibres over ordinary
algebras.** -/
theorem exists_classifyingData {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) :
    IsDerivedStack BG.obj ∧ IsPostnikovLocal BG.obj ∧
      ∃ ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj,
        ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
          (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
            (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
            (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
            ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
            ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨ψ, -, hψ⟩ := exists_torsorsMap_fibrewise hT hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  exact ⟨hη.2.1, isPostnikovLocal_of_isClassifyingStack hT hη
    (isInitialOver_torsorArrows_of_finiteType hη _), ψ, hψ⟩

namespace PoleChart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) {Z : Prestack k} {ι : Type (u + 1)}
  (u : ι → (P.bundleStack Z).points _⦋0⦌)

/-- **The three stacks over the bundles met by a family are derived stacks.** -/
theorem isDerivedStack_openParts (hZ : IsDerivedStack Z.obj) :
    IsDerivedStack (P.openBundles Z u).obj ∧ IsDerivedStack (P.openPole Z u).obj ∧
      IsDerivedStack (P.openPolar Z u).obj :=
  ⟨isDerivedStack_coveredPart _ _ (isDerivedStack_diagramStack _ hZ),
    isDerivedStack_coveredPart _ _ (isDerivedStack_diagramStack _ hZ),
    isDerivedStack_coveredPart _ _ (isDerivedStack_diagramStack _ hZ)⟩

/-- **They are Postnikov local.** -/
theorem isPostnikovLocal_openParts (hZ : IsPostnikovLocal Z.obj) :
    IsPostnikovLocal (P.openBundles Z u).obj ∧ IsPostnikovLocal (P.openPole Z u).obj ∧
      IsPostnikovLocal (P.openPolar Z u).obj :=
  ⟨isPostnikovLocal_coveredPart _ _ (isPostnikovLocal_diagramStack _ hZ),
    isPostnikovLocal_coveredPart _ _ (isPostnikovLocal_diagramStack _ hZ),
    isPostnikovLocal_coveredPart _ _ (isPostnikovLocal_diagramStack _ hZ)⟩

end PoleChart

end LanglandsSpectral

end
