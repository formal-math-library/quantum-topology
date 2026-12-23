import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LocalTwistKept

/-!
# LocallyCoCartesian edges of half-twisted crystals of a reductive group

For a connected reductive group on a smooth projective curve chains with roots form a left
fibration, tuples of crystals on the local spaces have universal pushes, and universal values keep
half twists.  So every locally coCartesian edge of half-twisted crystals has universal values.

## Main results

* `LanglandsTheory.isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive`
-/

universe u

open CategoryTheory SSet Simplicial Opposite AlgebraicGeometry Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Tuples of crystals on the local spaces of a reductive group have universal pushes.** -/
theorem hasUniversalPushes_localPoints_of_reductive
    (σ : ComposableArrows FactorisationOperad.{u + 1} 1) :
    HasUniversalPushes
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      σ :=
  hasUniversalPushes_localPoints (leftFibrations_chains hH).1
    (fun ρ => Hecke.isUniversallyLeftAdjointable_toOutputPart hH
      (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
      (exists_isHomLift_of_leftFibrations (leftFibrations_chains hH).1)
      (existsUnique_factor_of_leftFibrations (leftFibrations_chains hH).1) ρ) σ

include hH in
/-- **Every locally coCartesian edge of half-twisted crystals of a reductive group has universal
values.** -/
theorem isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive
    {e : (automorphicFamily k H X : SSet.{u + 1}) _⦋1⦌}
    (he : IsLocallyCoCartesianEdge (automorphicFamily.proj k H X) e) :
    IsUniversalLocalEdge k H X e.1 :=
  isUniversalEdge_of_isLocallyCoCartesianEdge (leftFibrations_chains hH).1 he
    (hasUniversalPushes_localPoints_of_reductive hH _) fun e' h₁ _ hu =>
      isHalfTwisted_end_of_isUniversalLocalEdge (leftFibrations_chains hH).1 e' hu (h₁.symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 ((automorphicFamily k H X : SSet.{u + 1}).δ 1 e).2)

end LanglandsTheory

end
