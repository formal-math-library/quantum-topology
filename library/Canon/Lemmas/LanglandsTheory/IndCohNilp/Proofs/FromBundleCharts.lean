import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.FromPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuasiSmoothFromBundleChart
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.ZeroLocus
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpConical

/-!
# The nilpotent support theorem from bundle charts, kernel-light

With charts of bundles for the group and its parabolic subgroups, local systems are presented as
a zero locus; if the cone is closed, the theorem on nilpotent singular support follows.
These are kernel-light forms of the lemmas of
`Canon.Lemmas.LanglandsSpectral.ICN.Proofs.FromBundleCharts`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 10 and 11.1.

## Main results

* `LanglandsTheory.KoszulCharts.indCoh_nilpotentSupport_of_isClosed`:
  the theorem, given a closed cone.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ClassicalLanglands ClassicalLanglands.BunG
open DerivedGeometry.Prestack

namespace LanglandsTheory.KoszulCharts

open LanglandsSpectral

/-- **Ind-coherent sheaves with nilpotent singular support**, given that the nilpotent cone is
closed. -/
theorem indCoh_nilpotentSupport_of_isClosed (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    (hclosed : ∀ (BG : DerivedGeometry.Prestack k) (η : classifyingPoints k H ⟶ BG.obj),
      IsClassifyingStack k H η → ∀ y, IsClosed (nilpotentSupport X H η y)) :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS := localSystems X BG
      let N := nilpotentSupport X H η
      let C := supportedCoherent LS N
      let Q' := rightOrthogonal (QCoh LS : SSet.{u + 1}) (connectiveSheaves LS)
      (∀ x, IsPerfectObject LS x → x ∈ C.obj (op ⦋0⦌)) ∧
      (SSet.IsStableCategory (C : SSet.{u + 1}) ∧ SSet.IsRightExact C.ι ∧
        SSet.IsLeftExact C.ι ∧ SSet.IsIdempotentComplete (C : SSet.{u + 1})) ∧
      IsTStructure (QCoh LS : SSet.{u + 1}) (connectiveSheaves LS) Q' ∧
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j) ∧
      (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints LS : SSet.{u + 1}))
          (i : (supportedModules LS N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj LS N) q i) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j →
        (∃ Ψ : I ⟶ (QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ ∧ AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
        (∀ Ψ : I ⟶ (QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ → AreEquivalentFunctors (j ≫ Ψ) C.ι →
          let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves LS}
          let Q := rightOrthogonal I P
          IsTStructure I P Q ∧ ∀ n : ℤ, IsEquivalenceBetween Ψ (coconnectiveUpTo I Q (-n))
            (coconnectiveUpTo (QCoh LS : SSet.{u + 1}) Q' (-n))) ∧
        ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints LS : SSet.{u + 1}))
          (i : (supportedModules LS N : SSet.{u + 1}) ⟶ Z),
          IsFibrewiseIndCompletion.{u} (supportedModulesProj LS N) q i →
          let L := coCartesianSections q (fst (smoothPoints LS : SSet.{u + 1}) Δ[0])
          ∃ Θ : (C : SSet.{u + 1}) ⟶ (L : SSet.{u + 1}),
            Θ ≫ L.ι ≫ fst _ _ =
                MonoidalClosed.curry (supportedRestriction LS N ≫ i) ∧
              ∃ E : I ⟶ (L : SSet.{u + 1}),
                InfinityCat.IsEquivalence E ∧ AreEquivalentFunctors (j ≫ E) Θ := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ :=
    exists_bundleChart_of_closedSubgroup X (BialgHom.id k H) Function.surjective_id hμ
  refine indCoh_nilpotentSupport_of_presentation k X H hG fun BG η hη => ?_
  have hZ := (localSystems_presentation_of_bundleChart P hη hP hfields).1
  have hY := hZ.isQuasiSmoothStack
  exact ⟨hY, hZ.isArtinStack.2.1, isConicalSupportCondition_nilpotentSupport X
    (isEquivalence_toAnimated k) hY
    (fun H' _ _ π Z' η' hπ hη' => isQuasiSmoothStack_localSystems_parabolic X hG
      H' π Z' η' hπ hη')
    (hclosed BG η hη), exists_isIndCompletion_of_zeroLocus hZ⟩

end LanglandsTheory.KoszulCharts

end
