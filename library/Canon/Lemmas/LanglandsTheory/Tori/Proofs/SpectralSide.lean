import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.FromBundleCharts
import Canon.Lemmas.LanglandsStatement.LanglandsForTori.Proofs.IndCompletionClauses

/-!
# Langlands for tori: the spectral side

For a connected reductive group the stack of local systems is presented as a zero locus by a chart
of bundles, so it is quasi-smooth and its coherent sheaves with conical support glue from the
smooth affines over it.  With these two facts the spectral clauses of Langlands for tori hold:
every colimit-preserving extension to an Ind-completion of the inclusion of the coherent sheaves
with nilpotent singular support is an equivalence.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 10 and 11.2.6.

## Main results

* `LanglandsTheory.isQuasiSmoothStack_localSystems_and_sections`
* `LanglandsTheory.langlandsForTori_spectralSide`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
open DerivedGeometry.Prestack

namespace LanglandsTheory

/-- The stack of local systems of a connected reductive group is quasi-smooth, and for a conical
support condition the Ind-completion of its coherent sheaves with that support is the category of
coCartesian sections of the fibrewise Ind-completion over the smooth affines. -/
theorem isQuasiSmoothStack_localSystems_and_sections (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] {BG : DerivedGeometry.Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) :
    IsQuasiSmoothStack (localSystems X BG) ∧
      ∀ N : SupportCondition (localSystems X BG),
        IsConicalSupportCondition (localSystems X BG) N →
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints (localSystems X BG) : SSet.{u + 1}))
        (i : (supportedModules (localSystems X BG) N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj (localSystems X BG) N) q i →
        ∃ Θ : (supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶
            (coCartesianSections q (fst (smoothPoints (localSystems X BG) : SSet.{u + 1})
              Δ[0]) : SSet.{u + 1}),
          Θ ≫ (coCartesianSections q (fst (smoothPoints (localSystems X BG) :
              SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
              MonoidalClosed.curry (supportedRestriction (localSystems X BG) N ≫ i) ∧
            IsIndCompletion.{u} Θ := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ :=
    exists_bundleChart_of_closedSubgroup X (BialgHom.id k H) Function.surjective_id hμ
  have hZ := (localSystems_presentation_of_bundleChart P hη hP hfields).1
  exact ⟨hZ.isQuasiSmoothStack, hZ.exists_isIndCompletion⟩

/-- **Langlands for tori, the spectral side**: for a torus a classifying stack of the dual torus
exists and, for any, an Ind-completion of the coherent sheaves with nilpotent singular support on
its local systems has a colimit-preserving functor to quasi-coherent sheaves extending the
inclusion, and every such functor is an equivalence. -/
theorem langlandsForTori_spectralSide (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (P : HopfAlgebra.Pinning k H Λ) (Hd : Type u) [CommRing Hd]
    [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hT : Function.Injective P.torus) :
    (∃ (BG : DerivedGeometry.Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
      IsClassifyingStack k Hd η) ∧
    ∀ (BG : DerivedGeometry.Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
      IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ QCoh LS),
        IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
          AreEquivalentFunctors (j ≫ Ψ) C.ι → InfinityCat.IsEquivalence Ψ := by
  have h := fun (BG : DerivedGeometry.Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj)
    (hη : IsClassifyingStack k Hd η) =>
      isQuasiSmoothStack_localSystems_and_sections k X Hd hGd hη
  have hA := isEquivalence_toAnimated k
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k Hd hA
  obtain ⟨r, ⟨e⟩⟩ := Pd.toBorelTorus.exists_bialgEquiv_of_injective
    (hdual.injective_torus (BorelTorus.roots_eq_empty_of_injective hT) hGd)
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ?_⟩
  obtain ⟨hY, hsec⟩ := h BG η hη
  dsimp only
  rw [nilpotentSupport_eq_zeroSectionCondition X hA hη hY e]
  have hC := isIndCompletion_supportedCoherent_zeroSectionCondition hY
    (isArtinStack_localSystems X hGd BG η hη).2.1
    (hsec _ (isConicalSupportCondition_zeroSection _
      (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra))
  refine ⟨⟨_, _, 𝟙 _, hC, ?_, ?_⟩, fun I j Ψ hj hΨ h => hj.isEquivalence_of_natEquiv hC hΨ h⟩
  · intro K _ p c hc
    rw [SSet.MapsToColimit, Category.comp_id]
    exact ⟨c, by simp, rfl, hc⟩
  · rw [Category.comp_id]
    exact ⟨Iso.refl _⟩

end LanglandsTheory

end
