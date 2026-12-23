import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.QuasiSmoothClauses
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Uniqueness
import Canon.ClassicalLanglands.Curve
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.NoRoots
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup

/-!
# Langlands for tori: ind-coherent sheaves with nilpotent support are quasi-coherent

For a torus the zero section is the global nilpotent cone, and on a quasi-smooth stack the
quasi-coherent sheaves are the Ind-completion of the coherent sheaves supported there.  So every
colimit-preserving extension of their inclusion to an Ind-completion is an equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, the case of a torus.

## Main results

* `DerivedGeometry.Prestack.isIndCompletion_supportedCoherent_zeroSectionCondition`
* `LanglandsStatement.langlandsForTori_indCompletion_of_geometry`: the first clauses of Langlands
  for tori, from the geometry of the stack of local systems.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  AlgebraicGeometry
open CobordismGeneral.Localisation

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- On a quasi-smooth stack whose sections clause holds for the zero section, the quasi-coherent
sheaves are the Ind-completion of the coherent sheaves supported there. -/
theorem isIndCompletion_supportedCoherent_zeroSectionCondition (hY : IsQuasiSmoothStack Y)
    (hΔ : HasAffineDiagonal Y.proj)
    (hsec : ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y (zeroSectionCondition Y) : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y (zeroSectionCondition Y)) q i →
      ∃ Θ : (supportedCoherent Y (zeroSectionCondition Y) : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y (zeroSectionCondition Y) ≫ i) ∧
          IsIndCompletion.{u} Θ) :
    IsIndCompletion.{u} (supportedCoherent Y (zeroSectionCondition Y)).ι := by
  have hA := hY.isQuasiSmoothAlgebra
  have := quasicategory_smoothPoints Y
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  exact isIndCompletion_supportedCoherent_zeroSection Y
    (descends_smoothPoints Y
      (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y
        (hY.isArtinStack hΔ)))
    (zeroSectionCondition Y) (isConicalSupportCondition_zeroSection Y hft hA)
    (zeroSectionCondition_apply Y hft hA) hft hA
    (fun _ _ => tangentClassMap_bijective_of_smoothPoints Y hft hA) hsec

end DerivedGeometry.Prestack

namespace InfinityCat

variable {C I D J : SSet.{u + 1}} [∀ n, Small.{u} (J.obj n)]

/-- An extension along an Ind-completion of a map exhibiting an Ind-completion is an equivalence
when it preserves colimits. -/
theorem IsIndCompletion.isEquivalence_of_natEquiv {j : C ⟶ I} (hj : IsIndCompletion.{u} j)
    {f : C ⟶ D} (hf : IsIndCompletion.{u} f) {Ψ : I ⟶ D}
    (hΨ : SSet.PreservesSmallColimits.{u} Ψ) (h : SSet.NatEquiv (j ≫ Ψ) f) :
    InfinityCat.IsEquivalence Ψ := by
  obtain ⟨_, _, hI, hff, hcpt, hgen⟩ := hj
  obtain ⟨_, _, -, hff', hcpt', hgen'⟩ := hf
  exact (isEquivalence_iff_of_isFilteredExtension (fun K hK hf p => hI K hK p hf)
    (isFullyFaithful_iff.2 hff) hcpt
    (fun P hP hcl => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl)
    ⟨fun K hK p c _ hc => hΨ K hK p c hc, areNaturallyEquivalent_of_natEquiv h⟩).2
      ⟨(isFullyFaithful_iff.2 hff'), hcpt', fun P hP hcl => hgen' P (fun a => hP _ ⟨a, rfl⟩) hcl⟩

end InfinityCat

namespace LanglandsStatement

open DerivedGeometry HopfAlgebra

/-- **Langlands for tori, the spectral side**, from the geometry of the stack of local systems: a
classifying stack of the dual torus exists, and the inclusion of the coherent sheaves with
nilpotent singular support exhibits the quasi-coherent sheaves as their Ind-completion, so every
colimit-preserving extension of it is an equivalence. -/
theorem langlandsForTori_indCompletion_of_geometry (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (P : HopfAlgebra.Pinning k H Λ) (Hd : Type u) [CommRing Hd]
    [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hT : Function.Injective P.torus)
    (hLS : ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
      IsClassifyingStack k Hd η → Prestack.IsQuasiSmoothStack (localSystems X BG) ∧
        HasAffineDiagonal (localSystems X BG).proj)
    (hsec : ∀ BG : Prestack k, Prestack.IsQuasiSmoothStack (localSystems X BG) →
      ∀ N : Prestack.SupportCondition (localSystems X BG),
        Prestack.IsConicalSupportCondition (localSystems X BG) N →
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints (localSystems X BG) : SSet.{u + 1}))
        (i : (Prestack.supportedModules (localSystems X BG) N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj (localSystems X BG) N) q i →
        ∃ Θ : (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶
            (coCartesianSections q (fst (Prestack.smoothPoints (localSystems X BG) : SSet.{u + 1})
              Δ[0]) : SSet.{u + 1}),
          Θ ≫ (coCartesianSections q (fst (Prestack.smoothPoints (localSystems X BG) :
              SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
              MonoidalClosed.curry (Prestack.supportedRestriction (localSystems X BG) N ≫ i) ∧
            IsIndCompletion.{u} Θ) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
          AreEquivalentFunctors (j ≫ Ψ) C.ι → InfinityCat.IsEquivalence Ψ := by
  have hA := isEquivalence_toAnimated k
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k Hd hA
  obtain ⟨r, ⟨e⟩⟩ := Pd.toBorelTorus.exists_bialgEquiv_of_injective
    (hdual.injective_torus (BorelTorus.roots_eq_empty_of_injective hT) hGd)
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ?_⟩
  obtain ⟨hY, hΔ⟩ := hLS BG η hη
  dsimp only
  rw [nilpotentSupport_eq_zeroSectionCondition X hA hη hY e]
  have hC := Prestack.isIndCompletion_supportedCoherent_zeroSectionCondition hY hΔ
    (hsec BG hY _ (Prestack.isConicalSupportCondition_zeroSection _
      (Prestack.finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra))
  refine ⟨⟨_, _, 𝟙 _, hC, ?_, ?_⟩, fun I j Ψ hj hΨ h => hj.isEquivalence_of_natEquiv hC hΨ h⟩
  · intro K _ p c hc
    rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp, rfl, hc⟩
  · rw [Category.comp_id]
    exact ⟨Iso.refl _⟩

end LanglandsStatement

end
