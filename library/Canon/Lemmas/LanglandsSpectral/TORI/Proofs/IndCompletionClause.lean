import Canon.ClassicalLanglands.Curve
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.NoRoots
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.ZeroSectionPerfect
import Canon.Lemmas.LanglandsStatement.LanglandsForTori.Proofs.IndCompletionClauses
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup

/-!
# For a torus ind-coherent sheaves with nilpotent support are quasi-coherent

The global nilpotent cone of the dual torus is the zero section, so once the local systems form a
perfect quasi-smooth stack every colimit-preserving extension of the inclusion of the coherent
sheaves with nilpotent support to an Ind-completion is an equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsSpectral.langlandsForTori_indCompletion_of_perfect`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  AlgebraicGeometry DerivedGeometry LanglandsStatement HopfAlgebra

namespace LanglandsSpectral

/-- **Langlands for tori, the spectral side**, from local systems of the dual torus forming a
perfect quasi-smooth stack: an Ind-completion of the coherent sheaves with nilpotent support with
its functor to quasi-coherent sheaves exists, and every such functor is an equivalence. -/
theorem langlandsForTori_indCompletion_of_perfect (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (P : HopfAlgebra.Pinning k H Λ) (Hd : Type u) [CommRing Hd]
    [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hT : Function.Injective P.torus) {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η)
    (hLS : Prestack.IsQuasiSmoothStack (localSystems X BG))
    (hperf : Prestack.IsPerfectArtinStack (localSystems X BG)) :
    let LS := localSystems X BG
    let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
    (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
      IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
        AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
    ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
      IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
        AreEquivalentFunctors (j ≫ Ψ) C.ι → InfinityCat.IsEquivalence Ψ := by
  obtain ⟨r, ⟨e⟩⟩ := Pd.toBorelTorus.exists_bialgEquiv_of_injective
    (hdual.injective_torus (BorelTorus.roots_eq_empty_of_injective hT) hGd)
  dsimp only
  rw [nilpotentSupport_eq_zeroSectionCondition X (isEquivalence_toAnimated k) hη hLS e]
  have hC := isIndCompletion_supportedCoherent_of_isPerfectArtinStack hLS hperf
  refine ⟨⟨_, _, 𝟙 _, hC, ?_, ?_⟩, fun I j Ψ hj hΨ h => hj.isEquivalence_of_natEquiv hC hΨ h⟩
  · intro K _ p c hc
    rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp, rfl, hc⟩
  · rw [Category.comp_id]
    exact ⟨Iso.refl _⟩

end LanglandsSpectral

end
