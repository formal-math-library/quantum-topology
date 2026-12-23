import Canon.LanglandsStatement.SpectralLocalisation.Proofs.Reduction
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripColimit

/-!
# Spectral localisation from the counits of evaluation and forgetting

The round trips in the fully faithfulness input of spectral localisation go through the colimit
of the `Rep_I` and the functor out of it.  Both drop out: it suffices that, at each sheaf `d` on
local systems, the counit of `ev^* ⊣ ev_*` followed by that of `pr_! ⊣ pr^*` exhibits `d` as the
colimit of the `pr_! ev_I^* ev_{I,*} pr_I^* d` (Gaitsgory, *Outline of the proof of the geometric
Langlands conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.spectralLocalisation_of_counits`: the reduction.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsSpectral

open InfinityCat.MapEdge

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- **Spectral localisation from the counits.** -/
theorem spectralLocalisation_of_counits
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh (localSystems X BG) : SSet.{u + 1})
        (Prestack.quasicategory_qcoh _) ∧
      (∀ I, @InfinityCat.IsPresentable.{u} ((spreadSheaves X BG).obj I)
        (quasicategory_spreadSheaves X BG I)) ∧
      (∀ I, ∃ r : (⟨(sheavesWithTuples X BG).obj I, quasicategory_sheavesWithTuples X BG I⟩ :
            SSet.QCat.{u + 1}) ⟶
          ⟨(spreadSheaves X BG).obj I, quasicategory_spreadSheaves X BG I⟩,
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
          ((evaluationTransformation X BG).app I) :
            (⟨(spreadSheaves X BG).obj I, quasicategory_spreadSheaves X BG I⟩ :
              SSet.QCat.{u + 1}) ⟶
              ⟨(sheavesWithTuples X BG).obj I, quasicategory_sheavesWithTuples X BG I⟩) r) ∧
        SSet.PreservesSmallColimits.{u} r.hom) ∧
      (∀ [Quasicategory (restrictionFamily (spreadSheaves X BG))]
        [Quasicategory (restrictionFamily (sheavesWithTuples X BG))]
        [Quasicategory ((Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⊗ surjectionBase.{u})]
        [Quasicategory (Prestack.QCoh (localSystems X BG) : SSet.{u + 1})]
        (P : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩)
        (adjP : InfinityCat.Adjunction P (ObjectProperty.homMk (forgetPullback X BG))),
        P.hom ≫ snd _ surjectionBase.{u} = restrictionFamily.proj (sheavesWithTuples X BG) →
        adjP.unit ≫ restrictionFamily.proj (sheavesWithTuples X BG) =
          fst _ Δ[1] ≫ restrictionFamily.proj (sheavesWithTuples X BG) →
        ∀ (e' : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨restrictionFamily (spreadSheaves X BG), inferInstance⟩)
        (adj : InfinityCat.Adjunction (ObjectProperty.homMk (evaluationPullback X BG)) e'),
        e'.hom ≫ restrictionFamily.proj (spreadSheaves X BG) =
          restrictionFamily.proj (sheavesWithTuples X BG) →
        ∀ (d : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
          (c : surjectionBase.{u} ⊗ Δ[1] ⟶ (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}))
          (c₀ : ι₀ ≫ c = lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X BG ≫
            e'.hom ≫ evaluationPullback X BG ≫ P.hom ≫ fst _ surjectionBase.{u})
          (c₁ : ι₁ ≫ c = SSet.const d),
          cls (f := lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X BG ≫
              e'.hom ≫ evaluationPullback X BG ≫ P.hom ≫ fst _ surjectionBase.{u})
              (g := lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X BG ≫
                P.hom ≫ fst _ surjectionBase.{u})
              ((lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X BG) ▷ Δ[1] ≫
                adj.counit ≫ P.hom ≫ fst _ surjectionBase.{u})
              (by simp [ι₀_comp_assoc, reassoc_of% adj.ι₀_counit])
              (by simp [ι₁_comp_assoc, reassoc_of% adj.ι₁_counit]) ≫
            cls (g := SSet.const d) (lift (SSet.const d) (𝟙 surjectionBase.{u}) ▷ Δ[1] ≫
                adjP.counit ≫ fst _ surjectionBase.{u})
              (by simp [ι₀_comp_assoc, reassoc_of% adjP.ι₀_counit])
              (by simp [ι₁_comp_assoc, reassoc_of% adjP.ι₁_counit]) =
            cls c c₀ c₁ → IsColimitCocone c d)) :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
    let LS : SSet.{u + 1} := Prestack.QCoh (localSystems X BG)
    let pRep := restrictionFamily.proj (spreadSheaves X BG)
    let pLS := restrictionFamily.proj (sheavesWithTuples X BG)
    ∃ (_ : LS.Quasicategory) (_ : (LS ⊗ surjectionBase.{u}).Quasicategory)
      (_ : (restrictionFamily (sheavesWithTuples X BG)).Quasicategory)
      (P : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨LS ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint pLS (snd LS surjectionBase.{u})
        (ObjectProperty.homMk (forgetPullback X BG)) P ∧
      ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X BG) ⟶ C.obj),
        IsFamilyColimit.{u} pRep j ∧
        ∃ L : C ⟶ (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}),
          SSet.PreservesSmallColimits.{u} L.hom ∧
          AreNaturallyEquivalentOver (snd LS surjectionBase.{u})
            (lift (j ≫ L.hom) pRep) (evaluationPullback X BG ≫ P.hom) ∧
          ∃ R : (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ C,
            Nonempty (InfinityCat.Adjunction L R) ∧ InfinityCat.IsFullyFaithful R.hom ∧
              SSet.PreservesSmallColimits.{u} R.hom := by
  refine spectralLocalisation_of_inputs X H fun BG η hη => ?_
  obtain ⟨h₁, h₂, h₃, hpt⟩ := hBG BG η hη
  refine ⟨h₁, h₂, h₃, fun P hP C j _ L e' adj he' hL => ?_⟩
  obtain ⟨-, hP', adjP, hu⟩ := hP
  have hLS : Quasicategory (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) :=
    Prestack.quasicategory_qcoh _
  obtain ⟨b₀, hb₀, hb₁, hb⟩ := exists_colimitCocones_counits adj.counit adj.ι₀_counit
    adj.ι₁_counit adjP.counit adjP.ι₀_counit adjP.ι₁_counit
    (hpt P adjP hP' hu e' adj he')
  obtain ⟨b, hb₀', hb₁', hb'⟩ := exists_colimitCocones_roundTrip hL hb₀ hb₁ hb
  exact ⟨b, by rw [hb₀', lift_fst]; rfl, hb₁', hb'⟩

end LanglandsSpectral
