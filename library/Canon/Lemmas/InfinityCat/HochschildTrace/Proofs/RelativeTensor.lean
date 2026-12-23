/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.EnvelopingAlgebra.TraceFunctor
import Canon.Lemmas.InfinityCat.HochschildTrace.Circle
import Canon.Lemmas.InfinityCat.HochschildTrace.Proofs.FamilyColimit
import Canon.Lemmas.InfinityCat.HochschildTrace.RightModule
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.RegularBimodule.TensorOpposite
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape

/-!
# The trace is a relative tensor product

The trace of an associative algebra `T` in a symmetric monoidal infinity-category is the tensor
product of the right module `T` and the left module `T` over the algebra `T ⊗ T^op`.

## Main results

* `InfinityCat.IsSelfPair.isRelativeTensorProduct_iff`
* `InfinityCat.exists_isRelativeTensorProduct_iff_isHochschildTrace`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherTheory ComparisonTheorems.IntervalAlgebra ComparisonTheorems.IntervalModules

noncomputable section

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V} {E : assocRL.{u}.1 ⟶ V}

/-- **The trace is `T ⊗_{T ⊗ T^op} T`.** -/
theorem IsSelfPair.isRelativeTensorProduct_iff [hq : IsSymmetricMonoidal q]
    (hT : IsOperadMap AssociativeCut.forgetMap q T) (h : IsSelfPair q T E)
    {X : (underlying q : SSet.{u}) _⦋0⦌} :
    ComparisonTheorems.IntervalModules.IsRelativeTensorProduct q E X ↔
      ∃ c, IsHochschildTrace q T c ∧ c.app _ barConeApex = X.1 := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hc := hq.isCoCartesianFibration
  have hE := h.isOperadMap hc hT
  let φ : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) := simplexMap
  have hφ : IsIso φ := isIso_simplexMap
  obtain ⟨k, hkq, hk₀, hk₁, hkc⟩ := h.exists_folding hT
  have hk₁ : ι₁ ≫ k = φ ≫ barFamilies ≫ E := hk₁
  have restrict {G : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ V}
      (hG : ∀ I, let e := SSet.yonedaEquiv (lift (SSet.const I) (𝟙 Δ[1]) ≫ G)
        IsCoCartesianEdge q e ∧ ∃ n, q.app _ e = (NFin.fold n).edge)
      (I : (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋0⦌) :
      let e := SSet.yonedaEquiv (lift (SSet.const I) (𝟙 Δ[1]) ≫ φ ▷ Δ[1] ≫ G)
      IsCoCartesianEdge q e ∧ ∃ n, q.app _ e = (NFin.fold n).edge := by
    rw [HoCat.component_whiskerRight]
    exact hG _
  have hend {S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})}
      {G : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ V} (hG : ι₁ ≫ G = S ≫ (underlying q).ι) :
      ι₁ ≫ φ ▷ Δ[1] ≫ G = (φ ≫ S) ≫ (underlying q).ι := by
    rw [ι₁_comp_assoc, hG, Category.assoc]
  constructor
  · rintro ⟨S, ⟨-, -, G, hG₀, hG₁, hG⟩, r, rfl, hrX⟩
    obtain ⟨c, hc₀, hcX, hγ, hcc⟩ := (hq.exists_isColimitCocone_iff_exists_isColimitOver
      isSifted_nDelta_one rfl (hend hG₁) (restrict hG)).1
        ⟨φ ▷ Δ[1] ≫ r, ι₀_comp_assoc _ _, hrX.iso_comp (asIso φ)⟩
    refine ⟨c, ⟨hq, hT, ⟨k, hkq, hk₀, hk₁.trans (Eq.trans ?_ hc₀.symm), hkc⟩, hγ, hcc⟩, hcX⟩
    rw [ι₀_comp_assoc, hG₀]
  · rintro ⟨c, ⟨-, -, ⟨k', hkq', hk₀', hk₁', hkc'⟩, hγ, hcc⟩, hcX⟩
    obtain ⟨S, hS⟩ := exists_isBarConstruction hq hE
    obtain ⟨-, -, G, hG₀, hG₁, hG⟩ := id hS
    have hD := hc.areNaturallyEquivalentOver_ends k' k (hkq'.trans hkq.symm) hkc' hkc
      (hk₀'.trans hk₀.symm ▸ CatTransfer.areNaturallyEquivalentOver_rfl _)
    have hG₀' : ι₀ ≫ φ ▷ Δ[1] ≫ G = ι₁ ≫ k := by rw [ι₀_comp_assoc, hG₀, hk₁]
    obtain ⟨H, hHq, hH₀, hH⟩ := hc.exists_coCartesian_homotopy (ι₁ ≫ k') ((φ ▷ Δ[1] ≫ G) ≫ q) (by
      rw [← Category.assoc, hG₀', Category.assoc, Category.assoc, hkq, hkq'])
    have hH₁ : (ι₁ ≫ H) ≫ q = SSet.const (NFin.pt 1) := by
      rw [Category.assoc, hHq, ← Category.assoc, hend hG₁, Category.assoc, fibre_ι_comp, comp_const]
    have hd := (Subcomplex.lift_ι _ (range_le_fibre q _ _ hH₁)).symm
    have hH' I : ∃ n, q.app _ (SSet.yonedaEquiv (lift (SSet.const I) (𝟙 Δ[1]) ≫ H)) =
        (NFin.fold n).edge := by
      rw [← component_comp, hHq]
      exact (restrict hG I).2
    obtain ⟨r, hr₀, hrX⟩ := (hq.exists_isColimitCocone_iff_exists_isColimitOver
      isSifted_nDelta_one hH₀ hd fun I => ⟨hH I, hH' I⟩).2 ⟨c, hk₁'.symm, hcX, hγ, hcc⟩
    have := quasicategory_fibre q (NFin.pt.{u} 1)
    obtain ⟨r', hr₀', hrX'⟩ := hrX.exists_of_areNaturallyEquivalent_of_apex (p' := φ ≫ S) (by
      rw [hr₀]
      refine SatakeTheory.areNaturallyEquivalent_of_fibre ?_
      rw [← hd]
      refine (congrArg (AreNaturallyEquivalentOver q _) (hend hG₁)).mp ?_
      refine hc.areNaturallyEquivalentOver_ends H _ hHq hH (fun I => (restrict hG I).1) ?_
      rw [hH₀, hG₀']
      exact hD)
    refine ⟨S, hS, inv φ ▷ Δ[1] ≫ r', ?_, hrX'.iso_comp (asIso φ).symm⟩
    rw [ι₀_comp_assoc, hr₀', IsIso.inv_hom_id_assoc]

/-- **The trace of an algebra `T` is `T ⊗_{T ⊗ T^op} T`.** There are a right and a left module over
one algebra, given together as an algebra `E` over `AssocRL`, that both are `T` as a bimodule over
itself, and the traces of `T` are the relative tensor products of the two.  The right module is
read backwards, as a left module over the opposite algebra, and so it is the opposite algebra of `T`
as a bimodule over itself. -/
theorem exists_isRelativeTensorProduct_iff_isHochschildTrace [hq : IsSymmetricMonoidal q]
    (hT : IsOperadMap AssociativeCut.forgetMap q T) :
    ∃ E, IsOperadMap assocRL.2 q E ∧
      (∃ N, IsRegularBimodule q (onIntervals hT) N ∧
        N.1 ≫ selfTensored.source _ ≫ pullback.fst _ _ =
          nerveMap TraceDouble.leftFamilies ≫ E) ∧
      (∃ N, IsRegularBimodule q (onIntervals hT.oppositeAlgebra) N ∧
        N.1 ≫ selfTensored.source _ ≫ pullback.fst _ _ =
          nerveMap (TraceDouble.leftFamilies ⋙ TraceDouble.mirror) ≫ E) ∧
      ∀ X : (underlying q : SSet.{u}) _⦋0⦌,
        ComparisonTheorems.IntervalModules.IsRelativeTensorProduct q E X ↔
          ∃ c, IsHochschildTrace q T c ∧ c.app _ barConeApex = X.1 := by
  obtain ⟨E, hE⟩ := exists_isSelfPair hq.isCoCartesianFibration hT
  exact ⟨E, hE.isOperadMap hq.isCoCartesianFibration hT,
    hE.exists_isRegularBimodule hT _ (onIntervals_comp_fst hT),
    (hE.mirror hT).exists_isRegularBimodule hT.oppositeAlgebra _
      (onIntervals_comp_fst hT.oppositeAlgebra), fun _ => hE.isRelativeTensorProduct_iff hT⟩

end InfinityCat
