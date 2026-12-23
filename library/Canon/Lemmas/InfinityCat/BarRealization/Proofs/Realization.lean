import Canon.Lemmas.InfinityCat.BarRealization.Proofs.StablePrL
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.UniversalBalanced

/-!
# Relative tensor products are geometric realisations of the bar construction

Let `M` and `N` be presentable stable infinity-categories tensored over `A` from the right and from
the left.  The relative tensor product `M ⊗_A N` is the colimit, in the infinity-category of
presentable stable infinity-categories, of the simplicial object `[n] ↦ M ⊗ Aⁿ ⊗ N`.

## Main results

* `InfinityCat.BarRealization.isStableRelativeTensor_iff_isColimitCocone`: the functors that exhibit
  a relative tensor product are those that colimit cocones of the bar construction give.
* `InfinityCat.BarRealization.exists_isStableRelativeTensor_iff`: the relative tensor products are
  the colimits of the bar construction.

See more: Lurie, *Higher Algebra*, Section 4.8.4.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial SSet Limits
open MonoidalClosed (pre)
open FurtherTheory FurtherTheory.StableRelativeTensor FurtherTheorems.SmallTensor

namespace InfinityCat.BarRealization

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- Relative tensor products in terms of equivalences between classes of functors. -/
theorem isStableRelativeTensor_iff_isEquivalenceBetween {T : SSet.{u}} {P : pullback r l ⟶ T} :
    IsStableRelativeTensor.{w} p r l P ↔ IsPresentableStable.{w} T ∧
      diagramVertex P ∈ balancedWithin (barToBase p r l) (barEnds p r l)
        (fun H => PreservesColimitsInEachVariable.{w} H) ∧
      ∀ E : SSet.{u}, IsPresentableStable.{w} E →
        IsEquivalenceBetween ((pre P).app E) (cocontinuousMaps.{w} T E)
          (balancedWithin (barToBase p r l) (barEnds p r l)
            fun H => PreservesColimitsInEachVariable.{w} H) := by
  have key : ∀ E : SSet.{u}, {x | IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm x)} =
      balancedWithin (barToBase p r l) (barEnds p r l)
        (fun H => PreservesColimitsInEachVariable.{w} H) := fun E =>
    Set.ext fun G => isBalancedCocontinuous_homVertexEquiv_symm_iff G
  have hP : IsBalancedCocontinuous.{w} p r l P ↔ diagramVertex P ∈
      balancedWithin (barToBase p r l) (barEnds p r l)
        (fun H => PreservesColimitsInEachVariable.{w} H) := by
    rw [← isBalancedCocontinuous_homVertexEquiv_symm_iff,
      InfinityCat.homVertexEquiv_symm_eq_homOfVertex, homOfVertex_diagramVertex_eq]
  refine (and_assoc.symm.trans (and_congr_right fun _ => and_congr hP ?_))
  refine forall_congr' fun E => ⟨fun h hE => ?_, fun h hq hp hs => ?_⟩
  · rw [← key]
    exact h hE.1.choose hE.1.choose_spec hE.2
  · rw [← key] at h
    exact h ⟨⟨hq, hp⟩, hs⟩

variable {A M N : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}
  {B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶
    (stablePrL.{w, w + 1} : SSet.{w + 2})} {θ : pullback r l ⟶ catElements (B ≫ stableInclusion)}

/-- **The relative tensor product is the geometric realisation of the bar construction.** Let `M`
and `N` be infinity-categories tensored over `A` from the right and from the left, by actions that
preserve small colimits in each variable, and let `B` be their bar construction `[n] ↦ M ⊗ Aⁿ ⊗ N`,
a simplicial object of the infinity-category `stablePrL` of presentable stable infinity-categories
and cocontinuous functors. Then a functor `P` from the fibre product `M ×_A N` to `T` exhibits `T`
as the relative tensor product `M ⊗_A N` exactly when `T` is the colimit of `B` in `stablePrL`, by a
cocone whose functor `i` out of the elements of `B` is `P` on `M ×_A N`.

See more: Lurie, *Higher Algebra*, Section 4.8.4. -/
theorem isStableRelativeTensor_iff_isColimitCocone
    (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l)
    (h : IsBarConstruction.{w} p r l IsPresentableStable.{w} (B ≫ stableInclusion) θ)
    (T : (stablePrL.{w, w + 1} : SSet.{w + 2}) _⦋0⦌) (P : pullback r l ⟶ carrier T) :
    IsStableRelativeTensor.{w} p r l P ↔
      ∃ (i : catElements (B ≫ stableInclusion) ⟶ carrier T) (hi : InvertsTransport _ i),
        AreNaturallyEquivalent P (θ ≫ i) ∧
          ∃ c : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⊗ Δ[1] ⟶
              (stablePrL.{w, w + 1} : SSet.{w + 2}),
            c ≫ stableInclusion = @mapCocone _ _ (CatInfty.obj (stableInclusion.app _ T)) i hi ∧
              IsColimitCocone c T := by
  obtain ⟨hT, hcol⟩ := exists_isColimitCocone_stablePrL_iff T
  exact (isStableRelativeTensor_iff_isEquivalenceBetween.trans
    (and_iff_right (isPresentableStable_obj T))).trans
      ((h.universal_balanced_iff (fun E hE => ⟨hE.1.choose, hE.1.choose_spec.1⟩)
        (fun E hE => hE.ihom) hr.tensored hl.tensored hl.action hT P).trans
        (exists_congr fun i => exists_congr fun hi => and_congr_right fun _ => (hcol _).symm))

/-- **Relative tensor products are colimits of the bar construction.** A presentable stable
infinity-category `T` is a relative tensor product `M ⊗_A N` exactly when it is a colimit of the bar
construction `[n] ↦ M ⊗ Aⁿ ⊗ N` in the infinity-category of presentable stable infinity-categories.
-/
theorem exists_isStableRelativeTensor_iff
    (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l)
    (h : IsBarConstruction.{w} p r l IsPresentableStable.{w} (B ≫ stableInclusion) θ)
    (T : (stablePrL.{w, w + 1} : SSet.{w + 2}) _⦋0⦌) :
    (∃ P : pullback r l ⟶ carrier T, IsStableRelativeTensor.{w} p r l P) ↔
      ∃ c : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⊗ Δ[1] ⟶
        (stablePrL.{w, w + 1} : SSet.{w + 2}), ι₀ ≫ c = B ∧ IsColimitCocone c T := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨i, hi, -, c, hc, hcT⟩ := (isStableRelativeTensor_iff_isColimitCocone hr hl h T P).1 hP
    refine ⟨c, (cancel_mono stableInclusion).1 ?_, hcT⟩
    exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hc).trans (ι₀_mapCocone _ i hi))
  · rintro ⟨c, rfl, hc⟩
    obtain ⟨hT, hcol⟩ := exists_isColimitCocone_stablePrL_iff T
    obtain ⟨c', h₁, h₂⟩ := (hcol (c ≫ stableInclusion)).1 ⟨c, rfl, hc⟩
    obtain ⟨i, hi, hc'⟩ := exists_isColimitCocone_mapCocone (B := ι₀ ≫ c')
      (q := (ι₀ ≫ c) ≫ stableInclusion) ((Category.assoc _ _ _).trans
        ((congrArg (ι₀ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)) hT rfl h₂
    exact ⟨θ ≫ i, (isStableRelativeTensor_iff_isColimitCocone hr hl h T _).2
      ⟨i, hi, areNaturallyEquivalent_refl _, (hcol _).2 hc'⟩⟩

end InfinityCat.BarRealization
