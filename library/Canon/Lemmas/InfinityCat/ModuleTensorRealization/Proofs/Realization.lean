import Canon.Lemmas.FurtherTheory.InfinityCat.FunctorPresentable
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.UniversalBalanced
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.FurtherNotions.ModuleTensor.Bar
import Canon.Lemmas.FurtherNotions.ModuleTensor.Realise

/-!
# Tensor products of presentable modules are geometric realisations of the bar construction

Let `V` be a presentably symmetric monoidal infinity-category and let `N` and `M` be presentable
infinity-categories tensored over `V`. Their tensor product over `V` is the colimit, in the
infinity-category `Cat_∞(𝒦)` of infinity-categories with small colimits, of the simplicial object
`[n] ↦ M ⊗ Vⁿ ⊗ N`.

## Main results

* `InfinityCat.BarRealization.isModuleTensorProduct_iff_isColimitCocone`

See more: Lurie, *Higher Algebra*, Section 4.8.4.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet Limits
open MonoidalClosed (pre)
open FurtherTheory FurtherTheory.StableRelativeTensor FurtherTheorems.SmallTensor

namespace InfinityCat.BarRealization

/-- The functors from a simplex to an infinity-category with small colimits have small colimits. -/
theorem IsCocompleteCategory.ihom {E : SSet.{u}} (hE : IsCocompleteCategory.{w} E) (n : ℕ) :
    IsCocompleteCategory.{w} ((ihom Δ[n]).obj E) := by
  obtain ⟨_, h⟩ := hE
  exact ⟨inferInstance, isCocomplete_functors h⟩

/-- An infinity-category with small colimits as an object of `Cat_∞(𝒦)`. -/
noncomputable def IsCocompleteCategory.toObj {X : SSet.{u}} (hX : IsCocompleteCategory.{w} X) :
    (cocompleteCategories.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨CoherentNerve.vertexOf (C := CatObj.{u}) ⟨X, hX.1⟩,
    mem_edgeSubcomplex_cocontinuousEdges_iff.2 hX⟩

section Universal

variable {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}

/-- The universal property of a relative tensor product in terms of equivalences between classes of
functors. -/
theorem universal_iff_isEquivalenceBetween :
    (IsBalancedCocontinuous.{w} p r l P ∧
      ∀ (E : SSet.{u}) (_ : E.Quasicategory), HasSmallColimits.{w} E →
        ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ balancedFunctors.{w} p r l E,
          R ≫ (balancedFunctors.{w} p r l E).ι =
              (cocontinuousFunctors.{w} T E).ι ≫ (pre P).app E ∧ IsEquivalence R) ↔
      diagramVertex P ∈ balancedWithin (barToBase p r l) (barEnds p r l)
        (fun H => PreservesColimitsInEachVariable.{w} H) ∧
      ∀ E : SSet.{u}, IsCocompleteCategory.{w} E →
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
  refine and_congr hP (forall_congr' fun E => ⟨fun h hE => ?_, fun h hq hs => ?_⟩)
  · rw [← key]
    exact h hE.1 hE.2
  · rw [← key] at h
    exact h ⟨hq, hs⟩

end Universal

variable {V N M T : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}

/-- The infinity-category on which a presentable module acts has small colimits. -/
theorem isCocompleteCategory_underlying (hT : IsPresentableCommutativeModule.{w} q sT rT) :
    IsCocompleteCategory.{w} (fibre sT (NMarked.pt 0) : SSet.{u}) := by
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  exact ⟨this, hasSmallColimits_of_hasColimitsOfShape fun _ hK => hT.hasColimitsOfShape_fibre hK⟩

/-- **The tensor product of modules is the geometric realisation of the bar construction.** Let `N`
and `M` be presentable infinity-categories tensored over the presentably symmetric monoidal
infinity-category `V`, and let `B` be the bar construction `[n] ↦ M ⊗ Vⁿ ⊗ N`, a simplicial object
of `Cat_∞(𝒦)`. Then a linear functor of pairs `P` to `T` exhibits `T` as the tensor product of `N`
and `M` over `V` exactly when the infinity-category underlying `T` is the colimit of `B` in
`Cat_∞(𝒦)`, by a cocone whose functor `i` out of the elements of `B` is on `M ×_V N` the balanced
functor of `P`.

See more: Lurie, *Higher Algebra*, Section 4.8.4. -/
theorem isModuleTensorProduct_iff_isColimitCocone
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    {B : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶
      (cocompleteCategories.{w, u} : SSet.{u + 1})}
    {θ : pullback (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) ⟶
        catElements (B ≫ cocompleteCategories.{w, u}.ι)}
    (h : IsBarConstruction.{w} (associativeMonoidal q) _ _ IsCocompleteCategory.{w} _ θ)
    {P : modulePairs sN rN sM rM ⟶ T} (hP : P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM ∧
      P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth ∧
      ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
        IsCoCartesianEdge sT (P.app _ e)) :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT P ↔
      ∃ Q, modulePairs.IsBalancedValue q sN rN sM rM sT hN.1.comp_eq hM.1.comp_eq P Q ∧
        ∃ (i : catElements (B ≫ cocompleteCategories.{w, u}.ι) ⟶
            (fibre sT (NMarked.pt 0) : SSet.{u})) (hi : InvertsTransport _ i),
          AreNaturallyEquivalent Q (θ ≫ i) ∧
            ∃ c : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⊗ Δ[1] ⟶
                (cocompleteCategories.{w, u} : SSet.{u + 1}),
              c ≫ cocompleteCategories.{w, u}.ι =
                  @mapCocone _ _ ⟨_, (isCocompleteCategory_underlying hT).1⟩ i hi ∧
                IsColimitCocone c (isCocompleteCategory_underlying hT).toObj := by
  have key := fun Q => universal_iff_isEquivalenceBetween.{w}.trans
    (h.universal_balanced_iff (fun _ hE => hE) (fun _ hE => hE.ihom)
      (FurtherNotions.isLeftTensored_right hM.1) hN.2.1 hN.2.2.2
      (T := ⟨_, (isCocompleteCategory_underlying hT).1⟩)
      (mem_edgeSubcomplex_cocontinuousEdges_iff.2 (isCocompleteCategory_underlying hT)) Q)
  constructor
  · rintro ⟨_, _, _, _, _, Q, hQ, hQ'⟩
    exact ⟨Q, hQ, (key Q).1 hQ'⟩
  · rintro ⟨Q, hQ, hQ'⟩
    exact ⟨hq, hN, hM, hT, hP, Q, hQ, (key Q).2 hQ'⟩

end InfinityCat.BarRealization
