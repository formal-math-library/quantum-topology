import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.Assembly
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.FoldFunctor
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.ModuleOfObject
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Proofs.FoldTensor
import Canon.Lemmas.InfinityCat.ModuleTensorRealization.Proofs.Existence
import Canon.Lemmas.InfinityCat.ModuleTensorRealization.Proofs.Realization
import Canon.Lemmas.InfinityCat.PartlyMarked.Proofs.PairObject
import Canon.Lemmas.InfinityCat.ProductWithOrder
import Canon.Lemmas.InfinityCat.Proofs.ModuleTensorColimit
import Canon.Lemmas.FurtherNotions.Proofs.LinearPresentable.Centre

/-!
# The tensor product of presentable modules exists

Let `V` be a presentably symmetric monoidal infinity-category and `N`, `M` presentable modules over
`V`.  The modules are read as an object over `⟨2⟩` of the modules over a commutative algebra among
presentable infinity-categories.  The fold of its two members is a presentable module `T`, and the
functor of pairs that belongs to it exhibits `T` as the tensor product of `N` and `M` over `V`.
The infinity-category underlying `T` is therefore the geometric realisation of the bar construction
`[n] ↦ M ⊗ Vⁿ ⊗ N`.

## Main results

* `InfinityCat.exists_isModuleTensorProduct`: the tensor product exists.
* `InfinityCat.exists_isModuleTensorProduct_of_isColimitCocone`: every colimit of the bar
  construction is the tensor product.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open FurtherNotions

namespace InfinityCat

variable {V N M : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}} {sN : N ⟶ NMarked.{w + 1} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{w + 1} Unit} {rM : M ⟶ V}

/-- **The tensor product of presentable modules exists.** -/
theorem exists_isModuleTensorProduct
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM) :
    ∃ (T : SSet.{w + 1}) (sT : T ⟶ NMarked.{w + 1} Unit) (rT : T ⟶ V)
      (P : modulePairs sN rN sM rM ⟶ T), IsModuleTensorProduct.{w} q sN rN sM rM sT rT P := by
  obtain ⟨B, c, X, hX, mX, hc, hXr⟩ := PrLTensor.exists_pair_isReading hq hN hM
  obtain ⟨Y, f, hf, hfc⟩ : ∃ (Y : (commutativeModulesOver PrLTensor.proj.{w, w + 1} B :
      SSet.{w + 2}) _⦋0⦌) (f : Edge X Y), (commutativeModulesOver.proj _ B).app _ f.edge =
        (NFin.fold 2).edge ∧ IsCoCartesianEdge (commutativeModulesOver.proj _ B) f.edge := by
    obtain ⟨e, rfl, he⟩ := (LinearPresentable.isSymmetricMonoidal B).isCoCartesianFibration.2 X
      (NFin.fold 2).edge ((NFin.fold 2).src_eq.trans hX.symm)
    exact ⟨_, Edge.mk' e, he⟩
  have hY := ((f.map (commutativeModulesOver.proj PrLTensor.proj.{w, w + 1} B)).tgt_eq.symm.trans
    (congrArg (NFin.{w + 2}.δ 0) hf)).trans (NFin.fold 2).tgt_eq
  obtain ⟨T, sT, rT, mT, hT, hYr⟩ := PrLTensor.exists_module_isReading _ hY (fun _ => 0) hc
  have hrs : bilinearDomain.toAlgebra sN rN sM rM ≫ q =
      bilinearDomain.toBase sN rN sM rM ≫ NMarked.collapse := by
    rw [bilinearDomain.toAlgebra, Category.assoc, hN.1.comp_eq,
      reassoc_of% bilinearDomain.fstVar_comp sN rN sM rM, NMarked.relabel_comp_collapse]
  obtain ⟨P, h₁, h₂, h₃, hPf⟩ := PrLTensor.exists_isFoldFunctor hf hc hXr hYr hrs hT.1
  have := LinearPresentable.isSymmetricMonoidal_prLTensor.{w}
  have hX' := (vertex_mem_fibre_iff _ _ _).2 hX
  have hY' := (vertex_mem_fibre_iff _ _ _).2 hY
  have hp := FieldTheoryResults.SurfaceTFT.isCompatibleWithColimitsOfShape_nDelta_prLTensor.{w}
  exact ⟨T, sT, rT, P, PrLTensor.isModuleTensorProduct_of_isOperadicColimit hX' hY' f hf hq hN hM hT
    hXr hYr h₁ h₂ h₃ hPf (isOperadicColimit_of_isCoCartesianEdge hp ⟨X, hX'⟩ ⟨Y, hY'⟩ f hf hfc)⟩

open BarRealization FurtherTheory in
/-- **The geometric realisation of the bar construction is the tensor product.** Let `B` be the bar
construction `[n] ↦ M ⊗ Vⁿ ⊗ N` of two presentable modules over `V`, and let `C` be its colimit in
`Cat_∞(𝒦)`, by the functor `i` out of the elements of `B`.  Then a functor of pairs `P` exhibits a
module `T` as the tensor product of `N` and `M` over `V`, the infinity-category underlying `T` is
equivalent to `C`, and the equivalence takes the balanced functor of `P` to that of `i`. -/
theorem exists_isModuleTensorProduct_of_isColimitCocone
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    {B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶
      (cocompleteCategories.{w, w + 1} : SSet.{w + 2})}
    {θ : pullback (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) ⟶
        catElements (B ≫ cocompleteCategories.{w, w + 1}.ι)}
    (h : IsBarConstruction.{w} (associativeMonoidal q) _ _ IsCocompleteCategory.{w} _ θ)
    {C : SSet.{w + 1}} (hC : IsCocompleteCategory.{w} C)
    {i : catElements (B ≫ cocompleteCategories.{w, w + 1}.ι) ⟶ C} (hi : InvertsTransport _ i)
    {c : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⊗ Δ[1] ⟶
      (cocompleteCategories.{w, w + 1} : SSet.{w + 2})}
    (hci : c ≫ cocompleteCategories.{w, w + 1}.ι = @mapCocone _ _ ⟨C, hC.1⟩ i hi)
    (hc : IsColimitCocone c hC.toObj) :
    ∃ (T : SSet.{w + 1}) (sT : T ⟶ NMarked.{w + 1} Unit) (rT : T ⟶ V)
      (P : modulePairs sN rN sM rM ⟶ T), IsModuleTensorProduct.{w} q sN rN sM rM sT rT P ∧
        ∃ Q, modulePairs.IsBalancedValue q sN rN sM rM sT hN.1.comp_eq hM.1.comp_eq P Q ∧
          ∃ e : (fibre sT (NMarked.pt 0) : SSet.{w + 1}) ⟶ C,
            IsEquivalence e ∧ AreNaturallyEquivalent (Q ≫ e) (θ ≫ i) := by
  obtain ⟨T, sT, rT, P, hP⟩ := exists_isModuleTensorProduct hq hN hM
  obtain ⟨_, _, _, hT, _, Q, hQ, hQb, hQu⟩ := id hP
  have hr := isCocontinuouslyTensored_right hq hM
  have hl := isCocontinuouslyTensored_left hq hN
  obtain ⟨hb, hu⟩ := universal_iff_isEquivalenceBetween.2 ((h.universal_balanced_iff
    (fun _ hE => hE) (fun _ hE => hE.ihom) hr.tensored hl.tensored hl.action (T := ⟨C, hC.1⟩)
      (mem_edgeSubcomplex_cocontinuousEdges_iff.2 hC) (θ ≫ i)).2
        ⟨i, hi, areNaturallyEquivalent_refl _, c, hci, hc⟩)
  have hT' := isCocompleteCategory_underlying hT
  have h₁ : IsRelativeTensor.{w} (associativeMonoidal q) _ _ Q :=
    ⟨hr, hl, hT'.1, hT'.2, hQb, hQu⟩
  have h₂ : IsRelativeTensor.{w} (associativeMonoidal q) _ _ (θ ≫ i) := ⟨hr, hl, hC.1, hC.2, hb, hu⟩
  obtain ⟨e, -, he, hQe⟩ := h₁.exists_isEquivalence h₂
  exact ⟨T, sT, rT, P, hP, Q, hQ, e, he, hQe⟩

end InfinityCat
