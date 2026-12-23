import Canon.Bridge.Proofs.InfinityCat.ModuleTensorProduct.Generators
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.BalancedComparison
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.Recognition

/-!
# Relative tensor products of modules recognised by adjunctions

Let `φ ⊣ φ'` and `F ⊣ U` be adjunctions of presentable modules whose right adjoints are conservative
and preserve small colimits, and let bilinear functors `P₀` and `P` be compared by a natural
equivalence from `P₀` followed by `F` to `φ` followed by `P`, with invertible mate.  If the balanced
value of `P₀` is universal among the balanced functors to `E`, then so is that of `P`.

See more: Lurie, *Higher algebra*, Corollary 4.7.3.16 and Theorem 4.8.4.6.

## Main results

* `FurtherNotions.isEquivalence_balancedRestriction_of_adjunctions`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

open bilinearDomain InfinityCat.bilinearDomain

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {N₀ N T₀ T : SSet.QCat.{u}}
  {sN₀ : N₀.obj ⟶ NMarked.{u} Unit} {rN₀ : N₀.obj ⟶ V} {sN : N.obj ⟶ NMarked.{u} Unit}
  {rN : N.obj ⟶ V} {sT₀ : T₀.obj ⟶ NMarked.{u} Unit} {rT₀ : T₀.obj ⟶ V}
  {sT : T.obj ⟶ NMarked.{u} Unit} {rT : T.obj ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
  {φ : N₀ ⟶ N} {φ' : N ⟶ N₀} {adjφ : InfinityCat.Adjunction φ φ'} {F : T₀ ⟶ T} {U : T ⟶ T₀}
  {adj : InfinityCat.Adjunction F U}
  [Quasicategory (modulePairs sN₀ rN₀ sM rM)] [Quasicategory (modulePairs sN rN sM rM)]

/-- **Relative tensor products of modules recognised by adjunctions**: the balanced value of a
bilinear functor is universal if it is so after restriction along a left adjoint of modules, up to
a left adjoint on the values. -/
theorem isEquivalence_balancedRestriction_of_adjunctions (hM : IsCommutativeModule q sM rM)
    (hN₀ : IsPresentableCommutativeModule.{w} q sN₀ rN₀)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hT₀ : IsPresentableCommutativeModule.{w} q sT₀ rT₀)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    (hadjφ : adjφ.IsOver (lift sN₀ rN₀) (lift sN rN))
    (hφ : IsCocontinuousModuleFunctor.{w} sN₀ rN₀ sN rN φ.hom)
    (hφ' : IsCocontinuousModuleFunctor.{w} sN rN sN₀ rN₀ φ'.hom) (hφs : φ'.hom ≫ sN₀ = sN)
    (hφc : IsConservative (fibreMap φ'.hom hφs (NMarked.pt 0)))
    (hadj : adj.IsOver (lift sT₀ rT₀) (lift sT rT))
    (hF : IsCocontinuousModuleFunctor.{w} sT₀ rT₀ sT rT F.hom)
    (hU : IsCocontinuousModuleFunctor.{w} sT rT sT₀ rT₀ U.hom) (hUs : U.hom ≫ sT₀ = sT)
    (hUc : IsConservative (fibreMap U.hom hUs (NMarked.pt 0)))
    {P₀ : modulePairs sN₀ rN₀ sM rM ⟶ T₀.obj}
    (hP₀ : P₀ ≫ sT₀ = toBase sN₀ rN₀ sM rM ≫ NMarked.relabel NMarked.keepBoth)
    {P : modulePairs sN rN sM rM ⟶ T.obj}
    (hP : P ≫ sT = toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    {ν : modulePairs sN₀ rN₀ sM rM ⊗ Δ[1] ⟶ T.obj}
    (hν : ν ≫ sT = fst _ _ ≫ toBase sN₀ rN₀ sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hν₀ : ι₀ ≫ ν = P₀ ≫ F.hom)
    (hν₁ : ι₁ ≫ ν = mapFst sM rM φ.hom (components_of_over hadjφ.1).1
      (components_of_over hadjφ.1).2 ≫ P) (hνi : IsInvertibleTransformation ν)
    (hmate : ∀ l, IsIso (mateAt adj (mapFstAdjunction sM rM hadjφ) hν₀ hν₁ l))
    {Q₀ : bar q sM rM sN₀ rN₀ hM.comp_eq hN₀.1.comp_eq ⟶ (fibre sT₀ (NMarked.pt 0) : SSet.{u})}
    (hQ₀ : IsBalancedValue hM.comp_eq hN₀.1.comp_eq (sT := sT₀) (swap sM rM sN₀ rN₀ ≫ P₀) Q₀)
    {Q : bar q sM rM sN rN hM.comp_eq hN.1.comp_eq ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}
    (hQ : IsBalancedValue hM.comp_eq hN.1.comp_eq (sT := sT) (swap sM rM sN rN ≫ P) Q)
    (hb₀ : IsBalancedCocontinuous.{w} (associativeMonoidal q)
      (rightRestrictionToMonoidal q sM rM hM.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN₀ rN₀ hN₀.1.comp_eq) Q₀)
    (hb : IsBalancedCocontinuous.{w} (associativeMonoidal q)
      (rightRestrictionToMonoidal q sM rM hM.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) Q)
    {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (h : InfinityCat.IsEquivalence (balancedRestriction hb₀ E)) :
    InfinityCat.IsEquivalence (balancedRestriction hb E) := by
  have := hN₀.1.isCoCartesianFibration.1
  have := hN.1.isCoCartesianFibration.1
  have := hT₀.1.isCoCartesianFibration.1
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hR := isCoCartesianFibration_rightRestriction hM
  have hr := isCoCartesianEdge_rightRestriction hM
  have hquasi : ∀ {N : SSet.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
      (hN : IsCommutativeModule q sN rN),
      Quasicategory (bar q sM rM sN rN hM.comp_eq hN.comp_eq) := fun {_ _ _} hN =>
    have hl := hN.isLeftTensored
    have := (FurtherTheory.StableRelativeTensor.isCoCartesianFibration_and_components
      hl.isDeltaMonoidal.isCoCartesianFibration hR hl.isCoCartesianFibration hr
      hl.isCoCartesianEdge_map hl.isIsofibration).1.1
    quasicategory_of_innerFibration (barToBase (associativeMonoidal q) _ _)
  have hD₀ := hquasi hN₀.1
  have hD := hquasi hN.1
  obtain ⟨hφr, hφs₁, hφe, hφcol⟩ := hφ
  obtain ⟨hφr', hφs₂, hφe', hφcol'⟩ := hφ'
  obtain ⟨hFr, hFs, hFe, hFcol⟩ := hF
  obtain ⟨hUr, hUs₂, hUe, hUcol⟩ := hU
  have hs : adj.IsOver sT₀ sT := by simpa only [lift_fst] using hadj.comp_base (fst _ _)
  obtain ⟨adjJ, hadjJ⟩ := exists_mapBar_adjunction hadjφ hM.comp_eq hN₀.1.comp_eq hN.1.comp_eq
  obtain ⟨adj₀, hadj₀, -⟩ := hs.exists_fibreAdjunction_unit (NMarked.pt 0)
  obtain ⟨ν', h₀, h₁, hν', hmate'⟩ := exists_transformation_balancedValues
    hT.1.isCoCartesianFibration hadjφ hs hFe hUe hP₀ hP hν hν₀ hν₁ hνi hmate hQ₀ hQ hadj₀ hadjJ
  have hL := isLinearFunctor_leftActionMap (hN := hN₀.1.comp_eq) (hN' := hN.1.comp_eq)
    hN₀.1.isCoCartesianFibration hφs₁ hφr hφe
  have hL' := isLinearFunctor_leftActionMap (hN := hN.1.comp_eq) (hN' := hN₀.1.comp_eq)
    hN.1.isCoCartesianFibration hφs₂ hφr' hφe'
  have hW : ∀ K : SSet.{u}, (K = (Λ[2, 0] : SSet.{u}) ∨ K = natNerve.{u}) →
      ∀ n, Small.{w} (K.obj n) := fun _ => small_of_mem_pushoutOrNatNerve
  exact isEquivalence_balancedRestriction_of_mate adj₀ hR hr hN₀.1.isLeftTensored
    hN.1.isLeftTensored hL hL' (preservesSmallColimits_leftActionMap hφs₁ hL hφcol)
    (preservesSmallColimits_leftActionMap hφs₂ hL' hφcol')
    (generatesUnderColimits_leftActionMap hφs₁ hL (generatesUnderColimits_of_imp
      (generatesUnderColimits_range_fibreMap hN₀ hN hadjφ hφs₁ hφs hφcol' hφc) hW))
    adjJ hFcol hUcol (generatesUnderColimits_of_imp
      (generatesUnderColimits_range_fibreMap hT₀ hT hadj hFs hUs hUcol hUc) hW)
    hb₀ hb h₀ h₁ hν' hmate' hE h

end FurtherNotions
