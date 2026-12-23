import Canon.Lemmas.InfinityCat.BilinearDomain.Bilinear
import Canon.Lemmas.InfinityCat.BilinearRestriction
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.CommutativeModules.TransformationsConservative
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.ModuleRecognition
import Canon.Lemmas.FurtherNotions.ModuleTensor.UnitLaw
import Canon.Lemmas.FurtherNotions.ModuleUnit.ActionBilinear
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable

/-!
# Tensor products of modules recognised by adjunctions

Let `φ` be a map of modules out of the algebra and `F : M ⟶ T` one with colimit-preserving linear
right adjoints `φ'` and `U`, both conservative, and let the bilinear functor `P` on `(N, M)`
restrict along `φ` to the action followed by `F`.  If the mate of this comparison is invertible
over the empty set, then `P` exhibits `T` as the tensor product: on free objects this is the unit
law.

See more: Lurie, *Higher algebra*, Theorem 4.8.4.6 and Corollary 4.7.3.16.

## Main results

* `FurtherNotions.isModuleTensorProduct_of_adjunctions`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open InfinityCat.MapEdge (isInvertibleTransformation_iff_at)

namespace FurtherNotions

open bilinearDomain InfinityCat.bilinearDomain

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {N M T : SSet.QCat.{u}}
  {sN : N.obj ⟶ NMarked.{u} Unit} {rN : N.obj ⟶ V}
  {sM : M.obj ⟶ NMarked.{u} Unit} {rM : M.obj ⟶ V} {sT : T.obj ⟶ NMarked.{u} Unit}
  {rT : T.obj ⟶ V} [Quasicategory (selfModule q)]
  [Quasicategory (modulePairs (selfModule.toBase q) (selfModule.toAlgebra q) sM rM)]
  [Quasicategory (modulePairs sN rN sM rM)]

/-- **Recognition of the tensor product by adjunctions.** -/
theorem isModuleTensorProduct_of_adjunctions
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    {φ : (⟨selfModule q, inferInstance⟩ : SSet.QCat.{u}) ⟶ N}
    {φ' : N ⟶ (⟨selfModule q, inferInstance⟩ : SSet.QCat.{u})}
    {adjφ : InfinityCat.Adjunction φ φ'}
    (hadjφ : adjφ.IsOver (lift (selfModule.toBase q) (selfModule.toAlgebra q)) (lift sN rN))
    (hφ : IsCocontinuousModuleFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q)
      sN rN φ.hom)
    (hφ' : IsCocontinuousModuleFunctor.{w} sN rN (selfModule.toBase q) (selfModule.toAlgebra q)
      φ'.hom)
    (hφs : φ'.hom ≫ selfModule.toBase q = sN)
    (hφc : IsConservative (fibreMap φ'.hom hφs (NMarked.pt 0)))
    (hS : IsPresentableCommutativeModule.{w} q (selfModule.toBase q) (selfModule.toAlgebra q))
    {F : M ⟶ T} {U : T ⟶ M} {adj : InfinityCat.Adjunction F U}
    (hadj : adj.IsOver (lift sM rM) (lift sT rT))
    (hF : IsCocontinuousModuleFunctor.{w} sM rM sT rT F.hom)
    (hU : IsCocontinuousModuleFunctor.{w} sT rT sM rM U.hom) (hUs : U.hom ≫ sM = sT)
    (hUc : IsConservative (fibreMap U.hom hUs (NMarked.pt 0)))
    {act : modulePairs (selfModule.toBase q) (selfModule.toAlgebra q) sM rM ⟶ M.obj}
    (ha : IsSelfAction hM.1 act)
    {P : modulePairs sN rN sM rM ⟶ T.obj}
    (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P)
    {ν : modulePairs (selfModule.toBase q) (selfModule.toAlgebra q) sM rM ⊗ Δ[1] ⟶ T.obj}
    (hν : ν ≫ lift sT rT = fst _ _ ≫ lift
      (toBase (selfModule.toBase q) (selfModule.toAlgebra q) sM rM ≫
        NMarked.relabel NMarked.keepBoth)
      (toAlgebra (selfModule.toBase q) (selfModule.toAlgebra q) sM rM))
    (hν₀ : ι₀ ≫ ν = act ≫ F.hom)
    (hν₁ : ι₁ ≫ ν = mapFst sM rM φ.hom (components_of_over hadjφ.1).1
      (components_of_over hadjφ.1).2 ≫ P)
    (hνi : IsInvertibleTransformation ν)
    (hmate : ∀ l, (toBase sN rN sM rM).app _ l = NMarked.pt 0 →
      IsIso (mateAt adj (mapFstAdjunction sM rM hadjφ) hν₀ hν₁ l)) :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT P := by
  have hadjJ := isOver_mapFstAdjunction_keepBoth sM rM hadjφ
  obtain ⟨hφs₂, hφr₂⟩ := components_of_over hadjφ.2.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M.obj := M.property
  have := hM.1.innerFibration_lift
  have := hT.1.innerFibration_lift
  have hdN := isCoCartesianFibration_toBase hN.1.comp_eq hN.1.isCoCartesianFibration
    hN.1.isCoCartesianEdge_map hM.1
  have hact := ha.isBilinearFunctor hM
  obtain ⟨hPr, hPs, hPe, -⟩ := modulePairs.isBilinearFunctor_iff.1 hP
  obtain ⟨har, has, -⟩ := modulePairs.isBilinearFunctor_iff.1 hact
  -- the mate is invertible everywhere, as it is over the empty set
  obtain ⟨θ, hθ, hθ₀, hθ₁, hθc, -⟩ := hadj.exists_mate hadjJ (by rw [comp_lift, has, har])
    (by rw [comp_lift, hPs, hPr]) hν hν₀ hν₁ hνi
  have hθi : IsInvertibleTransformation θ := by
    have hs : θ ≫ sM = fst _ _ ≫ toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth := by
      simpa using congrArg (· ≫ fst _ _) hθ
    have hr : θ ≫ rM = fst _ _ ≫ toAlgebra sN rN sM rM := by
      simpa using congrArg (· ≫ snd _ _) hθ
    obtain ⟨-, -, h₀, -⟩ := hact.comp_mapFst hN.1.comp_eq hN.1.isCoCartesianFibration
      hN.1.isCoCartesianEdge_map hM.1 hS.1.comp_eq hφs₂ hφr₂ hφ'
    obtain ⟨-, -, h₁, -⟩ := hP.comp hU
    refine hM.1.isInvertibleTransformation_of_underlying NMarked.keepBoth hdN _ θ hs hr
      (by rw [hθ₀]; exact h₀) (by rw [hθ₁]; exact h₁) fun l => ?_
    refine (isInvertibleTransformation_iff_at θ hθ₀ hθ₁ l.1).2 ?_
    rw [hθc]
    exact hmate l.1 ((vertex_mem_fibre_iff _ _ _).1 l.2)
  have hmate' : ∀ l, IsIso (mateAt adj (mapFstAdjunction sM rM hadjφ) hν₀ hν₁ l) := fun l => by
    have := (isInvertibleTransformation_iff_at θ hθ₀ hθ₁ l).1 (hθi l)
    rwa [hθc] at this
  -- the balanced values
  have hswP := isBilinearFunctor_swap hN.1 hM.1 hP
  obtain ⟨Q, hQ⟩ := exists_isBalancedValue hM.1.comp_eq hN.1.comp_eq hT.1.isCoCartesianFibration
    hswP.2.choose
  have hb := hQ.isBalancedCocontinuous hM.1 hN.1 hT.1.isCoCartesianFibration hswP
  have hswA := isBilinearFunctor_swap hS.1 hM.1 hact
  obtain ⟨Q₀, hQ₀⟩ := exists_isBalancedValue hM.1.comp_eq hS.1.comp_eq
    hM.1.isCoCartesianFibration hswA.2.choose
  have hb₀ := hQ₀.isBalancedCocontinuous hM.1 hS.1 hM.1.isCoCartesianFibration hswA
  have hq := hM.1.isSymmetricMonoidal
  refine ⟨⟨hq, (isPresentableCommutativeModule_selfModule_iff ⟨V, q, hq⟩).1 hS⟩, hN, hM, hT,
    ⟨hPr, hPs, hPe⟩, Q, hQ.of_swap, hb, fun E _ hE =>
    ⟨balancedRestriction hb E, balancedRestriction_ι hb E, ?_⟩⟩
  have hE' := fun (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) =>
    hasColimitsOfShape_of_isCocomplete hE hK
  exact isEquivalence_balancedRestriction_of_adjunctions hM.1 hS hN hM hT hadjφ hφ hφ' hφs hφc hadj
    hF hU hUs hUc has hPs (by simpa using congrArg (· ≫ fst _ _) hν) hν₀ hν₁ hνi hmate' hQ₀ hQ hb₀
    hb hE' (isEquivalence_balancedRestriction_of_isSelfAction ha hQ₀ hb₀ hE')

end FurtherNotions
