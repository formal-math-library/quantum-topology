import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Invariance of tensor products of modules

Whether a linear functor of pairs exhibits a tensor product of modules depends only on its balanced
value, up to natural equivalence.

## Main results

* `InfinityCat.IsModuleTensorProduct.of_areNaturallyEquivalent`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open CobordismGeneral.Localisation

variable {V N M T : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}

/-- **A linear functor of pairs with the balanced value of a tensor product is a tensor
product.** -/
theorem IsModuleTensorProduct.of_areNaturallyEquivalent {P P' : modulePairs sN rN sM rM ⟶ T}
    (hP : IsModuleTensorProduct.{w} q sN rN sM rM sT rT P)
    (hr : P' ≫ rT = bilinearDomain.toAlgebra sN rN sM rM)
    (hs : P' ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hc : ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
      IsCoCartesianEdge sT (P'.app _ e))
    {hN : rN ≫ q = sN ≫ NMarked.collapse} {hM : rM ≫ q = sM ≫ NMarked.collapse}
    {Q' : pullback (rightRestrictionToMonoidal q sM rM hM)
      (commutativeModuleRestrictionToMonoidal q sN rN hN) ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}
    (hQ' : modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P' Q')
    (hQ : ∀ Q, modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q →
      AreNaturallyEquivalent Q Q') :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT P' := by
  obtain ⟨hq, hN', hM', hT, -, Q, hPQ, hb, hu⟩ := hP
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have e := hQ Q hPQ
  have hb' := hb.of_areNaturallyEquivalent e
  refine ⟨hq, hN', hM', hT, ⟨hr, hs, hc⟩, Q', hQ', hb', fun E _ hE =>
    ⟨_, balancedRestriction_ι hb' E, ?_⟩⟩
  obtain ⟨R, hR, hRe⟩ := hu E inferInstance hE
  refine hRe.of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι ?_)
  change AreNaturallyEquivalent (R ≫ (balancedFunctors.{w} (associativeMonoidal q) _ _ E).ι)
    (balancedRestriction hb' E ≫ (balancedFunctors.{w} (associativeMonoidal q) _ _ E).ι)
  rw [hR, balancedRestriction_ι, areNaturallyEquivalent_iff_natEquiv]
  exact natEquiv_comp_left _ (natEquiv_pre_app (areNaturallyEquivalent_iff_natEquiv.1 e))

end InfinityCat
