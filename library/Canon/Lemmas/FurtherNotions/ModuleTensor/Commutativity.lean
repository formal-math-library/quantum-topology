import Canon.Lemmas.InfinityCat.BilinearRestriction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.FurtherNotions.ModuleTensor.Swap

/-!
# Tensor products of modules are commutative

Restriction along the exchange of the variables is an isomorphism between the infinity-categories of
bilinear functors out of two modules and out of the same modules in the other order.  So a tensor
product of two modules is also one in the other order.

## Main definitions and results

* `FurtherNotions.exchange`: the restriction.
* `InfinityCat.IsUniversalBilinear.swap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

variable {V N M T E : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}
  {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

namespace FurtherNotions

/-- The exchange of the variables keeps the set, with both points marked alike, and the objects of
the algebra. -/
theorem bilinearDomain.swap_comp_lift : bilinearDomain.swap sM rM sN rN ≫
    lift (bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra sN rN sM rM) =
    lift (bilinearDomain.toBase sM rM sN rN ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra sM rM sN rN) := by
  rw [comp_lift, bilinearDomain.swap_toBase_assoc, NMarked.relabel_otherPoint_keepBoth,
    bilinearDomain.toAlgebra, bilinearDomain.swap_fstVar_assoc, bilinearDomain.sndVar_comp_algebra]

/-- Exchange the variables of bilinear functors. -/
noncomputable def exchange (hN : IsCommutativeModule q sN rN) (hM : IsCommutativeModule q sM rM) :
    (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}) ⟶
      modulePairs.bilinearFunctors.{w} sM rM sN rN sE rE :=
  sectionsPrecomposition bilinearDomain.swap_comp_lift fun _ _ => isBilinearFunctor_swap hN hM

/-- The exchange is restriction. -/
theorem exchange_ι (hN : IsCommutativeModule q sN rN) (hM : IsCommutativeModule q sM rM) :
    exchange hN hM ≫ (modulePairs.bilinearFunctors.{w} sM rM sN rN sE rE).ι =
      (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι ≫
        (MonoidalClosed.pre (bilinearDomain.swap sM rM sN rN)).app E :=
  rfl

/-- Exchanging twice changes nothing. -/
theorem exchange_exchange (hN : IsCommutativeModule q sN rN) (hM : IsCommutativeModule q sM rM) :
    exchange (sE := sE) (rE := rE) hN hM ≫ exchange.{w} hM hN = 𝟙 _ := by
  have e : (MonoidalClosed.pre (bilinearDomain.swap sM rM sN rN)).app E ≫
      (MonoidalClosed.pre (bilinearDomain.swap sN rN sM rM)).app E = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, bilinearDomain.swap_swap,
      MonoidalClosed.pre_id, NatTrans.id_app]
  rw [← cancel_mono (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι, Category.assoc,
    exchange_ι hM hN,
    ← Category.assoc, exchange_ι hN hM, Category.assoc, e, Category.comp_id, Category.id_comp]

end FurtherNotions

/-- **Tensor products of modules are commutative.** -/
theorem InfinityCat.IsUniversalBilinear.swap {P : modulePairs sN rN sM rM ⟶ T}
    (h : IsUniversalBilinear.{w} q sN rN sM rM sT rT P) :
    IsUniversalBilinear.{w} q sM rM sN rN sT rT
      (FurtherNotions.bilinearDomain.swap sM rM sN rN ≫ P) := by
  obtain ⟨hN, hM, hT, hP, h⟩ := h
  refine ⟨hM, hN, hT, FurtherNotions.isBilinearFunctor_swap hN.1 hM.1 hP, fun E sE rE hE => ?_⟩
  obtain ⟨R, hR, hR'⟩ := h E sE rE hE
  let σ := FurtherNotions.exchange.{w} (sE := sE) (rE := rE) hN.1 hM.1
  have : IsIso σ := ⟨FurtherNotions.exchange hM.1 hN.1, FurtherNotions.exchange_exchange _ _,
    FurtherNotions.exchange_exchange _ _⟩
  have := hR'.2.1
  refine ⟨R ≫ σ, ?_, hR'.comp (isEquivalence_of_isIso σ)⟩
  rw [Category.assoc, FurtherNotions.exchange_ι, ← Category.assoc, hR, Category.assoc,
    ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
