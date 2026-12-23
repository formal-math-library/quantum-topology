import Canon.Lie.EnvelopingTensorPower
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Substitution

/-!
# Substituting legs in tensor powers of an enveloping algebra

A proof of the library attaches a linear map `Canon.FiniteType.EnvelopingPower.substLegs σ` between
tensor powers of `U(g)` to a substitution `σ`, which lists for every new factor the old factors
whose copies are multiplied there. The official maps are the special cases:

* leg notation `UniversalEnvelopingAlgebra.legs e` is the substitution that lists `j` at the place
  `e j` and nothing at the other places;
* the coproduct or the counit in one factor is the substitution that lists that factor twice or
  not at all;
* a substitution that lists every factor once multiplies the listed factors, the last one leftmost.

Substitutions compose (`Canon.FiniteType.EnvelopingPower.substLegs_substLegs`).

## Main results

* `Published3.Links.EnvelopingLegs.substLegs_eq_legs`
* `Published3.Links.EnvelopingLegs.substLegs_eq_comulAt`
* `Published3.Links.EnvelopingLegs.substLegs_eq_counitAt`
* `Published3.Links.EnvelopingLegs.substLegs_tprod`
-/

open Canon.FiniteType Canon.FiniteType.EnvelopingPower
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.Links.EnvelopingLegs

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {a b n : ℕ}

/-- Algebra homomorphisms of tensor powers with the same values on the elements of `g` in each
factor agree. -/
theorem algHom_ext {S : Type*} [Ring S] [Algebra k S] {F G : EnvelopingPower k g n →ₐ[k] S}
    (h : ∀ i x, F (leg i x) = G (leg i x)) : F = G :=
  AlgHom.ext_of_adjoin_eq_top BraidedPair.adjoin_leg (by rintro _ ⟨⟨i, x⟩, rfl⟩; exact h i x)

/-- The maps of tensor powers that belong to a map of the factors agree. -/
theorem legMap_eq_tensorPowerMap (f : Fin b → Option (Fin a)) :
    legMap (k := k) (g := g) f = UniversalEnvelopingAlgebra.tensorPowerMap k g f := by
  refine algHom_ext fun i x => ?_
  rw [legMap_leg]
  refine Eq.trans ?_ ((PiTensorProduct.liftCommute_single _ _ i _).trans
    (UniversalEnvelopingAlgebra.lift_ι_apply k _ x)).symm
  rw [UniversalEnvelopingAlgebra.legSum_apply]
  rfl

/-- **Leg notation.** The official map `u ↦ u_{e 1, …, e a}` is the substitution that lists `i` at
the place `e i` and nothing at the other places. -/
theorem substLegs_eq_legs (e : Fin a ↪ Fin b) :
    substLegs (fun j => (List.finRange a).filter fun i => e i = j) =
      (UniversalEnvelopingAlgebra.legs k g e).toLinearMap := by
  have h := e.injective.isPartialInv
  have hf := substLegs_filter (k := k) (g := g) (Function.partialInv e)
  simp only [h _ _] at hf
  rw [hf]
  refine congrArg _ (algHom_ext fun i x => ?_)
  rw [legMap_leg]
  refine Eq.trans ?_ (PiTensorProduct.liftCommute_single _ _ i _).symm
  simp only [h _ _, Finset.sum_filter, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The official coproduct in the factor `i` is the substitution that lists this factor twice. -/
theorem substLegs_eq_comulAt (i : Fin n) :
    substLegs (fun j => [i.predAbove j]) =
      (UniversalEnvelopingAlgebra.comulAt k g i).toLinearMap := by
  rw [substLegs_singleton, legMap_eq_tensorPowerMap, UniversalEnvelopingAlgebra.comulAt]

/-- The official counit in the factor `i` is the substitution that omits this factor. -/
theorem substLegs_eq_counitAt (i : Fin (n + 1)) :
    substLegs (fun j => [i.succAbove j]) =
      (UniversalEnvelopingAlgebra.counitAt k g i).toLinearMap := by
  rw [substLegs_singleton, legMap_eq_tensorPowerMap, UniversalEnvelopingAlgebra.counitAt]

/-- A bijective map of the factors permutes the entries of a pure tensor. -/
theorem legMap_tprod {s : Fin n → Fin a} (hs : Function.Bijective s)
    (u : Fin a → UniversalEnvelopingAlgebra k g) :
    legMap (fun j => some (s j)) (PiTensorProduct.tprod k u) =
      PiTensorProduct.tprod k fun j => u (s j) := by
  let e : Fin n ≃ Fin a := Equiv.ofBijective s hs
  let F : EnvelopingPower k g a →ₐ[k] EnvelopingPower k g n :=
    PiTensorProduct.liftAlgHom ((PiTensorProduct.tprod k).domDomCongr e) rfl
      fun x y => (PiTensorProduct.tprod_mul_tprod _ _).symm
  have hF : ∀ v, F (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k fun j => v (s j) :=
    fun v => PiTensorProduct.lift.tprod v
  rw [← hF]
  refine DFunLike.congr_fun (algHom_ext fun i x => ?_) _
  obtain ⟨l, rfl⟩ := hs.2 i
  rw [legMap_leg, leg_apply, hF, Finset.sum_eq_single l (fun j hj hjl => ?_) (fun h => ?_)]
  · rw [leg_apply]
    refine congrArg _ (funext fun j => ?_)
    simp only [Pi.mulSingle_apply, hs.1.eq_iff]
  · exact absurd (hs.1 (Option.some_injective _ (Finset.mem_filter.1 hj).2)) hjl
  · simp at h

/-- **Products of factors.** A substitution that lists every factor exactly once multiplies the
factors that it lists at one place, the last one leftmost. -/
theorem substLegs_tprod {σ : Fin b → List (Fin a)} (h : Function.Bijective (slotStrand σ))
    (u : Fin a → UniversalEnvelopingAlgebra k g) :
    substLegs σ (PiTensorProduct.tprod k u) =
      PiTensorProduct.tprod k fun j => ((σ j).map u).reverse.prod := by
  rw [substLegs, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    legMap_tprod (s := fun i => slotStrand σ (finSigmaFinEquiv.symm i))
      (h.comp finSigmaFinEquiv.symm.bijective), slotProduct, PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  refine congrArg _ (funext fun j => ?_)
  have hl : (σ j).map u = (List.finRange (σ j).length).map fun i => u ((σ j).get i) := by
    conv_lhs => rw [← List.ofFn_get (σ j), List.ofFn_eq_map, List.map_map]
    rfl
  rw [hl, ← List.map_reverse, List.finRange_reverse, List.map_map, List.ofFn_eq_map]
  simp only [Sigma.curry, Equiv.symm_apply_apply]
  rfl

end Published3.Links.EnvelopingLegs
