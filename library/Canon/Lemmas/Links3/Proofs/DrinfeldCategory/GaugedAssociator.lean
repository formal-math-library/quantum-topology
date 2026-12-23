import Canon.DrinfeldCategory.SymmetricTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Gauge
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Primitive

/-!
# The coproduct of an enveloping algebra and the twists of an associator

The coproduct `Canon.FiniteType.EnvelopingPower.comulOne` of an enveloping algebra is the official
one, and the maps between its tensor powers that `Canon.FiniteType.EnvelopingPower.legMap` attaches
to maps of legs are the official ones.  The series `Canon.FiniteType.gaugedAssociator F` is the only
one which the official twist `LieAlgebra.associatorTwist` by `F` takes to `1`.  If `F` is invariant,
then it is also the official twist of `1` by `F⁻¹`.

## Main results

* `Published3.Links.DrinfeldTwist.comulOne_eq_comul`: the coproducts are equal.
* `Published3.Links.DrinfeldTwist.associatorTwist_eq_one_iff`: the gauged associator is the series
  that `F` twists to `1`.
* `Published3.Links.DrinfeldTwist.gaugedAssociator_eq_associatorTwist`: the case of an invariant
  series.
-/

open scoped TensorProduct
open Canon.FiniteType Canon.FiniteType.EnvelopingPower

namespace Published3.Links.DrinfeldTwist

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The coproducts of an enveloping algebra agree.** -/
theorem comulOne_eq_comul : comulOne = UniversalEnvelopingAlgebra.comul k g := by
  refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
  change comulOne (UniversalEnvelopingAlgebra.ι k x) =
    UniversalEnvelopingAlgebra.comul k g (UniversalEnvelopingAlgebra.ι k x)
  rw [comulOne_ι, UniversalEnvelopingAlgebra.comul, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.legSum_apply, Fin.sum_univ_two]
  rfl

/-- The maps of tensor powers attached to a map of legs agree. -/
theorem legMap_eq_tensorPowerMap {m n : ℕ} (f : Fin n → Option (Fin m)) :
    legMap f = UniversalEnvelopingAlgebra.tensorPowerMap k g f := by
  refine algHom_ext_leg fun i x => ?_
  rw [legMap_apply_leg, UniversalEnvelopingAlgebra.tensorPowerMap]
  refine Eq.trans ?_ ((PiTensorProduct.liftCommute_single _ _ i _).trans
    (UniversalEnvelopingAlgebra.lift_ι_apply k _ x)).symm
  rw [UniversalEnvelopingAlgebra.legSum_apply]
  rfl

/-- Placing the legs of a tensor power along an injection is the map of legs that goes back along
it. -/
theorem legMap_eq_legs {m n : ℕ} (e : Fin m ↪ Fin n) {f : Fin n → Option (Fin m)}
    (h : ∀ i j, f j = some i ↔ j = e i) : legMap f = UniversalEnvelopingAlgebra.legs k g e := by
  refine algHom_ext_leg fun i x => ?_
  rw [legMap_apply_leg, UniversalEnvelopingAlgebra.legs]
  refine Eq.trans ?_ (PiTensorProduct.liftCommute_single _ _ i _).symm
  simp only [h, Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton]
  rfl

/-- The coproduct in a factor is the map of legs that doubles it. -/
theorem legMap_eq_comulAt {n : ℕ} (i : Fin n) {f : Fin (n + 1) → Option (Fin n)}
    (h : ∀ j, f j = some (i.predAbove j)) :
    legMap f = UniversalEnvelopingAlgebra.comulAt k g i := by
  rw [legMap_eq_tensorPowerMap, UniversalEnvelopingAlgebra.comulAt, funext h]

variable (F : (PowerSeries (EnvelopingPower k g 2))ˣ)

/-- The official twist by an invertible series, in terms of maps of legs. -/
theorem associatorTwist_eq (Φ : PowerSeries (EnvelopingPower k g 3)) :
    LieAlgebra.associatorTwist k g F.val Φ =
      (legUnit ![none, some 0, some 1] F).val * (legUnit ![some 0, some 1, some 1] F).val * Φ *
        (legUnit ![some 0, some 0, some 1] F)⁻¹.val *
          (legUnit ![some 0, some 1, none] F)⁻¹.val := by
  rw [LieAlgebra.associatorTwist, ← legMap_eq_legs (f := ![none, some 0, some 1]) _ (by decide),
    ← legMap_eq_legs (f := ![some 0, some 1, none]) _ (by decide),
    ← legMap_eq_comulAt (f := ![some 0, some 1, some 1]) 1 (by decide),
    ← legMap_eq_comulAt (f := ![some 0, some 0, some 1]) 0 (by decide)]
  exact congrArg₂ (_ * _ * Φ * · * ·) (Ring.inverse_unit (legUnit ![some 0, some 0, some 1] F))
    (Ring.inverse_unit (legUnit ![some 0, some 1, none] F))

/-- **The gauged associator of `F` is the series that `F` twists to `1`.** -/
theorem associatorTwist_eq_one_iff (Φ : PowerSeries (EnvelopingPower k g 3)) :
    LieAlgebra.associatorTwist k g F.val Φ = 1 ↔ Φ = (gaugedAssociator F).val := by
  rw [associatorTwist_eq, Units.mul_inv_eq_iff_eq_mul, Units.mul_inv_eq_iff_eq_mul, one_mul,
    mul_assoc, ← Units.eq_inv_mul_iff_mul_eq, ← Units.eq_inv_mul_iff_mul_eq, gaugedAssociator]
  simp only [Units.val_mul, mul_assoc]

/-- If `F` is invariant, then its gauged associator is the twist of `1` by `F⁻¹`. -/
theorem gaugedAssociator_eq_associatorTwist (hF : IsInvariantSeries F.val) :
    (gaugedAssociator F).val = LieAlgebra.associatorTwist k g (F⁻¹).val 1 := by
  have h₁ := commute_legUnit hF ![none, some 0, some 1] ![some 0, some 1, some 1] (by decide) F
  have h₂ := commute_legUnit hF ![some 0, some 1, none] ![some 0, some 0, some 1] (by decide) F
  rw [associatorTwist_eq, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    gaugedAssociator, ← h₁.inv_inv.eq, mul_assoc, h₂.eq]
  simp only [map_inv, inv_inv, mul_assoc]

end Published3.Links.DrinfeldTwist
