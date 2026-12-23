/-
The laws of the crossings for twisted integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Radford
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Factors
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Translations

/-!
# Crossings, phase elements and twisted integrals

Let `P` be a system of integrals of any type of a Hopf object. These are the laws which lead the
phase element and the endomorphisms of the crossings along the circles of a framed diagram: past a
crossing, from the first factor of a coproduct to its last one, and into the twisted integral at the
end of a product.

## Main results

* `AdditionalLemmas.Hennings.cointegral_comul`: the coproduct of a twisted cointegral in the other order.
* `AdditionalLemmas.Hennings.mulRight_crossing_even`, `AdditionalLemmas.Hennings.mulRight_crossing_odd`.
* `AdditionalLemmas.Hennings.cointegral_integral`: the value of a twisted integral at a twisted
  cointegral.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open Supplements.TypedSystem (opSystem)
open FurtherProofs.KuperbergFramed (mulLeft mulRight op_mulLeft op_mulRight mulRight_comp
  mulLeft_comp mulRight_antipode tensorMap_congr comulPow_tensorMap)
open scoped MonObj ComonObj HopfObj

universe w v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L)

section Phase

/-- The antipode inverts the powers of the phase element. -/
theorem phasePow_antipode (m : ℤ) : phasePow P m ≫ 𝒮 = phasePow P (-m) := by
  let : HopfObj (op H) := opHopfObj H
  refine Quiver.Hom.op_inj ?_
  rw [← dualPhasePow_opSystem, dualPhasePow, ← antipode_formZPow, ← dualPhasePow,
    dualPhasePow_opSystem]
  rfl

/-- Even powers of the antipode fix the powers of the phase element. -/
theorem phasePow_crossing_even (m : ℤ) {n : ℤ} (hn : Even n) (t : ℤ) :
    phasePow P m ≫ crossing P n t = phasePow P m := by
  have h1 (n : ℤ) : phasePow P m ≫ crossing P (n + 2) 0 = phasePow P m ≫ crossing P n 0 := by
    have h : crossing P (n + 2) 0 = 𝒮 ≫ 𝒮 ≫ crossing P n 0 := by
      rw [← crossing_one_zero P, crossing_comp_crossing, crossing_comp_crossing]
      congr 1
      omega
    rw [h, reassoc_of% phasePow_antipode P, reassoc_of% phasePow_antipode P, neg_neg]
  have h2 : phasePow P m ≫ crossing P n 0 = phasePow P m := by
    obtain ⟨j, rfl⟩ := hn
    induction j using Int.induction_on with
    | zero => rw [add_zero, crossing_zero_zero, Category.comp_id]
    | succ i ih => rw [add_add_add_comm, one_add_one_eq_two, h1, ih]
    | pred i ih =>
      rw [← h1, ← ih]
      congr 2
      omega
  have h3 : crossing P n t = crossing P n 0 ≫ crossing P 0 t := by
    rw [crossing_comp_crossing, add_zero, zero_add]
  rw [h3, reassoc_of% h2, phasePow_crossing]

/-- The product with a power of the phase element before an even power of the antipode. -/
theorem mulRight_crossing_even (m : ℤ) {n : ℤ} (hn : Even n) (t : ℤ) :
    mulRight (phasePow P m) ≫ crossing P n t = crossing P n t ≫ mulRight (phasePow P m) := by
  have := isBimonHom_crossing P hn t
  rw [mulRight_comp, phasePow_crossing_even P m hn]

/-- The product with a power of the phase element before an odd power of the antipode. -/
theorem mulRight_crossing_odd (m : ℤ) {n : ℤ} (hn : Odd n) (t : ℤ) :
    mulRight (phasePow P m) ≫ crossing P n t = crossing P n t ≫ mulLeft (phasePow P (-m)) := by
  have hn' := hn.sub_odd odd_one
  have := isBimonHom_crossing P hn' t
  have e : crossing P n t = 𝒮 ≫ crossing P (n - 1) t := by
    rw [← crossing_one_zero P, crossing_comp_crossing, add_sub_cancel, zero_add]
  rw [e, reassoc_of% mulRight_antipode (phasePow P m), phasePow_antipode, mulLeft_comp,
    phasePow_crossing_even P _ hn', Category.assoc]

/-- The product with a power of the phase element respects the coproduct. -/
theorem isComonHom_mulRight_phasePow (s : ℤ) : IsComonHom (mulRight (phasePow P s)) := by
  let : HopfObj (op H) := opHopfObj H
  have h := isMonHom_rightSlice (dualPhasePow (opSystem P) s)
  rw [dualPhasePow_opSystem, ← op_mulRight] at h
  exact ⟨Quiver.Hom.op_inj h.one_hom, Quiver.Hom.op_inj h.mul_hom⟩

end Phase

section Cointegrals

/-- The coproduct of the right cointegral in the other order. -/
theorem rightCointegral_comul : P.rightCointegral ≫ Δ = P.rightCointegral ≫ Δ ≫
    H ◁ (crossing P (-2) 0 ≫ mulLeft (phase P)) ≫ (β_ H H).hom := by
  let : HopfObj (op H) := opHopfObj H
  have h := congrArg Quiver.Hom.unop (mul_rightIntegral (opSystem P))
  rw [crossing_opSystem, dualPhase_opSystem, ← op_mulLeft, ← op_comp, neg_zero] at h
  simp only [unop_comp, Category.assoc] at h
  exact h

/-- **The coproduct of a twisted cointegral in the other order.** -/
theorem cointegral_comul (m : ℤ) : cointegral P m ≫ Δ = cointegral P m ≫ Δ ≫
    H ◁ (crossing P (2 * m) (m - 1) ≫ mulRight (phase P)) ≫ (β_ H H).hom := by
  have e : crossing P (2 * m) (m - 1) ≫ mulRight (phase P) =
      rightSlice (dualPhasePow P (-m)) ≫ leftSlice (dualPhasePow P m) ≫ crossing P (-2) 0 ≫
        mulLeft (phase P) := by
    have h := mulLeft_phasePow P 1
    rw [phasePow_one] at h
    rw [h, ← Category.assoc (rightSlice _), rightSlice_leftSlice_dualPhasePow,
      crossing_comp_crossing_assoc, crossing_comp_crossing_assoc]
    congr 2 <;> omega
  have h : rightSlice (dualPhasePow P m) ≫ rightSlice (dualPhasePow P (-m)) = 𝟙 H := by
    simpa using rightSlice_dualPhasePow_neg P (-m)
  have h' : cointegral P m = P.rightCointegral ≫ rightSlice (dualPhasePow P m) := rfl
  rw [e, h', Category.assoc, Category.assoc, rightSlice_comp_comul_assoc,
    ← whiskerLeft_comp_assoc, reassoc_of% h, whiskerLeft_comp_assoc,
    ← comul_rightSlice_whiskerRight_assoc, ← whisker_exchange_assoc, rightSlice_comp_comul]
  conv_lhs => rw [← Category.assoc, rightCointegral_comul]
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_naturality_left]

/-- The law of a twisted cointegral for a power of the phase element. -/
@[reassoc]
theorem cointegral_mulRight_phasePow (m s : ℤ) : cointegral P m ≫ mulRight (phasePow P s) =
    scale (qPow P (-(s * m))) (cointegral P m) := by
  have h : cointegral P m ≫ mulRight (phasePow P s) =
      (ρ_ L).inv ≫ L ◁ phasePow P s ≫ cointegral P m ▷ H ≫ μ := by
    rw [mulRight, rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  rw [h, cointegral_mul, ← whiskerLeft_comp_assoc, phasePow_dualPhasePow, mul_neg,
    whiskerLeft_unit, scale_comp, Category.id_comp, comp_scale, Iso.inv_hom_id_assoc]

/-- An odd power of the antipode leads the index `1 - m` to `m`. -/
theorem cointegral_crossing_odd (m : ℤ) : cointegral P (1 - m) ≫ crossing P (1 - 2 * m) 0 =
    scale (signScalar L (-1)) (cointegral P m) := by
  have e : crossing P (1 - 2 * m) 0 = 𝒮 ≫ crossing P (2 * -m) 0 := by
    rw [← crossing_one_zero P, crossing_comp_crossing, add_zero, mul_neg, sub_eq_add_neg]
  rw [e, reassoc_of% cointegral_antipode P (1 - m), sub_sub_cancel, scale_comp,
    cointegral_crossing_two, scale_scale, Category.assoc, qPow_comp, add_neg_cancel, qPow_zero,
    Category.comp_id]

/-- A power of the phase element and an even power of the antipode at every crossing of a lower
circle. -/
theorem cointegral_tensorMap {X : Type w} (m s a b : ℤ) (l : List X) {f : X → (H ⟶ H)}
    (hf : ∀ x ∈ l, f x = mulRight (phasePow P s) ≫ crossing P (2 * a) b) :
    cointegral P m ≫ comulPow H l.length ≫ tensorMap H f l =
      scale (qPow P (a - s * m)) (cointegral P m ≫ comulPow H l.length) := by
  have := isComonHom_mulRight_phasePow P s
  have := isBimonHom_crossing P (even_two_mul a) b
  have h : crossing P (2 * a) b = crossing P 0 b ≫ crossing P (2 * a) 0 := by
    rw [crossing_comp_crossing, zero_add, add_zero]
  have h' : cointegral P m ≫ mulRight (phasePow P s) ≫ crossing P (2 * a) b =
      scale (qPow P (a - s * m)) (cointegral P m) := by
    rw [cointegral_mulRight_phasePow_assoc, h, scale_comp, cointegral_crossing_assoc,
      cointegral_crossing_two, scale_scale, qPow_comp, neg_add_eq_sub]
  rw [tensorMap_congr H hf, comulPow_tensorMap, ← Category.assoc, h', scale_comp]

end Cointegrals

section Integrals

/-- A twisted integral after the product with a power of the phase element. -/
@[reassoc]
theorem mulRight_integral (j k : ℤ) :
    mulRight (phasePow P j) ≫ integral P k = integral P (k + j) := by
  have h (k : ℤ) : integral P k = mulRight (phasePow P k) ≫ P.rightIntegral := by
    simp only [integral, TypedIntegrals.twistedIntegral, mulRight, Category.assoc]
    rfl
  rw [h, h, mulRight_phasePow_comp_assoc, add_comm]

/-- An odd power of the antipode leads the index `1 - m` to `m`. -/
theorem crossing_odd_integral (m : ℤ) : crossing P (1 - 2 * m) 0 ≫ integral P (1 - m) =
    scale (signScalar L (-1)) (integral P m) := by
  let : HopfObj (op H) := opHopfObj H
  have h := cointegral_crossing_odd (opSystem P) m
  rw [cointegral_opSystem, cointegral_opSystem, signScalar_op P, crossing_opSystem, neg_zero] at h
  refine Quiver.Hom.op_inj (h.trans ?_)
  rw [scale_op]
  rfl

/-- The value of a twisted integral at a twisted cointegral. -/
@[reassoc]
theorem cointegral_integral (m k : ℤ) :
    cointegral P m ≫ integral P k = scale (qPow P (-(k * m))) (𝟙 L) := by
  have h := mulRight_integral P k 0
  have h0 : integral P 0 = P.rightIntegral := by
    let : HopfObj (op H) := opHopfObj H
    refine Quiver.Hom.op_inj ?_
    rw [← cointegral_opSystem, cointegral_zero]
    rfl
  rw [zero_add, h0] at h
  rw [← h, cointegral_mulRight_phasePow_assoc, scale_comp, cointegral_rightIntegral]

end Integrals

end AdditionalLemmas.Hennings
