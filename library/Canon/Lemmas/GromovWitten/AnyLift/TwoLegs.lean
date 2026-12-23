import Canon.Lemmas.Homfly.FangZong.GluedAmplitude
import Canon.Lemmas.TopologicalVertex.HodgeSide.Equality

/-!
# Two legs of the framed vertex

With parts on two legs only, the framed amplitude of the vertex is a sum over the diagrams `ν` of
the first leg.  The parts on the second leg enter through the value of a symmetric function at
`q^(ν+ρ)`: their product of power sums, framed.  In the framing this value is a polynomial, order
by order in the coupling, and without framing it is the product of the values of the power sums.

## Main definitions

* `GromovWitten.AnyLift.markValue`: the value for the parts on the second leg.

## Main results

* `GromovWitten.AnyLift.hodgeAmplitude_two_legs`: the vertex at weights with sum zero.
* `GromovWitten.AnyLift.exists_coeff_markValue_eq`: the value at small framings.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction TopologicalVertex.Continuation
open Homfly.TorusKnot (framing halfPow laurentMap halfPow_add)
open TopologicalVertex (couplingExpansion shiftedEval)

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The value at `q^(ν+ρ)` of the product of the power sums of `B` with the framing `f`. -/
def markValue (f : K) (ν : YoungDiagram) (B : Multiset ℕ) : LaurentSeries K :=
  eval (fun j => pointValues ν (j + 1)) (framing f (powerProduct B))

/-- The coordinates of a framed function. -/
theorem repr_framing (f : K) (G : MvPolynomial ℕ (LaurentSeries K)) (ν : YoungDiagram) :
    schurPowerBasis.repr (framing f G) ν =
      halfPow ((ν.kappa : K) * f) * schurPowerBasis.repr G ν := by
  classical
  refine LinearMap.congr_fun (schurPowerBasis.ext (f₁ := (Finsupp.lapply ν).comp
    (schurPowerBasis.repr.toLinearMap.comp (framing f)))
    (f₂ := (halfPow ((ν.kappa : K) * f)) • (Finsupp.lapply ν).comp
      schurPowerBasis.repr.toLinearMap) fun V => ?_) G
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
  rw [schurPowerBasis_apply, framing_schurPower, map_smul, Finsupp.smul_apply,
    ← schurPowerBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [smul_zero, smul_zero]

/-- **Two legs**: the amplitude is a sum over the diagrams of the first leg. -/
theorem amplitude_two_legs (f : Fin 3 → K) (A B : Multiset ℕ) :
    amplitude f A B 0 = (schurPowerBasis.repr (powerProduct A)).sum fun ν c =>
      c * (halfPow ((ν.kappa : K) * (1 + f 0)) *
        specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose)) *
          (HahnSeries.C (legSign B) * markValue (-(1 + f 1)) ν B) := by
  rw [amplitude_rotate, amplitude_eq_sum_shiftedPairing]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsupp : (schurPowerBasis.repr (framing (f 0) (powerProduct A))).support ⊆
      (schurPowerBasis.repr (powerProduct (L := LaurentSeries K) A)).support := fun ν h => by
    rw [Finsupp.mem_support_iff, repr_framing] at h
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h)
  rw [Finsupp.sum, sum_subset hsupp fun ν _ h => by
    rw [Finsupp.notMem_support_iff.1 h, zero_mul, zero_mul], Finsupp.sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [repr_framing, framing_powerProduct_zero, shiftedPairing_comm,
    Homfly.TorusKnot.shiftedPairing_one, markValue, mul_one_add, halfPow_add]
  ring

/-- The values of the Schur functions at `q^(ν+ρ)`. -/
theorem eval_schurPower (ν μ : YoungDiagram) :
    eval (fun j => pointValues (K := K) ν (j + 1)) (schurPower μ) =
      couplingExpansion (shiftedEval ν (schur ℚ μ)) := by
  rw [couplingExpansion_shiftedEval, schurPower, Homfly.TorusKnot.ringHom_specializePowerSum,
    specializePowerSum, specializePowerSum]
  refine congrArg (fun v => MvPolynomial.aeval v (schur ℚ μ)) (funext fun m => ?_)
  exact completeOfPowerSum_congr (fun k hk => by rw [eval_X, Nat.sub_add_cancel hk]) _

/-- The value for the parts on the second leg with a variable as framing. -/
def markSeries (ν : YoungDiagram) (B : Multiset ℕ) : LaurentSeries (Polynomial ℚ) :=
  (schurPowerBasis.repr (powerProduct B : MvPolynomial ℕ ℚ)).sum fun μ c =>
    algebraMap ℚ _ c * (halfPow ((μ.kappa : Polynomial ℚ) * Polynomial.X) *
      laurentMap Polynomial.C (couplingExpansion (shiftedEval ν (schur ℚ μ))))

/-- **The parts on the second leg** enter polynomially in the framing. -/
theorem markValue_eq_laurentMap (f : K) (ν : YoungDiagram) (B : Multiset ℕ) :
    markValue f ν B = laurentMap (Polynomial.aeval f).toRingHom (markSeries ν B) := by
  have hq : ∀ x : ℚ, laurentMap (Polynomial.aeval f).toRingHom
      (algebraMap ℚ (LaurentSeries (Polynomial ℚ)) x) = algebraMap ℚ (LaurentSeries K) x := fun x =>
    RingHom.congr_fun (RingHom.ext_rat ((laurentMap (Polynomial.aeval f).toRingHom).comp
      (algebraMap ℚ (LaurentSeries (Polynomial ℚ)))) (algebraMap ℚ _)) x
  have hC : (Polynomial.aeval f).toRingHom.comp Polynomial.C = algebraMap ℚ K := RingHom.ext_rat _ _
  rw [markValue, ← schurPowerBasis.linearCombination_repr (powerProduct B), repr_powerProduct,
    Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
      (h := fun μ c => c • schurPowerBasis μ) fun _ => zero_smul _ _, markSeries]
  simp only [map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_smul, schurPowerBasis_apply, framing_schurPower, smul_smul, smul_eval, eval_schurPower,
    map_mul, map_mul, hq, laurentMap_halfPow, show laurentMap (Polynomial.aeval f).toRingHom
      (laurentMap Polynomial.C (couplingExpansion (K := ℚ) (shiftedEval ν (schur ℚ μ)))) =
        laurentMap ((Polynomial.aeval f).toRingHom.comp Polynomial.C)
          (couplingExpansion (shiftedEval ν (schur ℚ μ))) from HahnSeries.ext rfl, hC,
    laurentMap_couplingExpansion]
  simp [mul_assoc]

/-- Without framing the power sums multiply. -/
theorem markValue_zero (ν : YoungDiagram) {B : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b) :
    markValue (0 : K) ν B = (B.map fun b => pointValues (K := K) ν b).prod := by
  have h0 : framing (0 : K) (powerProduct B) = powerProduct B :=
    LinearMap.congr_fun (schurPowerBasis.ext (f₁ := framing (0 : K)) (f₂ := LinearMap.id)
      fun V => by
        rw [schurPowerBasis_apply, framing_schurPower, mul_zero, Homfly.TorusKnot.halfPow_zero,
          one_smul, LinearMap.id_apply]) _
  rw [markValue, h0, powerProduct, map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun b hb => ?_)
  rw [Function.comp_apply, eval_X, Nat.sub_add_cancel (hB b hb)]

/-- **Small framings**: over the Laurent series in `ε` the value at a framing without constant term
is, order by order in the coupling, a power series in `ε`, and its constant term is the product of
the power sums. -/
theorem exists_coeff_markValue_eq {h : PowerSeries K} (h0 : PowerSeries.constantCoeff h = 0)
    (ν : YoungDiagram) {B : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b) (n : ℤ) :
    ∃ g : PowerSeries K,
      PowerSeries.constantCoeff g = (B.map fun b => pointValues (K := K) ν b).prod.coeff n ∧
        (markValue (h : LaurentSeries K) ν B).coeff n = g := by
  refine ⟨Polynomial.aeval h ((markSeries ν B).coeff n), ?_, ?_⟩
  · rw [← markValue_zero ν hB, markValue_eq_laurentMap]
    change (PowerSeries.constantCoeff : PowerSeries K →+* K).comp (Polynomial.aeval h).toRingHom _ =
      (Polynomial.aeval (0 : K)).toRingHom _
    refine RingHom.congr_fun (Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_) _
    simp [h0]
  · rw [markValue_eq_laurentMap]
    change (Polynomial.aeval (h : LaurentSeries K)).toRingHom _ =
      (HahnSeries.ofPowerSeries ℤ K).comp (Polynomial.aeval h).toRingHom _
    refine RingHom.congr_fun (Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_) _
    simp

/-- The parts on the three legs. -/
theorem legParts_two_legs (A B : Multiset ℕ) (i : Fin 3) :
    legParts (A.map (Prod.mk 0) + B.map (Prod.mk 1)) i = ![A, B, 0] i := by
  fin_cases i <;> simp [legParts, Multiset.filter_map]

/-- Weights with sum zero are generic as soon as the first two are. -/
theorem div_ne_ratCast {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) (i : Fin 3) (r : ℚ) : w (i + 2) / w i ≠ r := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  intro h
  fin_cases i
  · refine hirr (-1 - r) ?_
    push_cast
    rw [← h]
    simp
    field_simp
    linear_combination hs
  · refine hirr r⁻¹ ?_
    push_cast
    rw [← h]
    simp
  · have h' : w 1 / w 2 = r := h
    rw [div_eq_iff h2, show w 2 = -(w 0 + w 1) by linear_combination hs] at h'
    have hr : (1 + (r : K)) ≠ 0 := fun hr => by
      have e : (r : K) * w 0 = 0 := by linear_combination h' - w 1 * hr
      have hr0 : (r : K) = 0 := (mul_eq_zero.1 e).resolve_right h0
      rw [hr0, add_zero] at hr
      exact one_ne_zero hr
    refine hirr (-r / (1 + r)) ?_
    push_cast
    field_simp
    linear_combination h'

/-- **The vertex with two legs** at weights with sum zero: the Hodge amplitude of parts `A` on the
first leg and `B` on the second as a sum over the diagrams of the first. -/
theorem hodgeAmplitude_two_legs {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) {A B : Multiset ℕ} (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    TopologicalVertex.HodgeSide.hodgeAmplitude w (A.map (Prod.mk 0) + B.map (Prod.mk 1)) =
      HahnSeries.C (legSign B) * (schurPowerBasis.repr (powerProduct A)).sum fun ν c =>
        c * (halfPow ((ν.kappa : K) * (1 + w 1 / w 0)) *
          specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose)) *
            markValue (w 0 / w 1) ν B := by
  have h1 := hw 1
  rw [TopologicalVertex.HodgeSide.hodgeAmplitude_eq_markingAmplitude hw hs
    (div_ne_ratCast hw hs hirr) fun p hp => ?_, markingAmplitude, legParts_two_legs,
    legParts_two_legs, legParts_two_legs]
  · refine (amplitude_two_legs _ A B).trans ?_
    rw [Finsupp.sum, Finsupp.sum, mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    have e : -(1 + w (1 + 1) / w 1) = w 0 / w 1 := by
      rw [show w (1 + 1) = w 2 from rfl]
      field_simp
      linear_combination -hs
    rw [e, zero_add]
    ring
  · simp only [Multiset.mem_add, Multiset.mem_map] at hp
    rcases hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    exacts [hA a ha, hB b hb]

end GromovWitten.AnyLift
