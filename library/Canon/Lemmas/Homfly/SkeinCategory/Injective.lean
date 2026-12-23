/-
The Hecke algebra injects into the endomorphisms of upward points of the skein category.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Evaluation
import Canon.Lemmas.Homfly.SkeinCategory.GenericPoint
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Faithfulness of the Hecke algebra in the skein category at `sl(N)`

At `x = v⁻¹`, `s = v ^ N`, `V = s ^ (-N)` and a circle `[N]`, for every non-zero complex number
`v`, the Hecke algebra with `T² = (s - s⁻¹) T + 1` acts faithfully on `n` upward points, also when
it is larger than the image in the tensor powers of the vector representation of quantum `sl(N)`:
the parameters are values of generic ones, and those are separated by the vector functors of
`sl(M)` for the odd `M ≥ n`.

## Main results

* `Homfly.SkeinCategory.heckeEnd_injective`: the faithfulness.
-/

open CategoryTheory MonoidalCategory BraidRep SLnSkein TangleB

noncomputable section

namespace Homfly

/-- The field of rational functions in one variable. -/
abbrev LaurentField : Type := FractionRing (LaurentPolynomial ℂ)

/-- The variable as a unit of the field of rational functions. -/
def laurentUnit : LaurentFieldˣ :=
  Units.map (algebraMap (LaurentPolynomial ℂ) LaurentField).toMonoidHom
    (LaurentPolynomial.isUnit_T 1).unit

/-- The monomials in the field of rational functions. -/
theorem algebraMap_T (m : ℤ) :
    algebraMap (LaurentPolynomial ℂ) LaurentField (LaurentPolynomial.T m) =
      ((laurentUnit ^ m : LaurentFieldˣ) : LaurentField) := by
  rw [laurentUnit, Units.val_zpow_eq_zpow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, IsUnit.unit_spec]
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [LaurentPolynomial.T_add, map_mul, ih, zpow_add_one₀]
    exact ((LaurentPolynomial.isUnit_T 1).map _).ne_zero
  | pred m ih =>
    have h0 : algebraMap (LaurentPolynomial ℂ) LaurentField (LaurentPolynomial.T 1) ≠ 0 :=
      ((LaurentPolynomial.isUnit_T 1).map _).ne_zero
    rw [zpow_sub_one₀ h0, ← ih, eq_mul_inv_iff_mul_eq₀ h0, ← map_mul, ← LaurentPolynomial.T_add,
      sub_add_cancel]

namespace Generic

/-- Every complex number is the value of a constant. -/
theorem evalAt_surjective (N : ℕ) (v : ℂˣ) : Function.Surjective (evalAt N v) := fun c => by
  refine ⟨Polynomial.C (AddMonoidAlgebra.single 0 c), ?_⟩
  rw [evalAt, RingHom.comp_apply, specialise, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
  exact LaurentPolynomial.eval₂_C _ _ c

/-- The specialisation at `(2, M)` in the field of rational functions. -/
def toField (M : ℕ) : Ring →+* LaurentField :=
  (algebraMap (LaurentPolynomial ℂ) LaurentField).comp (specialise 2 M)

/-- The parameters at `(2, M)`. -/
theorem toField_parameters (M : ℕ) :
    Units.map (toField M).toMonoidHom xU = (laurentUnit ^ 2)⁻¹ ∧
    toField M z = (qParam M laurentUnit : LaurentField) -
      (↑(qParam M laurentUnit)⁻¹ : LaurentField) ∧
    (1 ≤ M → toField M ((xU : Ring) * (↑vU⁻¹ : Ring)) =
      (((laurentUnit ^ 2) ^ (M ^ 2 - 1) : LaurentFieldˣ) : LaurentField)) ∧
    toField M δ = ∑ i ∈ Finset.range M,
      (((qParam M laurentUnit) ^ ((M : ℤ) - 1 - 2 * i) : LaurentFieldˣ) : LaurentField) := by
  refine ⟨Units.ext ?_, ?_, fun hM => ?_, ?_⟩
  · show toField M (xU : Ring) = _
    rw [toField, RingHom.comp_apply, (specialise_xU 2 M).1, algebraMap_T, zpow_neg]
    norm_cast
  · rw [z, map_sub, toField, RingHom.comp_apply, RingHom.comp_apply, (specialise_sU 2 M).1,
      (specialise_sU 2 M).2, algebraMap_T, algebraMap_T, qParam, zpow_neg]
    norm_cast
  · rw [map_mul, toField, RingHom.comp_apply, RingHom.comp_apply, (specialise_xU 2 M).1,
      (specialise_vU 2 M).2, ← map_mul, ← LaurentPolynomial.T_add, algebraMap_T, ← pow_mul,
      ← zpow_natCast laurentUnit]
    congr 2
    push_cast [Nat.one_le_pow 2 M hM]
    ring
  · rw [toField, RingHom.comp_apply, specialise_δ, circleAt, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraMap_T, qParam, ← zpow_natCast laurentUnit, ← zpow_mul]
    push_cast
    rfl

end Generic

/-- **The Hecke algebra acts faithfully on upward points of the skein category.** -/
theorem SkeinCategory.heckeEnd_injective {N : ℕ} (hN : N ≠ 0) (v : ℂˣ) {z δ : ℂ}
    (hz : z = ((v ^ N : ℂˣ) : ℂ) - (↑(v ^ N)⁻¹ : ℂ))
    (hδ : δ = ∑ i ∈ Finset.range N, (((v ^ N) ^ ((N : ℤ) - 1 - 2 * i) : ℂˣ) : ℂ)) (n : ℕ) :
    Function.Injective (heckeEnd v⁻¹ z (SkeinCategory.obj v⁻¹ ((v ^ N) ^ N)⁻¹ z δ [false])
      (SkeinCategory.crossing_point v⁻¹ ((v ^ N) ^ N)⁻¹ z δ) n) := by
  choose F iF hY hkink hcirc hinj using
    fun i : {M : ℕ // Odd M ∧ n ≤ M} => exists_vectorFunctor laurentUnit i.2.1
  have hp := fun i : {M : ℕ // Odd M ∧ n ≤ M} => Generic.toField_parameters i.1
  have he := Generic.evalAt_parameters N v
  have hinj' : ∀ (i : {M : ℕ // Odd M ∧ n ≤ M}) (x : LaurentFieldˣ) (w : LaurentField)
      (h : (↑x⁻¹ : LaurentField) • (β_ ((F i).obj (FT.of [false]))
          ((F i).obj (FT.of [false]))).hom -
        (x : LaurentField) • (β_ ((F i).obj (FT.of [false])) ((F i).obj (FT.of [false]))).inv =
          w • 𝟙 ((F i).obj (FT.of [false]) ⊗ (F i).obj (FT.of [false]))),
      x = (laurentUnit ^ 2)⁻¹ →
      w = (qParam i.1 laurentUnit : LaurentField) -
        (↑(qParam i.1 laurentUnit)⁻¹ : LaurentField) →
      Function.Injective (heckeEnd x w ((F i).obj (FT.of [false])) h n) := by
    rintro i _ _ h rfl rfl
    exact hinj i n i.2.2
  refine heckeEnd_injective_of_evaluations (Generic.evalAt N v) (Generic.evalAt_surjective N v)
    (fun i => Generic.toField i.1) (fun r hr => ?_) F (x := Generic.xU) (V := Generic.vU)
    (z := Generic.z) (δ := Generic.δ) ?_ ?_ ?_ ?_ (Units.ext he.1) ?_ (he.2.2.1.trans hz.symm)
    (he.2.2.2.2.trans hδ.symm)
  · show LaurentPolynomial.eval₂ _ _ (Generic.specialise 1 N r) = 0
    rw [Generic.specialise_eq_zero r (fun B => ⟨2 * max B n + 1, by omega, ?_⟩) hN, map_zero]
    exact FaithfulSMul.algebraMap_injective _ LaurentField
      ((hr ⟨2 * max B n + 1, odd_two_mul_add_one _, by omega⟩).trans (map_zero _).symm)
  · intro i
    rw [(hp i).2.2.1 i.2.1.pos]
    exact hkink i
  · intro i
    rw [(hp i).2.2.2]
    exact hcirc i
  · intro i
    rw [(hp i).1, (hp i).2.1]
    exact hY i
  · intro i
    exact hinj' i _ _ _ (hp i).1 (hp i).2.1
  · rw [← inv_inj, ← map_inv, inv_inv]
    exact Units.ext he.2.2.2.1

end Homfly

end
