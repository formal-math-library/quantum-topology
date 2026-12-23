/-
The Hecke algebra injects into the endomorphisms of upward points of the skein category.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.GenericParameters
import Canon.Lemmas.Homfly.SkeinCategory.Evaluation
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Faithfulness of the Hecke algebra in the skein category

Over a field, let `z = s - s⁻¹` be not zero and let a circle be `(V⁻¹ - V) / z`, where `V` is the
parameter of the curl.  Then the Hecke algebra with `T² = z T + 1` acts faithfully on `n` upward
points of the skein category: the parameters are values of generic ones, and those are separated by
the vector functors of quantum `sl(M)` for the odd `M ≥ n`.

## Main results

* `FurtherTheory.HomflySkein.heckeEnd_injective`: the faithfulness.
* `FurtherTheory.HomflySkein.heckeEquiv`: the resulting isomorphism.
-/

open CategoryTheory MonoidalCategory BraidRep SLnSkein TangleB

noncomputable section

namespace FurtherTheory.HomflySkein

open Homfly

variable (k : Type) [Field k]

/-- The field of rational functions in one variable. -/
abbrev RationalField : Type := FractionRing (LaurentPolynomial k)

/-- The variable as a unit of the field of rational functions. -/
def tU : (RationalField k)ˣ :=
  Units.map (algebraMap (LaurentPolynomial k) (RationalField k)).toMonoidHom
    (LaurentPolynomial.isUnit_T 1).unit

variable {k}

/-- The monomials in the field of rational functions. -/
theorem algebraMap_T (m : ℤ) :
    algebraMap (LaurentPolynomial k) (RationalField k) (LaurentPolynomial.T m) =
      ((tU k ^ m : (RationalField k)ˣ) : RationalField k) := by
  rw [tU, Units.val_zpow_eq_zpow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, IsUnit.unit_spec]
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [LaurentPolynomial.T_add, map_mul, ih, zpow_add_one₀]
    exact ((LaurentPolynomial.isUnit_T 1).map _).ne_zero
  | pred m ih =>
    have h0 : algebraMap (LaurentPolynomial k) (RationalField k) (LaurentPolynomial.T 1) ≠ 0 :=
      ((LaurentPolynomial.isUnit_T 1).map _).ne_zero
    rw [zpow_sub_one₀ h0, ← ih, eq_mul_inv_iff_mul_eq₀ h0, ← map_mul, ← LaurentPolynomial.T_add,
      sub_add_cancel]

/-- The specialisation at `M` in the field of rational functions. -/
def toField (M : ℕ) : Parameters k →+* RationalField k :=
  (algebraMap (LaurentPolynomial k) (RationalField k)).comp (specialise M)

/-- The value of a monomial at `M`. -/
theorem toField_monomial (M : ℕ) (a : ℤ × ℤ × ℤ) :
    Units.map (toField M).toMonoidHom (monomial k a) = tU k ^ Generic.weight 2 M a :=
  Units.ext ((congrArg _ (specialise_monomial M a)).trans (algebraMap_T _))

/-- The parameters at `M`. -/
theorem toField_parameters (M : ℕ) :
    Units.map (toField M).toMonoidHom (xU k) = (tU k ^ 2)⁻¹ ∧
    toField M (zU k) = (qParam M (tU k) : RationalField k) -
      (↑(qParam M (tU k))⁻¹ : RationalField k) ∧
    (1 ≤ M → toField M ((xU k : Parameters k) * (↑(vU k)⁻¹ : Parameters k)) =
      (((tU k ^ 2) ^ (M ^ 2 - 1) : (RationalField k)ˣ) : RationalField k)) ∧
    toField M (Polynomial.X : Parameters k) = ∑ i ∈ Finset.range M,
      (((qParam M (tU k)) ^ ((M : ℤ) - 1 - 2 * i) : (RationalField k)ˣ) : RationalField k) := by
  have hs : Units.map (toField M).toMonoidHom (sU k) = qParam M (tU k) := by
    rw [toField_monomial, qParam, ← zpow_natCast]
    congr 1
    simp [Generic.weight]
  refine ⟨?_, ?_, fun hM => ?_, ?_⟩
  · rw [toField_monomial, ← zpow_natCast, ← zpow_neg]
    congr 1
  · rw [zU, map_sub, ← hs]
    rfl
  · refine (congrArg Units.val (map_mul (Units.map (toField M).toMonoidHom) (xU k)
      (vU k)⁻¹)).trans (congrArg Units.val ?_)
    rw [map_inv, toField_monomial, toField_monomial, ← zpow_neg, ← zpow_add, ← pow_mul,
      ← zpow_natCast]
    congr 1
    push_cast [Nat.one_le_pow 2 M hM]
    simp only [Generic.weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  · rw [toField, RingHom.comp_apply, specialise_X, circleAt, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraMap_T, qParam, ← zpow_natCast (tU k), ← zpow_mul]
    push_cast
    rfl

variable (x V s : kˣ) {z δ : k}

/-- **The Hecke algebra acts faithfully on upward points of the skein category**, when
`z = s - s⁻¹` is not zero and the value `δ` of a circle is `(V⁻¹ - V) / z`. -/
theorem heckeEnd_injective (hz : z = (s : k) - (↑s⁻¹ : k)) (hz0 : z ≠ 0)
    (hδ : z * δ = (↑V⁻¹ : k) - V) (n : ℕ) :
    Function.Injective (heckeEnd x z (SkeinCategory.obj x V z δ [false])
      (SkeinCategory.crossing_point x V z δ) n) := by
  subst hz
  choose F iF hY hkink hcirc hinj using
    fun i : {M : ℕ // Odd M ∧ n ≤ M} => exists_vectorFunctor (tU k) i.2.1
  have hp := fun i : {M : ℕ // Odd M ∧ n ≤ M} => toField_parameters (k := k) i.1
  have hinj' : ∀ (i : {M : ℕ // Odd M ∧ n ≤ M}) (x : (RationalField k)ˣ) (w : RationalField k)
      (h : (↑x⁻¹ : RationalField k) • (β_ ((F i).obj (FT.of [false]))
          ((F i).obj (FT.of [false]))).hom -
        (x : RationalField k) •
          (β_ ((F i).obj (FT.of [false])) ((F i).obj (FT.of [false]))).inv =
          w • 𝟙 ((F i).obj (FT.of [false]) ⊗ (F i).obj (FT.of [false]))),
      x = (tU k ^ 2)⁻¹ →
      w = (qParam i.1 (tU k) : RationalField k) - (↑(qParam i.1 (tU k))⁻¹ : RationalField k) →
      Function.Injective (heckeEnd x w ((F i).obj (FT.of [false])) h n) := by
    rintro i _ _ h rfl rfl
    exact hinj i n i.2.2
  obtain ⟨hx, hs, hV, hd⟩ := evalParam_parameters x s V δ
  refine heckeEnd_injective_of_evaluations (evalParam x s V δ) (evalParam_surjective x s V δ)
    (fun i => toField i.1)
    (fun r hr => evalParam_eq_zero r (fun B => ⟨2 * max B n + 1, by omega, ?_⟩) hz0 hδ) F
    (x := xU k) (V := vU k) (z := zU k) (δ := Polynomial.X) ?_ ?_ ?_ ?_ hx hV ?_ hd
  · exact FaithfulSMul.algebraMap_injective _ (RationalField k)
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
  · exact (map_sub _ _ _).trans
      (congrArg₂ (· - ·) (congrArg Units.val hs) (congrArg (fun u : kˣ => (↑u⁻¹ : k)) hs))

/-- **The endomorphisms of `n` upward points are the Hecke algebra** with `T² = z T + 1`, when
`z = s - s⁻¹` is not zero and the value `δ` of a circle is `(V⁻¹ - V) / z`. -/
def heckeEquiv (hz : z = (s : k) - (↑s⁻¹ : k)) (hz0 : z ≠ 0) (hδ : z * δ = (↑V⁻¹ : k) - V)
    (n : ℕ) :
    HeckeAlgebraB k z 1 n ≃ₐ[k] End (tensorPow (SkeinCategory.obj x V z δ [false]) n) :=
  AlgEquiv.ofBijective _ ⟨heckeEnd_injective x V s hz hz0 hδ n,
    SkeinCategory.heckeEnd_surjective x V z δ n⟩

/-- The image of a generator is `x⁻¹` times the crossing of the neighbours. -/
theorem heckeEquiv_T (hz : z = (s : k) - (↑s⁻¹ : k)) (hz0 : z ≠ 0)
    (hδ : z * δ = (↑V⁻¹ : k) - V) (n : ℕ) (i : Fin (n - 1)) :
    heckeEquiv x V s hz hz0 hδ n (HeckeAlgebraB.T z 1 i) =
      (↑x⁻¹ : k) • End.of (rep (SkeinCategory.obj x V z δ [false]) n
        (Braid.BraidGroup.σ i)).hom :=
  heckeEnd_T x z _ _ n i

end FurtherTheory.HomflySkein

end
