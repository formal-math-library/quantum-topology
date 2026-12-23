import Canon.Lemmas.FurtherTheory.HomflySkein.GenericParameters
import Canon.Published3.Homfly.RankSpecialisation

/-!
# The specialisation of generic HOMFLYPT parameters over a field

Some proofs specialise generic parameters `x`, `s`, `v` and `δ` over a field `k` to Laurent
polynomials in a variable `T`, by `FurtherTheory.HomflySkein.specialise`.  With `z = s - s⁻¹` this
is the official specialisation of the HOMFLYPT parameters to `sl_M` at `t = T ^ 2`: it is the
extension of the official one to the coefficients in `k` and to the parameter `s`, whose value is
`t ^ M`.

## Main results

* `Published3.Links.HomflySpecialisation.specialise_generic`: the values agree.
* `Published3.Links.HomflySpecialisation.eq_specialise_iff`: the values, the coefficients and the
  value of `s` determine the specialisation.
-/

noncomputable section

namespace Published3.Links.HomflySpecialisation

open FurtherTheory.HomflySkein HomflyRank
open LaurentPolynomial (T)

variable (k : Type*) [Field k]

/-- The unit `T ^ 2` of the Laurent polynomials. -/
def square : (LaurentPolynomial k)ˣ where
  val := T 2
  inv := T (-2)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

/-- The official parameters over a field. -/
def genericValue : Parameter → Parameters k
  | .x false => (xU k : Parameters k)
  | .x true => (↑(xU k)⁻¹ : Parameters k)
  | .v false => (vU k : Parameters k)
  | .v true => (↑(vU k)⁻¹ : Parameters k)
  | .z => zU k
  | .loop => Polynomial.X

/-- A polynomial in the official parameters, read over a field. -/
def generic : MvPolynomial Parameter ℤ →+* Parameters k :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (genericValue k)

variable {k}

/-- The powers of `T ^ 2`. -/
theorem square_zpow (n : ℤ) : ((square k ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
    T (2 * n) := by
  have h : ∀ n : ℕ, ((square k ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
      T (2 * n) := fun n => by
    rw [Units.val_pow_eq_pow_val, square, LaurentPolynomial.T_pow, mul_comm]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← LaurentPolynomial.T_add]
    simp

/-- **The values agree**: a polynomial in the parameters has the official value at `t = T ^ 2`. -/
theorem specialise_generic (M : ℕ) (p : MvPolynomial Parameter ℤ) :
    specialise M (generic k p) = slSpecialisation (square k) M (Ideal.Quotient.mk relations p) := by
  have h : (specialise M).comp (generic k) =
      (slSpecialisation (square k) M).comp (Ideal.Quotient.mk relations) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
    rw [RingHom.comp_apply, generic, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      RingHom.comp_apply, slSpecialisation, Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X]
    rcases i with (_ | _) | (_ | _) | _ | _
    all_goals simp only [genericValue, slValue, homflyRankParameters, specialise_monomial,
      specialise_monomial_inv, map_sub, specialise_X, ← zpow_natCast, ← zpow_neg, square_zpow]
    · simp [Homfly.Generic.weight, square]
    · simp [Homfly.Generic.weight, square]
    · simp [Homfly.Generic.weight, sq]
    · simp [Homfly.Generic.weight, sq]
    · simp [Homfly.Generic.weight]
    · rw [circleAt, QuantumGroup.qInt_natCast]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zpow_mul, square_zpow, mul_assoc]
  exact DFunLike.congr_fun h p

/-- The specialisation over `k` is the homomorphism that has the official values, keeps the elements
of `k` and sends the parameter `s` to `t ^ M`, for `t = T ^ 2`. -/
theorem eq_specialise_iff {M : ℕ} {φ : Parameters k →+* LaurentPolynomial k} :
    φ = specialise M ↔ φ.comp (generic k) =
        (slSpecialisation (square k) M).comp (Ideal.Quotient.mk relations) ∧
      (∀ c, φ (Polynomial.C (AddMonoidAlgebra.single 0 c)) = LaurentPolynomial.C c) ∧
        φ (sU k : Parameters k) = (square k ^ M : (LaurentPolynomial k)ˣ) := by
  have hC : ∀ c, specialise M (Polynomial.C (AddMonoidAlgebra.single 0 c) : Parameters k) =
      LaurentPolynomial.C c := fun c => by
    rw [specialise, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact AddMonoidAlgebra.mapDomain_single.trans (by rw [map_zero]; rfl)
  have hS : specialise M (sU k : Parameters k) = (square k ^ M : (LaurentPolynomial k)ˣ) := by
    rw [specialise_monomial, ← zpow_natCast, square_zpow]
    simp [Homfly.Generic.weight]
  constructor
  · rintro rfl
    exact ⟨RingHom.ext (specialise_generic M), hC, hS⟩
  · rintro ⟨h, hc, hs⟩
    have hg : ∀ p, φ (generic k p) = specialise M (generic k p) := fun p =>
      (DFunLike.congr_fun h p).trans (specialise_generic M p).symm
    have hX : ∀ i, φ (genericValue k i) = specialise M (genericValue k i) := fun i => by
      simpa [generic] using hg (MvPolynomial.X i)
    let m : Multiplicative (ℤ × ℤ × ℤ) →* (Parameters k)ˣ :=
      { toFun := fun a => monomial k a.toAdd
        map_one' := Units.ext rfl
        map_mul' := fun a b => Units.ext (by
          simp [monomial, ← map_mul, AddMonoidAlgebra.single_mul_single]) }
    have hm : ∀ a : ℤ × ℤ × ℤ,
        monomial k a = xU k ^ a.1 * sU k ^ a.2.1 * vU k ^ a.2.2 := fun a => by
      show m (.ofAdd a) = m (.ofAdd _) ^ _ * m (.ofAdd _) ^ _ * m (.ofAdd _) ^ _
      rw [← map_zpow m, ← map_zpow m, ← map_zpow m, ← map_mul m, ← map_mul m, ← ofAdd_zsmul,
        ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_add]
      simp
    have hu : Units.map φ.toMonoidHom (xU k) = Units.map (specialise M).toMonoidHom (xU k) ∧
        Units.map φ.toMonoidHom (sU k) = Units.map (specialise M).toMonoidHom (sU k) ∧
        Units.map φ.toMonoidHom (vU k) = Units.map (specialise M).toMonoidHom (vU k) :=
      ⟨Units.ext (hX (.x false)), Units.ext (hs.trans hS.symm), Units.ext (hX (.v false))⟩
    refine Polynomial.ringHom_ext (DFunLike.congr_fun (f := φ.comp Polynomial.C)
      (g := (specialise M).comp Polynomial.C) (AddMonoidAlgebra.ringHom_ext (fun c => ?_)
        fun a => ?_)) (hX .loop)
    · exact (hc c).trans (hC c).symm
    · refine congrArg Units.val (show Units.map φ.toMonoidHom (monomial k a) =
        Units.map (specialise M).toMonoidHom (monomial k a) from ?_)
      rw [hm a]
      simp only [map_mul, map_zpow, hu]

end Published3.Links.HomflySpecialisation
