/-
The generic parameters of the framed HOMFLY-PT skein over a field.
-/
import Canon.Lemmas.Homfly.SkeinCategory.GenericPoint

/-!
# The generic parameters over a field

The generic parameters over a field are the monomials `x`, `s`, `V` of the ring of Laurent
polynomials in three variables and a further variable `D` for the value of a circle.  For a natural
number `M` the specialisation at `M` puts, with `U = T ^ 2`,

`x = U⁻¹`, `s = U ^ M`, `V = U ^ (- M ^ 2)`, `D = [M] = ∑ s ^ (M - 1 - 2 i)`.

A polynomial in the generic parameters that vanishes at infinitely many `M` vanishes wherever
`(s - s⁻¹) D = V⁻¹ - V` and `s - s⁻¹` is not zero: up to a power of `s - s⁻¹` it is a Laurent
polynomial in three variables, whose monomials go to distinct powers of `T` for large `M`.

## Main results

* `FurtherTheory.HomflySkein.specialise`: the specialisations.
* `FurtherTheory.HomflySkein.evalParam`: the value at parameters in the field.
* `FurtherTheory.HomflySkein.evalParam_eq_zero`: the separation.
-/

universe w

noncomputable section

namespace FurtherTheory.HomflySkein

open Homfly.Generic (weight weight_ne)

variable (k : Type w) [Field k]

/-- Laurent polynomials in three variables. -/
abbrev Monomials : Type w := AddMonoidAlgebra k (ℤ × ℤ × ℤ)

/-- The ring of the generic parameters. -/
abbrev Parameters : Type w := Polynomial (Monomials k)

/-- A monomial as a unit. -/
def monomial (a : ℤ × ℤ × ℤ) : (Parameters k)ˣ :=
  Units.map (Polynomial.C : Monomials k →+* Parameters k).toMonoidHom
    { val := .single a 1
      inv := .single (-a) 1
      val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
      inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def] }

/-- The generic framing parameter. -/
abbrev xU : (Parameters k)ˣ := monomial k (1, 0, 0)

/-- The generic parameter of the crossing relation. -/
abbrev sU : (Parameters k)ˣ := monomial k (0, 1, 0)

/-- The generic parameter of the curl. -/
abbrev vU : (Parameters k)ˣ := monomial k (0, 0, 1)

/-- The generic coefficient of the oriented smoothing. -/
abbrev zU : Parameters k := (sU k : Parameters k) - (↑(sU k)⁻¹ : Parameters k)

variable {k}

/-- The value of the circle at `M`. -/
def circleAt (M : ℕ) : LaurentPolynomial k :=
  ∑ i ∈ Finset.range M, LaurentPolynomial.T (2 * M * ((M : ℤ) - 1 - 2 * i))

/-- The specialisation at `M`. -/
def specialise (M : ℕ) : Parameters k →+* LaurentPolynomial k :=
  Polynomial.eval₂RingHom (AddMonoidAlgebra.mapDomainRingHom k (weight 2 M)) (circleAt M)

/-- The specialisation of a monomial. -/
theorem specialise_monomial (M : ℕ) (a : ℤ × ℤ × ℤ) :
    specialise M (monomial k a : Parameters k) = LaurentPolynomial.T (weight 2 M a) := by
  rw [specialise, Polynomial.coe_eval₂RingHom]
  exact (Polynomial.eval₂_C _ _).trans AddMonoidAlgebra.mapDomain_single

/-- The specialisation of the inverse of a monomial. -/
theorem specialise_monomial_inv (M : ℕ) (a : ℤ × ℤ × ℤ) :
    specialise M (↑(monomial k a)⁻¹ : Parameters k) = LaurentPolynomial.T (-weight 2 M a) := by
  rw [← map_neg]
  exact specialise_monomial M (-a)

/-- The specialisation of the value of the circle. -/
theorem specialise_X (M : ℕ) : specialise M (Polynomial.X : Parameters k) = circleAt M := by
  simp [specialise]

/-- At every point `z D = V⁻¹ - V`. -/
theorem specialise_z_mul_X (M : ℕ) :
    specialise M (zU k) * specialise M Polynomial.X =
      specialise M ((↑(vU k)⁻¹ : Parameters k) - (vU k : Parameters k)) := by
  have hs : weight 2 M (0, 1, 0) = 2 * M := by simp [weight]
  have hv : weight 2 M (0, 0, 1) = -(2 * (M : ℤ) ^ 2) := by simp [weight]
  rw [specialise_X, zU, map_sub, map_sub, specialise_monomial, specialise_monomial_inv,
    specialise_monomial, specialise_monomial_inv, circleAt, Finset.mul_sum, hs, hv, neg_neg]
  have key : ∀ i ∈ Finset.range M,
      (LaurentPolynomial.T (2 * M) - LaurentPolynomial.T (-(2 * M)) : LaurentPolynomial k) *
          LaurentPolynomial.T (2 * M * ((M : ℤ) - 1 - 2 * i)) =
        LaurentPolynomial.T (2 * M * ((M : ℤ) - 2 * (i : ℕ))) -
          LaurentPolynomial.T (2 * M * ((M : ℤ) - 2 * ((i + 1 : ℕ) : ℤ))) := by
    intro i _
    rw [sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 2 <;> (push_cast; ring)
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub']
  congr 2 <;> (push_cast; ring)

/-- Up to a power of `z` every element is a Laurent polynomial in three variables, wherever
`z D = V⁻¹ - V`. -/
theorem exists_pow_mul_eq_C (f : Parameters k) : ∃ (d : ℕ) (g : Monomials k),
    ∀ {S : Type w} [CommRing S] (ψ : Parameters k →+* S),
      ψ (zU k) * ψ Polynomial.X = ψ ((↑(vU k)⁻¹ : Parameters k) - (vU k : Parameters k)) →
        ψ (zU k) ^ d * ψ f = ψ (Polynomial.C g) := by
  obtain ⟨v, hw⟩ : ∃ v : Monomials k, Polynomial.C v =
      (↑(vU k)⁻¹ : Parameters k) - (vU k : Parameters k) :=
    ⟨.single (-(0, 0, 1)) 1 - .single (0, 0, 1) 1, by
      rw [map_sub]
      rfl⟩
  obtain ⟨z', hz⟩ : ∃ z' : Monomials k, Polynomial.C z' = zU k :=
    ⟨.single (0, 1, 0) 1 - .single (-(0, 1, 0)) 1, by
      rw [map_sub]
      rfl⟩
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d, g, hg⟩ := hp
    obtain ⟨d', g', hg'⟩ := hq
    refine ⟨d + d', z' ^ d' * g + z' ^ d * g', fun ψ hψ => ?_⟩
    simp only [map_add, map_mul, map_pow, hz, ← hg ψ hψ, ← hg' ψ hψ, pow_add]
    ring
  | monomial n a =>
    refine ⟨n, v ^ n * a, fun ψ hψ => ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_pow, hw, ← hψ]
    ring

/-- A Laurent polynomial in three variables that vanishes at infinitely many `M` is zero. -/
theorem eq_zero_of_specialise_C (g : Monomials k)
    (h : ∀ B : ℕ, ∃ M ≥ B, specialise M (Polynomial.C g) = 0) : g = 0 := by
  classical
  obtain ⟨M, hM, h2⟩ := h (1 + g.coeff.support.sup fun a => 2 * (a.1.natAbs + a.2.1.natAbs))
  rw [specialise, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at h2
  have hinj : Set.InjOn (weight 2 M) g.coeff.support := by
    intro a ha b hb hab
    by_contra hne
    refine weight_ne hne ?_ hab
    have h3 := Finset.le_sup (f := fun a : ℤ × ℤ × ℤ => 2 * (a.1.natAbs + a.2.1.natAbs)) ha
    have h4 := Finset.le_sup (f := fun a : ℤ × ℤ × ℤ => 2 * (a.1.natAbs + a.2.1.natAbs)) hb
    simp only [Prod.fst_sub, Prod.snd_sub, ← Int.natCast_natAbs]
    have h5 := Int.natAbs_sub_le a.1 b.1
    have h6 := Int.natAbs_sub_le a.2.1 b.2.1
    omega
  ext a
  by_cases ha : a ∈ g.coeff.support
  · have h5 : (g.coeff.mapDomain (weight 2 M)) (weight 2 M a) = 0 := by
      have := congrArg (fun p : LaurentPolynomial k => p.coeff (weight 2 M a)) h2
      simpa using this
    rw [Finsupp.mapDomain_apply' _ _ subset_rfl hinj ha] at h5
    simpa using h5
  · simpa using Finsupp.notMem_support_iff.1 ha

/-- The value at parameters `x`, `s`, `V`, `d` in the field. -/
def evalParam (x s V : kˣ) (d : k) : Parameters k →+* k :=
  Polynomial.eval₂RingHom (AddMonoidAlgebra.lift k k (ℤ × ℤ × ℤ)
    { toFun := fun a => ((x ^ a.toAdd.1 * s ^ a.toAdd.2.1 * V ^ a.toAdd.2.2 : kˣ) : k)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← Units.val_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add,
          zpow_add, zpow_add, zpow_add, mul_mul_mul_comm (x ^ _), mul_mul_mul_comm] } :
        Monomials k →+* k) d

/-- The value of the parameters. -/
theorem evalParam_parameters (x s V : kˣ) (d : k) :
    Units.map (evalParam x s V d).toMonoidHom (xU k) = x ∧
      Units.map (evalParam x s V d).toMonoidHom (sU k) = s ∧
      Units.map (evalParam x s V d).toMonoidHom (vU k) = V ∧
      evalParam x s V d Polynomial.X = d := by
  refine ⟨Units.ext ?_, Units.ext ?_, Units.ext ?_, ?_⟩
  · show evalParam x s V d (Polynomial.C _) = _
    simp [evalParam]
  · show evalParam x s V d (Polynomial.C _) = _
    simp [evalParam]
  · show evalParam x s V d (Polynomial.C _) = _
    simp [evalParam]
  · simp [evalParam]

/-- Every element of the field is the value of a constant. -/
theorem evalParam_surjective (x s V : kˣ) (d : k) :
    Function.Surjective (evalParam x s V d) := fun c =>
  ⟨Polynomial.C (AddMonoidAlgebra.single 0 c), by simp [evalParam]⟩

/-- **Separation.**  An element that vanishes at infinitely many `M` vanishes at parameters with
`(s - s⁻¹) d = V⁻¹ - V` and `s - s⁻¹ ≠ 0`. -/
theorem evalParam_eq_zero (f : Parameters k) (h : ∀ B : ℕ, ∃ M ≥ B, specialise M f = 0)
    {x s V : kˣ} {d : k} (hs : (s : k) - (↑s⁻¹ : k) ≠ 0)
    (hd : ((s : k) - (↑s⁻¹ : k)) * d = (↑V⁻¹ : k) - V) : evalParam x s V d f = 0 := by
  obtain ⟨m, g, hg⟩ := exists_pow_mul_eq_C f
  obtain ⟨-, hS, hV, hD⟩ := evalParam_parameters x s V d
  have hz : evalParam x s V d (zU k) = (s : k) - (↑s⁻¹ : k) := (map_sub _ _ _).trans
    (congrArg₂ (· - ·) (congrArg Units.val hS) (congrArg (fun u : kˣ => (↑u⁻¹ : k)) hS))
  have hv : evalParam x s V d ((↑(vU k)⁻¹ : Parameters k) - (vU k : Parameters k)) =
      (↑V⁻¹ : k) - V := (map_sub _ _ _).trans
    (congrArg₂ (· - ·) (congrArg (fun u : kˣ => (↑u⁻¹ : k)) hV) (congrArg Units.val hV))
  have hg0 : g = 0 := eq_zero_of_specialise_C g fun B => by
    obtain ⟨M, hM, hf⟩ := h B
    exact ⟨M, hM, by rw [← hg _ (specialise_z_mul_X M), hf, mul_zero]⟩
  have h6 := hg (evalParam x s V d) (by rw [hz, hD, hv, hd])
  rw [hg0, map_zero, map_zero, hz] at h6
  exact (mul_eq_zero.1 h6).resolve_left (pow_ne_zero _ hs)

end FurtherTheory.HomflySkein

end
