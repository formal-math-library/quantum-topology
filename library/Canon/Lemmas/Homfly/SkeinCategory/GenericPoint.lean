/-
The generic parameters of the framed HOMFLY-PT skein and their specialisations.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic

/-!
# The generic parameters and their specialisations

The generic parameters are the monomials `x`, `s`, `V` of the ring of Laurent polynomials in
three variables and a further variable `D` for the value of a circle.  For a natural number `M`
and a factor `e` the specialisation at `(e, M)` puts, with `U = T ^ e`,

`x = U⁻¹`, `s = U ^ M`, `V = U ^ (- M ^ 2)`, `D = [M] = ∑ s ^ (M - 1 - 2 i)`.

A polynomial in the generic parameters that vanishes at `(2, M)` for infinitely many `M` vanishes
at `(1, N)` for every `N ≠ 0`: up to a power of `s - s⁻¹` it is a Laurent polynomial in three
variables, whose monomials go to distinct powers of `T` for large `M`.

## Main results

* `Homfly.Generic.specialise`: the specialisations.
* `Homfly.Generic.specialise_eq_zero`: the separation.
* `Homfly.Generic.evalAt`: the value at a non-zero complex number.
-/

noncomputable section

namespace Homfly.Generic

/-- Laurent polynomials in three variables. -/
abbrev Monomials : Type := AddMonoidAlgebra ℂ (ℤ × ℤ × ℤ)

/-- The ring of the generic parameters. -/
abbrev Ring : Type := Polynomial Monomials

/-- A monomial as a unit. -/
def monomial (a : ℤ × ℤ × ℤ) : Monomialsˣ where
  val := .single a 1
  inv := .single (-a) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

/-- The generic framing parameter. -/
def xU : Ringˣ := Units.map (Polynomial.C : Monomials →+* Ring).toMonoidHom (monomial (1, 0, 0))

/-- The generic parameter of the crossing relation. -/
def sU : Ringˣ := Units.map (Polynomial.C : Monomials →+* Ring).toMonoidHom (monomial (0, 1, 0))

/-- The generic parameter of the curl. -/
def vU : Ringˣ := Units.map (Polynomial.C : Monomials →+* Ring).toMonoidHom (monomial (0, 0, 1))

/-- The generic coefficient of the oriented smoothing. -/
abbrev z : Ring := (sU : Ring) - (↑sU⁻¹ : Ring)

/-- The generic value of the circle. -/
abbrev δ : Ring := Polynomial.X

/-- The exponent of a monomial at `(e, M)`. -/
def weight (e : ℤ) (M : ℕ) : ℤ × ℤ × ℤ →+ ℤ where
  toFun a := e * (-a.1 + M * a.2.1 - (M : ℤ) ^ 2 * a.2.2)
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The value of the circle at `(e, M)`. -/
def circleAt (e : ℤ) (M : ℕ) : LaurentPolynomial ℂ :=
  ∑ i ∈ Finset.range M, LaurentPolynomial.T (e * M * ((M : ℤ) - 1 - 2 * i))

/-- The specialisation at `(e, M)`. -/
def specialise (e : ℤ) (M : ℕ) : Ring →+* LaurentPolynomial ℂ :=
  Polynomial.eval₂RingHom (AddMonoidAlgebra.mapDomainRingHom ℂ (weight e M)) (circleAt e M)

/-- The specialisation of a monomial. -/
theorem specialise_monomial (e : ℤ) (M : ℕ) (a : ℤ × ℤ × ℤ) :
    specialise e M (Polynomial.C ↑(monomial a)) = LaurentPolynomial.T (weight e M a) := by
  rw [specialise, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  exact AddMonoidAlgebra.mapDomain_single

/-- The specialisation of the framing parameter and of its inverse. -/
theorem specialise_xU (e : ℤ) (M : ℕ) :
    specialise e M (xU : Ring) = LaurentPolynomial.T (-e) ∧
      specialise e M (↑xU⁻¹ : Ring) = LaurentPolynomial.T e := by
  constructor
  · refine (specialise_monomial e M (1, 0, 0)).trans (congrArg _ ?_)
    simp [weight]
  · refine (specialise_monomial e M (-(1, 0, 0))).trans (congrArg _ ?_)
    simp [weight]

/-- The specialisation of the crossing parameter and of its inverse. -/
theorem specialise_sU (e : ℤ) (M : ℕ) :
    specialise e M (sU : Ring) = LaurentPolynomial.T (e * M) ∧
      specialise e M (↑sU⁻¹ : Ring) = LaurentPolynomial.T (-(e * M)) := by
  constructor
  · refine (specialise_monomial e M (0, 1, 0)).trans (congrArg _ ?_)
    simp [weight]
  · refine (specialise_monomial e M (-(0, 1, 0))).trans (congrArg _ ?_)
    simp [weight]

/-- The specialisation of the curl parameter and of its inverse. -/
theorem specialise_vU (e : ℤ) (M : ℕ) :
    specialise e M (vU : Ring) = LaurentPolynomial.T (-(e * (M : ℤ) ^ 2)) ∧
      specialise e M (↑vU⁻¹ : Ring) = LaurentPolynomial.T (e * (M : ℤ) ^ 2) := by
  constructor
  · refine (specialise_monomial e M (0, 0, 1)).trans (congrArg _ ?_)
    simp [weight]
  · refine (specialise_monomial e M (-(0, 0, 1))).trans (congrArg _ ?_)
    simp [weight]

/-- The specialisation of the value of the circle. -/
theorem specialise_δ (e : ℤ) (M : ℕ) : specialise e M δ = circleAt e M := by
  simp [specialise, δ]

/-- At every point `z D = V⁻¹ - V`. -/
theorem specialise_z_mul_δ (e : ℤ) (M : ℕ) :
    specialise e M z * specialise e M δ =
      specialise e M ((↑vU⁻¹ : Ring) - (vU : Ring)) := by
  rw [specialise_δ, z, map_sub, map_sub, (specialise_sU e M).1, (specialise_sU e M).2,
    (specialise_vU e M).1, (specialise_vU e M).2, circleAt, Finset.mul_sum]
  have key : ∀ i ∈ Finset.range M,
      (LaurentPolynomial.T (e * M) - LaurentPolynomial.T (-(e * M)) : LaurentPolynomial ℂ) *
          LaurentPolynomial.T (e * M * ((M : ℤ) - 1 - 2 * i)) =
        LaurentPolynomial.T (e * M * ((M : ℤ) - 2 * (i : ℕ))) -
          LaurentPolynomial.T (e * M * ((M : ℤ) - 2 * ((i + 1 : ℕ) : ℤ))) := by
    intro i _
    rw [sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 2 <;> (push_cast; ring)
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub']
  congr 2 <;> (push_cast; ring)

/-- Up to a power of `z` every element is a Laurent polynomial in three variables, at every
point. -/
theorem exists_pow_mul_eq_C (f : Ring) : ∃ (d : ℕ) (g : Monomials), ∀ e M,
    specialise e M z ^ d * specialise e M f = specialise e M (Polynomial.C g) := by
  obtain ⟨w, hw⟩ : ∃ w : Monomials, Polynomial.C w = (↑vU⁻¹ : Ring) - (vU : Ring) :=
    ⟨(↑(monomial (0, 0, 1))⁻¹ : Monomials) - monomial (0, 0, 1), by
      rw [map_sub]
      rfl⟩
  obtain ⟨z', hz⟩ : ∃ z' : Monomials, Polynomial.C z' = z :=
    ⟨(monomial (0, 1, 0) : Monomials) - ↑(monomial (0, 1, 0))⁻¹, by
      rw [map_sub]
      rfl⟩
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d, g, hg⟩ := hp
    obtain ⟨d', g', hg'⟩ := hq
    refine ⟨d + d', z' ^ d' * g + z' ^ d * g', fun e M => ?_⟩
    simp only [map_add, map_mul, map_pow, hz, ← hg e M, ← hg' e M, pow_add]
    ring
  | monomial n a =>
    refine ⟨n, w ^ n * a, fun e M => ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_pow, hw, ← specialise_z_mul_δ]
    ring

/-- The exponents at `(2, M)` of distinct monomials are distinct for large `M`. -/
theorem weight_ne {a b : ℤ × ℤ × ℤ} (h : a ≠ b) {M : ℕ}
    (hM : |(a - b).1| + |(a - b).2.1| < M) : weight 2 M a ≠ weight 2 M b := by
  intro he
  have h0 : weight 2 M (a - b) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨⟨p, r, t⟩, hd⟩ : ∃ d, a - b = d := ⟨_, rfl⟩
  rw [hd] at hM h0
  simp only at hM
  simp only [weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h0
  have h1 : (M : ℤ) ^ 2 * t = -p + M * r := by linarith
  have hp := abs_nonneg p
  have hr := abs_nonneg r
  have ht : t = 0 := by
    by_contra ht
    have h2 : 1 ≤ |t| := Int.one_le_abs ht
    have h3 : (M : ℤ) ^ 2 * |t| = |-p + M * r| := by
      rw [← h1, abs_mul, abs_of_nonneg (sq_nonneg (M : ℤ))]
    have h4 : |-p + (M : ℤ) * r| ≤ |p| + M * |r| :=
      (abs_add_le _ _).trans (by rw [abs_neg, abs_mul, Nat.abs_cast])
    nlinarith
  subst ht
  have hr0 : r = 0 := by
    by_contra hr0
    have h2 : 1 ≤ |r| := Int.one_le_abs hr0
    have h3 : |p| = M * |r| := by
      rw [show p = M * r by linarith, abs_mul, Nat.abs_cast]
    nlinarith
  subst hr0
  have hp0 : p = 0 := by linarith
  subst hp0
  exact h (sub_eq_zero.1 hd)

/-- **Separation.**  An element that vanishes at `(2, M)` for infinitely many `M` vanishes at
`(1, N)` for `N ≠ 0`. -/
theorem specialise_eq_zero (f : Ring) (h : ∀ B : ℕ, ∃ M ≥ B, specialise 2 M f = 0) {N : ℕ}
    (hN : N ≠ 0) : specialise 1 N f = 0 := by
  classical
  obtain ⟨d, g, hg⟩ := exists_pow_mul_eq_C f
  have hg0 : g = 0 := by
    obtain ⟨M, hM, hf⟩ := h
      (1 + g.coeff.support.sup fun a => 2 * (a.1.natAbs + a.2.1.natAbs))
    have h2 : specialise 2 M (Polynomial.C g) = 0 := by rw [← hg, hf, mul_zero]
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
        have := congrArg (fun p : LaurentPolynomial ℂ => p.coeff (weight 2 M a)) h2
        simpa using this
      rw [Finsupp.mapDomain_apply' _ _ subset_rfl hinj ha] at h5
      simpa using h5
    · simpa using Finsupp.notMem_support_iff.1 ha
  have h6 := hg 1 N
  rw [hg0, map_zero, map_zero] at h6
  refine (mul_eq_zero.1 h6).resolve_left (pow_ne_zero _ fun hz => ?_)
  rw [z, map_sub, (specialise_sU 1 N).1, (specialise_sU 1 N).2] at hz
  rw [one_mul] at hz
  rw [sub_eq_zero] at hz
  have hinj := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℂ)) hz
  omega

/-- The value at a non-zero complex number `v`: `x = v⁻¹`, `s = v ^ N`, `V = s ^ (-N)` and the
circle `[N]`. -/
def evalAt (N : ℕ) (v : ℂˣ) : Ring →+* ℂ :=
  (LaurentPolynomial.eval₂ (RingHom.id ℂ) v).comp (specialise 1 N)

/-- The value of the parameters at `v`. -/
theorem evalAt_parameters (N : ℕ) (v : ℂˣ) :
    evalAt N v (xU : Ring) = (↑v⁻¹ : ℂ) ∧ evalAt N v (↑xU⁻¹ : Ring) = (v : ℂ) ∧
      evalAt N v z = ((v ^ N : ℂˣ) : ℂ) - (↑(v ^ N)⁻¹ : ℂ) ∧
      evalAt N v (↑vU⁻¹ : Ring) = (((v ^ N) ^ N : ℂˣ) : ℂ) ∧
      evalAt N v δ = ∑ i ∈ Finset.range N,
        (((v ^ N) ^ ((N : ℤ) - 1 - 2 * i) : ℂˣ) : ℂ) := by
  have hT : ∀ k : ℤ, LaurentPolynomial.eval₂ (RingHom.id ℂ) v (LaurentPolynomial.T k) =
      ((v ^ k : ℂˣ) : ℂ) := fun k => LaurentPolynomial.eval₂_T _ _ k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evalAt, RingHom.comp_apply, (specialise_xU 1 N).1, hT, zpow_neg_one]
  · rw [evalAt, RingHom.comp_apply, (specialise_xU 1 N).2, hT, zpow_one]
  · rw [evalAt, RingHom.comp_apply, z, map_sub, map_sub, (specialise_sU 1 N).1,
      (specialise_sU 1 N).2, hT, hT, one_mul, zpow_natCast, zpow_neg, zpow_natCast]
  · rw [evalAt, RingHom.comp_apply, (specialise_vU 1 N).2, hT, one_mul, sq, ← Nat.cast_mul,
      zpow_natCast, pow_mul]
  · rw [evalAt, RingHom.comp_apply, specialise_δ, circleAt, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT, one_mul, zpow_mul, zpow_natCast]

end Homfly.Generic

end
