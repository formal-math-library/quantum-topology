import Canon.Lemmas.FurtherTheorems.IndexFour.CrossedAlgebra
import Canon.Lemmas.FurtherTheorems.IndexFour.Twist
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Complex.Circle

/-!
# The commutant of the coefficients in the algebraic crossed product

Let `θ` be an automorphism of outer period `n` with `θ ^ n = Ad u`. In the crossed product of `A`
by `θ` the unitary `z = u⋆ U ^ n` commutes with `A`, and if `A` has trivial centre the powers of
`z` span the commutant of `A`. So the commutant is a copy of the algebra of Laurent polynomials.

## Main definitions

* `FurtherTheorems.IndexFour.Laurent`: the algebra of Laurent polynomials, with the adjoint for which
  the variable is unitary.
* `FurtherTheorems.IndexFour.Crossed.rot`: the action of the circle on the crossed product.
* `FurtherTheorems.IndexFour.IsTwist.loop`: the homomorphism that sends the variable to `z`.

## Main results

* `FurtherTheorems.IndexFour.IsTwist.mem_range_loop`: its range is the commutant of `A`.
-/

noncomputable section

namespace FurtherTheorems.IndexFour

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {θ : A ≃⋆ₐ[ℂ] A}

namespace Crossed

open SkewMonoidAlgebra

/-- The coefficient of an element of the crossed product at the power `j`. -/
def at' (x : Crossed θ) (j : ℤ) : A := x.coeff (Multiplicative.ofAdd j)

/-- Elements with the same coefficients are equal. -/
theorem ext_at {x y : Crossed θ} (h : ∀ j, at' x j = at' y j) : x = y :=
  SkewMonoidAlgebra.ext fun g => h g.toAdd

/-- The coefficients are additive. -/
theorem at_add (x y : Crossed θ) (j : ℤ) : at' (x + y) j = at' x j + at' y j := by
  unfold at'
  rw [coeff_add]
  rfl

/-- The coefficients of a product with an element of `A` on the left. -/
theorem at_coeffHom_mul (a : A) (x : Crossed θ) (j : ℤ) :
    at' (coeffHom θ a * x) j = a * at' x j :=
  coeff_single_one_mul x _ _

/-- The coefficients of a product with an element of `A` on the right. -/
theorem at_mul_coeffHom (a : A) (x : Crossed θ) (j : ℤ) :
    at' (x * coeffHom θ a) j = at' x j * (θ ^ j) a :=
  coeff_mul_single_one x _ _

/-- The term `a U ^ j`. -/
def term (θ : A ≃⋆ₐ[ℂ] A) (a : A) (j : ℤ) : Crossed θ :=
  coeffHom θ a * (shift θ (Multiplicative.ofAdd j) : Crossed θ)

/-- The coefficients of a term. -/
theorem at_term (a : A) (i j : ℤ) : at' (term θ a i) j = if i = j then a else 0 := by
  unfold term
  rw [← single_eq]
  unfold at'
  rw [coeff_single_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg Multiplicative.ofAdd h)]
  · rw [if_neg h, if_neg fun h' => h (Multiplicative.ofAdd.injective h')]
    rfl

/-- An element of the crossed product is the sum of its terms. -/
theorem eq_sum_terms (x : Crossed θ) :
    x = ∑ g ∈ x.support, term θ (at' x g.toAdd) g.toAdd :=
  (SkewMonoidAlgebra.sum_single x).symm.trans
    (Finset.sum_congr rfl fun g _ => single_eq g (at' x g.toAdd))

/-- The value of `lift` on a term. -/
theorem lift_term {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D] (f : A →⋆ₐ[ℂ] D)
    (V : unitary D) (h : ∀ x, f (θ x) * V = V * f x) (a : A) (j : ℤ) :
    lift f V h (term θ a j) = f a * (V ^ j : unitary D) := by
  unfold term
  rw [← single_eq, lift_single]
  rfl

/-- Two additive maps on the crossed product agree if they agree on the terms. -/
theorem ext_term {M : Type*} [AddCommMonoid M] {f g : Crossed θ → M}
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ a j, f (term θ a j) = g (term θ a j)) (x : Crossed θ) : f x = g x :=
  addHom_ext' hf hg (fun g a => (single_eq g a).symm ▸ h a g.toAdd) x

/-- A coefficient is a term. -/
theorem coeffHom_eq_term (a : A) : coeffHom θ a = term θ a 0 := by
  unfold term
  rw [ofAdd_zero, map_one, OneMemClass.coe_one, mul_one]

/-- The crossed product contains the algebra. -/
theorem coeffHom_injective : Function.Injective (coeffHom θ) := fun a b hab => by
  have h := congrArg (fun x => at' x 0) hab
  simpa only [coeffHom_eq_term, at_term, if_true] using h

end Crossed

section Scalar

variable (C : Type*) [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- A complex number of modulus one as a unitary of a star-algebra. -/
def circleUnitary : Circle →* unitary C where
  toFun c := ⟨(c : ℂ) • 1, by
    have h1 : star (c : ℂ) * c = 1 := by
      show (starRingEnd ℂ) (c : ℂ) * c = 1
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, one_mul,
      mul_comm (c : ℂ), h1, one_smul]
    exact ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext (one_smul ℂ _)
  map_mul' c d := Subtype.ext (by
    show ((c * d : Circle) : ℂ) • (1 : C) = (c : ℂ) • (1 : C) * (d : ℂ) • (1 : C)
    rw [smul_mul_smul_comm, one_mul, Circle.coe_mul])

variable {C}

/-- Multiplication by the unitary of a complex number. -/
theorem circleUnitary_mul (c : Circle) (x : C) :
    (circleUnitary C c : C) * x = (c : ℂ) • x := by
  show (c : ℂ) • (1 : C) * x = _
  rw [smul_mul_assoc, one_mul]

/-- The powers of a unitary times a complex number of modulus one. -/
theorem circleUnitary_mul_zpow (c : Circle) (V : unitary C) (j : ℤ) :
    (((circleUnitary C c * V) ^ j : unitary C) : C) =
      ((c ^ j : Circle) : ℂ) • (V ^ j : unitary C) := by
  have h : Commute (circleUnitary C c) V := Subtype.ext (by
    show (circleUnitary C c : C) * V = V * (circleUnitary C c : C)
    rw [circleUnitary_mul]
    show _ = (V : C) * (c : ℂ) • (1 : C)
    rw [mul_smul_comm, mul_one])
  rw [h.mul_zpow, ← map_zpow, Submonoid.coe_mul, circleUnitary_mul]

/-- If an isometry is a multiple of another one, the factor has modulus one. -/
theorem exists_circle_of_eq_smul [Nontrivial C] {u v : C} {γ : ℂ} (hu : star u * u = 1)
    (hv : star v * v = 1) (h : v = γ • u) : ∃ c : Circle, (c : ℂ) = γ := by
  have h1 : star γ * γ = 1 := by
    have h2 : (star γ * γ) • (1 : C) = (1 : ℂ) • 1 := by
      rw [← hu, ← smul_mul_smul_comm, ← star_smul, ← h, hv, hu, one_smul]
    exact smul_left_injective ℂ one_ne_zero h2
  refine ⟨⟨γ, ?_⟩, rfl⟩
  show γ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm]
  have h2 : ((‖γ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  have h3 : ‖γ‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg γ) two_ne_zero).1 h3

end Scalar

namespace Crossed

variable [StarModule ℂ A]

/-- The action of the circle on the crossed product: `a U ^ j` is multiplied by `c ^ j`. -/
def rot (θ : A ≃⋆ₐ[ℂ] A) (c : Circle) : Crossed θ →⋆ₐ[ℂ] Crossed θ :=
  lift (coeffHom θ) (circleUnitary _ c * shift θ (Multiplicative.ofAdd 1)) fun x => by
    rw [Submonoid.coe_mul, circleUnitary_mul, mul_smul_comm, smul_mul_assoc, shift_mul_coeffHom]
    rfl

/-- The action on a term. -/
theorem rot_term (c : Circle) (a : A) (j : ℤ) :
    rot θ c (term θ a j) = ((c ^ j : Circle) : ℂ) • term θ a j := by
  unfold rot
  rw [lift_term, circleUnitary_mul_zpow, mul_smul_comm, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul,
    mul_one]
  rfl

/-- The action on the coefficients. -/
theorem at_rot (c : Circle) (x : Crossed θ) (j : ℤ) :
    at' (rot θ c x) j = ((c ^ j : Circle) : ℂ) • at' x j := by
  refine ext_term (f := fun x => at' (rot θ c x) j) (g := fun x => ((c ^ j : Circle) : ℂ) • at' x j)
    (fun x y => by rw [map_add, at_add]) (fun x y => by rw [at_add, smul_add]) (fun a i => ?_) x
  show at' (rot θ c (term θ a i)) j = ((c ^ j : Circle) : ℂ) • at' (term θ a i) j
  rw [rot_term]
  show ((c ^ i : Circle) : ℂ) • at' (term θ a i) j = _
  rw [at_term]
  split_ifs with h
  · rw [h]
  · rw [smul_zero, smul_zero]

/-- The elements of the crossed product that the circle fixes are those of `A`. -/
theorem eq_coeffHom_of_rot {x : Crossed θ} (h : ∀ c, rot θ c x = x) :
    x = coeffHom θ (at' x 0) := by
  refine ext_at fun j => ?_
  have h1 : at' (coeffHom θ (at' x 0)) j = if 0 = j then at' x 0 else 0 := by
    rw [← at_term (θ := θ)]
    unfold term
    rw [ofAdd_zero, map_one, OneMemClass.coe_one, mul_one]
  rw [h1]
  split_ifs with hj
  · rw [hj]
  · have h2 : ((Circle.exp (Real.pi / j) ^ j : Circle) : ℂ) = -1 := by
      rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 (Ne.symm hj))]
      exact (Circle.coe_exp _).trans Complex.exp_pi_mul_I
    have h3 := at_rot (Circle.exp (Real.pi / j)) x j
    rw [h, h2, neg_one_smul] at h3
    have h4 : (2 : ℂ) • at' x j = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- The circle fixes `A`. -/
theorem rot_coeffHom (c : Circle) (a : A) : rot θ c (coeffHom θ a) = coeffHom θ a := by
  have h := rot_term c a 0 (θ := θ)
  unfold term at h
  rwa [ofAdd_zero, map_one, OneMemClass.coe_one, mul_one, zpow_zero, Circle.coe_one, one_smul] at h

end Crossed

/-- The algebra of Laurent polynomials, with the adjoint for which the variable is unitary. -/
abbrev Laurent : Type := Crossed (1 : ℂ ≃⋆ₐ[ℂ] ℂ)

/-- The scalars in a star-algebra. -/
def scalarHom (C : Type*) [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] : ℂ →⋆ₐ[ℂ] C where
  toAlgHom := Algebra.ofId ℂ C
  map_star' c := algebraMap_star_comm c

namespace IsTwist

open Crossed

variable {n : ℕ} {u : A} {γ : ℂ}

/-- The implementing unitary, as an element of the unitary group. -/
def unit (h : IsTwist θ n u γ) : unitary A :=
  ⟨u, Unitary.mem_iff.2 ⟨h.star_mul_self, h.mul_star_self⟩⟩

/-- The multiples of the outer period are implemented by the powers of the unitary. -/
theorem zpow_mul_apply (h : IsTwist θ n u γ) (q : ℤ) (x : A) :
    (θ ^ ((n : ℤ) * q)) x = (h.unit ^ q : unitary A) * x * star ((h.unit ^ q : unitary A) : A) := by
  have h1 : θ ^ (n : ℤ) = Unitary.conjStarAlgAut ℂ A h.unit := by
    rw [zpow_natCast]
    exact StarAlgEquiv.ext h.pow_apply
  rw [zpow_mul, h1, ← map_zpow]
  rfl

/-- The elements that intertwine the identity with a power of `θ` are multiples of powers of the
implementing unitary. -/
theorem eq_of_intertwines (h : IsTwist θ n u γ)
    (hA : HasTrivialCentre A) {j : ℤ} {b : A}
    (hb : ∀ a, a * b = b * (θ ^ j) a) :
    b = 0 ∨ ∃ (q : ℤ) (c : ℂ), j = n * q ∧ b = c • ((h.unit ^ (-q) : unitary A) : A) := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.2 h.pos
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hn.ne')
  have hj : j = n * (j / n) + k := by rw [← hk, Int.mul_ediv_add_emod]
  have hkn : k < n := by exact_mod_cast hk ▸ Int.emod_lt_of_pos j hn
  set q := j / n
  have h1 : ∀ a, a * (b * (h.unit ^ q : unitary A)) = b * (h.unit ^ q : unitary A) * (θ ^ k) a := by
    intro a
    rw [← mul_assoc, hb, hj, zpow_add]
    show b * (θ ^ ((n : ℤ) * q)) ((θ ^ (k : ℤ)) a) * _ = _
    rw [h.zpow_mul_apply, zpow_natCast]
    simp only [mul_assoc]
    rw [Unitary.coe_star_mul_self, mul_one]
  have h2 : b = b * (h.unit ^ q : unitary A) * ((h.unit ^ (-q) : unitary A) : A) := by
    rw [mul_assoc, ← Submonoid.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, OneMemClass.coe_one,
      mul_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨c, hc⟩ := hA _ fun a => ((h1 a).trans (by rw [pow_zero]; rfl)).symm
    refine Or.inr ⟨q, c, by rw [hj, Nat.cast_zero, add_zero], ?_⟩
    rw [h2, hc, smul_mul_assoc, one_mul]
  · left
    rw [h2, h.isFree k hk0 hkn _ h1, zero_mul]

variable [StarModule ℂ A]

/-- The inclusion of the coefficients on unitaries. -/
private def coeffUnitary (θ : A ≃⋆ₐ[ℂ] A) : unitary A →* unitary (Crossed θ) where
  toFun v := ⟨coeffHom θ v, Unitary.map_mem (coeffHom θ) v.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

omit [StarModule ℂ A] in
private theorem commute_coeffUnitary (h : IsTwist θ n u γ) :
    Commute (coeffUnitary θ h.unit)⁻¹ (shift θ (Multiplicative.ofAdd (n : ℤ))) := by
  refine Commute.inv_left (Subtype.ext ?_)
  show coeffHom θ u * shift θ (Multiplicative.ofAdd (n : ℤ)) =
    (shift θ (Multiplicative.ofAdd (n : ℤ)) : Crossed θ) * coeffHom θ u
  rw [shift_mul_coeffHom]
  show _ = coeffHom θ ((θ ^ (n : ℤ)) u) * _
  rw [zpow_natCast, h.pow_apply, mul_assoc, h.mul_star_self, mul_one]

/-- The unitary `u⋆ U ^ n` of the crossed product. -/
def loopUnitary (h : IsTwist θ n u γ) : unitary (Crossed θ) :=
  (coeffUnitary θ h.unit)⁻¹ * shift θ (Multiplicative.ofAdd (n : ℤ))

omit [StarModule ℂ A] in
/-- The powers of `u⋆ U ^ n`. -/
theorem loopUnitary_zpow (h : IsTwist θ n u γ) (q : ℤ) :
    ((h.loopUnitary ^ q : unitary (Crossed θ)) : Crossed θ) =
      term θ ((h.unit ^ (-q) : unitary A) : A) (n * q) := by
  unfold loopUnitary term
  rw [(commute_coeffUnitary h).mul_zpow, ← map_zpow, inv_zpow', ← map_zpow, ← ofAdd_zsmul,
    smul_eq_mul, mul_comm q]
  rfl

/-- The homomorphism of the Laurent polynomials that sends the variable to `u⋆ U ^ n`. -/
def loop (h : IsTwist θ n u γ) : Laurent →⋆ₐ[ℂ] Crossed θ :=
  lift (scalarHom _) h.loopUnitary fun c => Algebra.commutes c _

/-- The values on monomials. -/
theorem loop_term (h : IsTwist θ n u γ) (c : ℂ) (q : ℤ) :
    h.loop (term 1 c q) = c • term θ ((h.unit ^ (-q) : unitary A) : A) (n * q) := by
  refine (lift_term _ _ _ c q).trans ?_
  rw [loopUnitary_zpow]
  exact (Algebra.smul_def c _).symm

/-- The coefficients of an element of the range. -/
theorem at_loop (h : IsTwist θ n u γ) (y : Laurent) (q : ℤ) :
    at' (h.loop y) (n * q) = at' y q • ((h.unit ^ (-q) : unitary A) : A) := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 h.pos.ne'
  refine ext_term (f := fun y => at' (h.loop y) (n * q))
    (g := fun y => at' y q • ((h.unit ^ (-q) : unitary A) : A))
    (fun x y => by rw [map_add, at_add]) (fun x y => by rw [at_add, add_smul]) (fun c i => ?_) y
  show at' (h.loop (term 1 c i)) (n * q) = at' (term 1 c i) q • _
  rw [loop_term, at_term]
  show c • at' (term θ ((h.unit ^ (-i) : unitary A) : A) (n * i)) (n * q) = _
  rw [at_term]
  by_cases hi : i = q
  · rw [hi, if_pos rfl, if_pos rfl]
  · rw [if_neg hi, if_neg fun h' => hi (mul_left_cancel₀ hn h'), smul_zero, zero_smul]

/-- The homomorphism is injective. -/
theorem loop_injective (h : IsTwist θ n u γ) [Nontrivial A] : Function.Injective h.loop := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ext_at fun q => ?_
  have h1 := h.at_loop y q
  rw [hy] at h1
  refine (smul_eq_zero.1 h1.symm).resolve_right fun h2 => ?_
  have h3 := Unitary.coe_star_mul_self (h.unit ^ (-q))
  rw [h2, mul_zero] at h3
  exact zero_ne_one h3

/-- The range of the homomorphism commutes with `A`. -/
theorem coeffHom_mul_loop (h : IsTwist θ n u γ) (a : A) (y : Laurent) :
    coeffHom θ a * h.loop y = h.loop y * coeffHom θ a := by
  refine ext_term (f := fun y => coeffHom θ a * h.loop y) (g := fun y => h.loop y * coeffHom θ a)
    (fun x y => by rw [map_add, mul_add]) (fun x y => by rw [map_add, add_mul]) (fun c q => ?_) y
  show coeffHom θ a * h.loop (term 1 c q) = h.loop (term 1 c q) * coeffHom θ a
  rw [loop_term, mul_smul_comm, smul_mul_assoc]
  congr 1
  refine ext_at fun j => ?_
  rw [at_coeffHom_mul, at_mul_coeffHom, at_term]
  split_ifs with hj
  · rw [← hj, h.zpow_mul_apply, zpow_neg]
    simp only [← mul_assoc]
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
    rfl
  · rw [mul_zero, zero_mul]

/-- An element all of whose coefficients are of the form of those of the range lies in the
range. -/
theorem mem_range_loop (h : IsTwist θ n u γ) {x : Crossed θ}
    (hx : ∀ j, at' x j = 0 ∨ ∃ (q : ℤ) (c : ℂ), j = n * q ∧
      at' x j = c • ((h.unit ^ (-q) : unitary A) : A)) : x ∈ Set.range h.loop := by
  have h1 : x ∈ h.loop.range := by
    rw [eq_sum_terms x]
    refine sum_mem fun g _ => ?_
    rcases hx g.toAdd with h0 | ⟨q, c, hj, hc⟩
    · rw [h0]
      unfold term
      rw [map_zero, zero_mul]
      exact zero_mem _
    · refine ⟨term 1 c q, ?_⟩
      show h.loop (term 1 c q) = _
      rw [loop_term, hc, hj]
      unfold term
      rw [map_smul, smul_mul_assoc]
  exact h1

/-- The circle acts on the range of the homomorphism through the `n`-th power. -/
theorem rot_loop (h : IsTwist θ n u γ) (c : Circle) (y : Laurent) :
    rot θ c (h.loop y) = h.loop (rot 1 (c ^ n) y) := by
  refine ext_term (f := fun y => rot θ c (h.loop y)) (g := fun y => h.loop (rot 1 (c ^ n) y))
    (fun x y => by rw [map_add, map_add]) (fun x y => by rw [map_add, map_add]) (fun a q => ?_) y
  show rot θ c (h.loop (term 1 a q)) = h.loop (rot 1 (c ^ n) (term 1 a q))
  rw [loop_term, map_smul, rot_term, rot_term, map_smul, loop_term, smul_comm, ← zpow_natCast c n,
    ← zpow_mul]

/-- The obstruction has modulus one. -/
theorem exists_circle (h : IsTwist θ n u γ) [Nontrivial A] : ∃ c : Circle, (c : ℂ) = γ :=
  exists_circle_of_eq_smul h.star_mul_self (by rw [← map_star, ← map_mul, h.star_mul_self, map_one])
    h.apply_self

/-- The powers of the implementing unitary are eigenvectors of the powers of `θ`. -/
theorem zpow_apply_unit_zpow (h : IsTwist θ n u γ) {c : Circle} (hc : (c : ℂ) = γ) (k q : ℤ) :
    (θ ^ k) ((h.unit ^ q : unitary A) : A) =
      ((c ^ (k * q) : Circle) : ℂ) • ((h.unit ^ q : unitary A) : A) := by
  have h1 : ∀ k : ℤ, (θ ^ k) u = ((c ^ k : Circle) : ℂ) • u := fun k => by
    induction k with
    | zero => rw [zpow_zero, zpow_zero, Circle.coe_one, one_smul]; rfl
    | succ k ih =>
      rw [zpow_add_one, zpow_add_one]
      show (θ ^ (k : ℤ)) (θ u) = _
      rw [h.apply_self, map_smul, ih, smul_smul, Circle.coe_mul, hc, mul_comm]
    | pred k ih =>
      have h2 : θ⁻¹ u = ((c⁻¹ : Circle) : ℂ) • u := by
        refine θ.symm_apply_eq.2 ?_
        rw [map_smul, h.apply_self, smul_smul, ← hc, ← Circle.coe_mul, inv_mul_cancel,
          Circle.coe_one, one_smul]
      rw [zpow_sub_one, zpow_sub_one]
      show (θ ^ (-(k : ℤ))) (θ⁻¹ u) = _
      rw [h2, map_smul, ih, smul_smul, Circle.coe_mul, mul_comm]
  let F : unitary A →* unitary A :=
    { toFun := fun v => ⟨(θ ^ k) v, Unitary.map_mem (θ ^ k) v.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  have h3 : F h.unit = circleUnitary A (c ^ k) * h.unit := Subtype.ext (by
    rw [Submonoid.coe_mul, circleUnitary_mul]
    exact h1 k)
  have h4 := congrArg (fun v : unitary A => (v : A)) (map_zpow F h.unit q)
  rw [h3] at h4
  refine h4.trans ?_
  show (((circleUnitary A (c ^ k) * h.unit) ^ q : unitary A) : A) = _
  rw [circleUnitary_mul_zpow, ← zpow_mul]

/-- The powers of `U` act on the range of the homomorphism through the obstruction. -/
theorem shift_mul_loop (h : IsTwist θ n u γ) {c : Circle} (hc : (c : ℂ) = γ) (k : ℤ) (y : Laurent) :
    (shift θ (Multiplicative.ofAdd k) : Crossed θ) * h.loop y =
      h.loop (rot 1 (c ^ (-k)) y) * shift θ (Multiplicative.ofAdd k) := by
  refine ext_term (f := fun y => (shift θ (Multiplicative.ofAdd k) : Crossed θ) * h.loop y)
    (g := fun y => h.loop (rot 1 (c ^ (-k)) y) * (shift θ (Multiplicative.ofAdd k) : Crossed θ))
    (fun x y => by rw [map_add, mul_add]) (fun x y => by rw [map_add, map_add, add_mul])
    (fun a q => ?_) y
  show (shift θ (Multiplicative.ofAdd k) : Crossed θ) * h.loop (term 1 a q) =
    h.loop (rot 1 (c ^ (-k)) (term 1 a q)) * (shift θ (Multiplicative.ofAdd k) : Crossed θ)
  rw [rot_term, map_smul, loop_term, mul_smul_comm, smul_comm _ a, smul_mul_assoc]
  congr 1
  unfold term
  rw [← mul_assoc, shift_mul_coeffHom]
  show coeffHom θ ((θ ^ k) _) * _ * _ = _
  have h1 : (shift θ (Multiplicative.ofAdd k) : Crossed θ) *
      shift θ (Multiplicative.ofAdd ((n : ℤ) * q)) =
        shift θ (Multiplicative.ofAdd ((n : ℤ) * q)) * shift θ (Multiplicative.ofAdd k) :=
    congrArg Subtype.val ((Commute.all (Multiplicative.ofAdd k)
      (Multiplicative.ofAdd ((n : ℤ) * q))).map (shift θ)).eq
  have h2 : (c ^ (-k)) ^ q = c ^ (k * -q) := by
    rw [← zpow_mul]
    congr 1
    ring
  rw [h.zpow_apply_unit_zpow hc, map_smul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    mul_assoc, h1, ← mul_assoc, h2]

end IsTwist

end FurtherTheorems.IndexFour
