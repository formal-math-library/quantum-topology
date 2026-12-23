import Canon.Lemmas.FurtherTheorems.IndexFour.CrossedCommutant
import Canon.Lemmas.FurtherTheorems.IndexFour.FixedAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The reflection of the algebraic crossed product

An involution `σ` of `A` that inverts `θ` extends to the crossed product of `A` by `θ` as the
reflection that inverts `U`. For two outer involutions `σ` and `τ` and `θ = τ σ` an element of the
crossed product that commutes with the fixed points of `σ` in `A` commutes with `A`.

## Main definitions

* `FurtherTheorems.IndexFour.Crossed.reflect`: the reflection.

## Main results

* `FurtherTheorems.IndexFour.IsInvolutionPair.coeffHom_mul_comm`: the commutant of the fixed algebra.
* `FurtherTheorems.IndexFour.IsDihedralTwist.reflect_loop`: the reflection of the Laurent polynomials.
-/

noncomputable section

namespace FurtherTheorems.IndexFour

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {θ σ τ : A ≃⋆ₐ[ℂ] A}

namespace Crossed

variable (θ σ) in
/-- The extension of an automorphism `σ` that inverts `θ` to the crossed product, by
`U ↦ U⁻¹`. -/
def reflect (h : σ * θ = θ⁻¹ * σ) : Crossed θ →⋆ₐ[ℂ] Crossed θ :=
  lift ((coeffHom θ).comp (σ : A →⋆ₐ[ℂ] A)) (shift θ (Multiplicative.ofAdd (-1))) fun x => by
    have h1 : σ (θ x) = θ⁻¹ (σ x) := congrArg (fun t => t x) h
    show coeffHom θ (σ (θ x)) * _ = _ * coeffHom θ (σ x)
    rw [shift_mul_coeffHom, h1]
    rfl

/-- The reflection of a term. -/
theorem reflect_term (h : σ * θ = θ⁻¹ * σ) (a : A) (j : ℤ) :
    reflect θ σ h (term θ a j) = term θ (σ a) (-j) := by
  unfold reflect
  rw [lift_term, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_neg_one]
  rfl

/-- The reflection of a coefficient. -/
theorem reflect_coeffHom (h : σ * θ = θ⁻¹ * σ) (a : A) :
    reflect θ σ h (coeffHom θ a) = coeffHom θ (σ a) := by
  rw [coeffHom_eq_term, reflect_term, neg_zero, ← coeffHom_eq_term]

/-- The reflection of an involution is an involution. -/
theorem reflect_reflect (h : σ * θ = θ⁻¹ * σ) (hσ : ∀ x, σ (σ x) = x) (x : Crossed θ) :
    reflect θ σ h (reflect θ σ h x) = x := by
  refine ext_term (f := fun x => reflect θ σ h (reflect θ σ h x)) (g := fun x => x)
    (fun x y => by rw [map_add, map_add]) (fun _ _ => rfl) (fun a j => ?_) x
  show reflect θ σ h (reflect θ σ h (term θ a j)) = term θ a j
  rw [reflect_term, reflect_term, hσ, neg_neg]

/-- The reflection inverts the action of the circle. -/
theorem reflect_rot [StarModule ℂ A] (h : σ * θ = θ⁻¹ * σ) (c : Circle) (x : Crossed θ) :
    reflect θ σ h (rot θ c x) = rot θ c⁻¹ (reflect θ σ h x) := by
  refine ext_term (f := fun x => reflect θ σ h (rot θ c x))
    (g := fun x => rot θ c⁻¹ (reflect θ σ h x)) (fun x y => by rw [map_add, map_add])
    (fun x y => by rw [map_add, map_add]) (fun a j => ?_) x
  show reflect θ σ h (rot θ c (term θ a j)) = rot θ c⁻¹ (reflect θ σ h (term θ a j))
  rw [rot_term, map_smul, reflect_term, rot_term, inv_zpow, zpow_neg, inv_inv]

end Crossed

open Crossed

variable {w : A}

/-- The first of two involutions inverts their product. -/
theorem IsInvolutionPair.mul_mul_eq (h : IsInvolutionPair σ τ w) :
    σ * (τ * σ) = (τ * σ)⁻¹ * σ := by
  have hσ : σ * σ = 1 := StarAlgEquiv.ext h.sigma_sigma
  have hτ : τ * τ = 1 := StarAlgEquiv.ext h.tau_tau
  refine eq_inv_mul_of_mul_eq ?_
  rw [mul_assoc τ, ← mul_assoc σ, hσ, one_mul, ← mul_assoc, hτ, one_mul]

/-- An element of the crossed product that commutes with the fixed points of `σ` commutes with the
coefficients. -/
theorem IsInvolutionPair.coeffHom_mul_comm [Nontrivial A] (h : IsInvolutionPair σ τ w)
    (hA : HasTrivialCentre A) (hpos : ∀ a : A, star a * a = 0 → a = 0) {x : Crossed (τ * σ)}
    (hx : ∀ b, σ b = b → coeffHom (τ * σ) b * x = x * coeffHom (τ * σ) b) (a : A) :
    coeffHom (τ * σ) a * x = x * coeffHom (τ * σ) a := by
  refine ext_at fun j => ?_
  rw [at_coeffHom_mul, at_mul_coeffHom]
  rcases h.eq_zero_or_forall_mul hA hpos (j := j) (b := at' x j) fun b hb => by
    rw [← at_coeffHom_mul, hx b hb, at_mul_coeffHom] with h0 | h1
  · rw [h0, mul_zero, zero_mul]
  · exact h1 a

/-- The reflection of the algebra of Laurent polynomials. -/
def invert : Laurent →⋆ₐ[ℂ] Laurent := reflect 1 1 (by rw [inv_one])

/-- The reflection acts on the range of the homomorphism by the inversion of the variable. -/
theorem IsDihedralTwist.reflect_loop [StarModule ℂ A] {m : ℕ} {u : A} {γ : ℂ}
    (h : IsDihedralTwist σ τ m u w γ) (hu : σ u * u = 1) (y : Laurent) :
    reflect (τ * σ) σ h.mul_mul_eq (h.isTwist.loop y) = h.isTwist.loop (invert y) := by
  have h1 : ∀ q : ℤ, σ ((h.isTwist.unit ^ q : unitary A) : A) =
      ((h.isTwist.unit ^ (-q) : unitary A) : A) := fun q => by
    let F : unitary A →* unitary A :=
      { toFun := fun v => ⟨σ v, Unitary.map_mem σ v.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
    have h2 : F h.isTwist.unit = h.isTwist.unit⁻¹ :=
      eq_inv_of_mul_eq_one_left (Subtype.ext hu)
    have h3 := congrArg (fun v : unitary A => (v : A)) (map_zpow F h.isTwist.unit q)
    rw [h2, inv_zpow'] at h3
    exact h3
  refine ext_term (f := fun y => reflect (τ * σ) σ h.mul_mul_eq (h.isTwist.loop y))
    (g := fun y => h.isTwist.loop (invert y)) (fun x y => by rw [map_add, map_add])
    (fun x y => by rw [map_add, map_add]) (fun c q => ?_) y
  show reflect (τ * σ) σ h.mul_mul_eq (h.isTwist.loop (term 1 c q)) =
    h.isTwist.loop (reflect 1 1 _ (term 1 c q))
  rw [reflect_term, IsTwist.loop_term, map_smul, reflect_term, h1, ← mul_neg]
  exact (h.isTwist.loop_term c (-q)).symm

section Normalise

variable [StarModule ℂ A] {n m : ℕ} {u : A} {γ : ℂ}

/-- The implementing unitary may be multiplied by a complex number of modulus one. -/
theorem IsTwist.smul (h : IsTwist θ n u γ) (c : Circle) : IsTwist θ n ((c : ℂ) • u) γ := by
  have hc : star (c : ℂ) * c = 1 := by
    rw [← Circle.coe_one, ← inv_mul_cancel c, Circle.coe_mul, Circle.coe_inv_eq_conj]
    rfl
  refine ⟨h.pos, ?_, ?_, fun x => ?_, h.isFree, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, hc, one_smul, h.star_mul_self]
  · rw [star_smul, smul_mul_smul_comm, mul_comm, hc, one_smul, h.mul_star_self]
  · rw [star_smul, smul_mul_assoc, smul_mul_smul_comm, mul_comm, hc, one_smul, h.pow_apply]
  · rw [map_smul, h.apply_self, smul_comm]

/-- The implementing unitary of two involutions may be chosen so that `σ` inverts it. -/
theorem IsDihedralTwist.exists_sigma_mul_eq_one [Nontrivial A] (h : IsDihedralTwist σ τ m u w γ)
    (hA : HasTrivialCentre A) : ∃ v, IsDihedralTwist σ τ m v w γ ∧ σ v * v = 1 := by
  have hσu : σ u * star (σ u) = 1 := by rw [← map_star, ← map_mul, h.isTwist.mul_star_self, map_one]
  have hσu' : star (σ u) * σ u = 1 := by
    rw [← map_star, ← map_mul, h.isTwist.star_mul_self, map_one]
  have h1 : ∀ y, ((τ * σ) ^ m) (σ (((τ * σ) ^ m) y)) = σ y := fun y => by
    have h2 : SemiconjBy σ (τ * σ) (τ * σ)⁻¹ := h.mul_mul_eq
    have h3 : (τ * σ) ^ m * (σ * (τ * σ) ^ m) = σ := by
      rw [(h2.pow_right m).eq, inv_pow, mul_inv_cancel_left]
    exact congrArg (fun t => t y) h3
  obtain ⟨l, hl⟩ := hA (u * σ u) fun x => by
    have h2 := h1 (σ x)
    rw [h.isTwist.pow_apply, h.isTwist.pow_apply, h.sigma_sigma, map_mul, map_mul, map_star,
      h.sigma_sigma] at h2
    calc u * σ u * x = u * (σ u * x * star (σ u)) * star u * (u * σ u) := by
          simp only [mul_assoc]
          rw [← mul_assoc (star u), h.isTwist.star_mul_self, one_mul, hσu', mul_one]
      _ = _ := by rw [h2]
  have hl' : σ u * u = l • 1 := by
    calc σ u * u = star u * (u * σ u) * u := by
          rw [← mul_assoc (star u), h.isTwist.star_mul_self, one_mul]
      _ = l • 1 := by rw [hl, mul_smul_comm, mul_one, smul_mul_assoc, h.isTwist.star_mul_self]
  obtain ⟨c, hc⟩ := exists_circle_of_eq_smul (u := (1 : A)) (v := σ u * u)
    (by rw [star_one, one_mul])
    (by rw [star_mul, mul_assoc, ← mul_assoc (star (σ u)), hσu', one_mul, h.isTwist.star_mul_self])
    hl'
  obtain ⟨t, ht⟩ := Circle.exp_surjective c⁻¹
  have ht' : Circle.exp (t / 2) * Circle.exp (t / 2) * c = 1 := by
    rw [← Circle.exp_add, add_halves, ht, inv_mul_cancel]
  refine ⟨((Circle.exp (t / 2) : Circle) : ℂ) • u,
    ⟨h.toIsInvolutionPair, h.isTwist.smul _, h.two_le⟩, ?_⟩
  rw [map_smul, smul_mul_smul_comm, hl', ← hc, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul, ht',
    Circle.coe_one, one_smul]

end Normalise

end FurtherTheorems.IndexFour
