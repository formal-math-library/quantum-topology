/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.IndexFour.Invariance
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# The fixed algebra of an outer involution

Let `σ` be an outer involution of an algebra with trivial centre, and `w` a unitary with `σ w = -w`.
The fixed algebra of `σ` and `w` generate the algebra. So the fixed algebra has a trivial relative
commutant, and an endomorphism that fixes it is the identity or `σ`. If `σ` and `τ` are two
outer involutions, an element that intertwines the identity with a power of `τ σ` on the fixed
algebra does so on the whole algebra.

## Main results

* `FurtherTheorems.IndexFour.IsInvolutionPair.eq_smul_one`: the relative commutant.
* `FurtherTheorems.IndexFour.IsInvolutionPair.eq_self_or_eq_sigma`: the endomorphisms that fix the
  fixed algebra.
* `FurtherTheorems.IndexFour.IsInvolutionPair.map_sigma`: the fixed algebra determines `σ`.
* `FurtherTheorems.IndexFour.IsInvolutionPair.eq_zero_or_forall_mul`: the intertwiners.
-/

namespace FurtherTheorems.IndexFour

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {θ σ τ : A ≃⋆ₐ[ℂ] A} {w : A}

/-- The composition with an inner automorphism. -/
theorem exists_conj {A A₁ : Type*} [Ring A] [Algebra ℂ A] [Ring A₁] [Algebra ℂ A₁] (ρ : A →ₐ[ℂ] A₁)
    {g g' : A₁} (h : g * g' = 1) (h' : g' * g = 1) : ∃ κ : A →ₐ[ℂ] A₁, ∀ x, κ x = g * ρ x * g' :=
  ⟨(MulSemiringAction.toAlgHom ℂ A₁ (ConjAct.toConjAct (⟨g, g', h, h'⟩ : A₁ˣ))).comp ρ,
    fun _ => rfl⟩

/-- An automorphism conjugate to an outer one is outer. -/
theorem IsFree.conj (h : IsFree θ) (π : A ≃⋆ₐ[ℂ] A) : IsFree (π * θ * π⁻¹) := fun a ha => by
  obtain ⟨a, rfl⟩ := EquivLike.surjective π a
  rw [h a fun x => EquivLike.injective π ?_, map_zero]
  have e := ha (π x)
  rwa [StarAlgEquiv.mul_apply, StarAlgEquiv.mul_apply, StarAlgEquiv.aut_inv,
    StarAlgEquiv.symm_apply_apply, ← map_mul, ← map_mul] at e

namespace IsInvolutionPair

variable (h : IsInvolutionPair σ τ w)
include h

/-- `σ` changes the sign of the inverse of `w` too. -/
theorem star_apply : σ (star w) = -star w := by
  rw [map_star, h.sigma_apply, star_neg]

/-- Fixed elements of `σ` and multiples of `w` by these make up the algebra. -/
theorem exists_add (x : A) : ∃ x₀ x₁, σ x₀ = x₀ ∧ σ x₁ = x₁ ∧ x = x₀ + x₁ * w := by
  refine ⟨(2⁻¹ : ℂ) • (x + σ x), (2⁻¹ : ℂ) • (x - σ x) * star w, ?_, ?_, ?_⟩
  · rw [map_smul, map_add, h.sigma_sigma, add_comm]
  · rw [map_mul, map_smul, map_sub, h.sigma_sigma, h.star_apply, mul_neg, ← neg_mul, ← smul_neg,
      neg_sub]
  · rw [mul_assoc, h.star_mul_self, mul_one, ← smul_add, add_add_sub_cancel, ← two_smul ℂ x,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `w` normalises the fixed algebra of `σ`. -/
theorem fixed_conj {x : A} (hx : σ x = x) : σ (w * x * star w) = w * x * star w := by
  rw [map_mul, map_mul, hx, h.sigma_apply, h.star_apply, neg_mul, neg_mul_neg]

/-- The inverse of `w` normalises the fixed algebra of `σ`. -/
theorem fixed_conj' {x : A} (hx : σ x = x) : σ (star w * x * w) = star w * x * w := by
  rw [map_mul, map_mul, hx, h.sigma_apply, h.star_apply, neg_mul, neg_mul_neg]

/-- The square of `w` is fixed. -/
theorem fixed_sq : σ (w * w) = w * w := by
  rw [map_mul, h.sigma_apply, neg_mul_neg]

/-- The relative commutant of the fixed algebra of `σ` is trivial. -/
theorem eq_smul_one (hA : HasTrivialCentre A) {a : A} (ha : ∀ x, σ x = x → a * x = x * a) :
    ∃ c : ℂ, a = c • 1 := by
  have hb : a - w * a * star w = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, a - w * a * star w = b := ⟨_, rfl⟩
    have hbx : ∀ x, σ x = x → x * b = b * x := fun x hx => by
      have e := ha _ (h.fixed_conj' hx)
      have e' : w * a * star w * x = x * (w * a * star w) := by
        calc w * a * star w * x = w * (a * (star w * x * w)) * star w := by
              simp only [mul_assoc, h.mul_star_self, mul_one]
          _ = w * star w * (x * (w * a * star w)) := by rw [e]; simp only [mul_assoc]
          _ = _ := by rw [h.mul_star_self, one_mul]
      rw [← hb, mul_sub, sub_mul, e', ha x hx]
    have hbw : w * b = -(b * w) := by
      rw [← hb, mul_sub, sub_mul, neg_sub, mul_assoc (w * a), h.star_mul_self, mul_one, ← mul_assoc,
        ← mul_assoc, ← ha _ h.fixed_sq, mul_assoc a, mul_assoc w, h.mul_star_self, mul_one]
    rw [hb]
    refine h.isFree_sigma _ fun x => ?_
    obtain ⟨x₀, x₁, h₀, h₁, rfl⟩ := h.exists_add x
    rw [map_add, map_mul, h₀, h₁, h.sigma_apply, add_mul, mul_add, hbx _ h₀, mul_assoc, hbw,
      mul_neg, mul_neg, mul_neg, ← mul_assoc, hbx _ h₁, mul_assoc]
  have hw : a * w = w * a := by
    rw [sub_eq_zero] at hb
    conv_lhs => rw [hb, mul_assoc, h.star_mul_self, mul_one]
  refine hA a fun x => ?_
  obtain ⟨x₀, x₁, h₀, h₁, rfl⟩ := h.exists_add x
  rw [mul_add, add_mul, ha _ h₀, ← mul_assoc, ha _ h₁, mul_assoc, hw, mul_assoc]

/-- An endomorphism that fixes the fixed algebra of `σ` is the identity or `σ`. -/
theorem eq_self_or_eq_sigma [Nontrivial A] (hA : HasTrivialCentre A) {κ : A →ₐ[ℂ] A}
    (hκ : ∀ x, σ x = x → κ x = x) : (∀ x, κ x = x) ∨ ∀ x, κ x = σ x := by
  obtain ⟨c, hc⟩ := h.eq_smul_one hA (a := star w * κ w) fun x hx => by
    calc star w * κ w * x = star w * κ (w * x * star w * w) := by
          rw [mul_assoc (w * x), h.star_mul_self, mul_one, map_mul, hκ x hx, mul_assoc]
      _ = x * (star w * κ w) := by
          rw [map_mul, hκ _ (h.fixed_conj hx)]
          simp only [← mul_assoc, h.star_mul_self, one_mul]
  have hw : κ w = c • w := by
    rw [← one_mul (κ w), ← h.mul_star_self, mul_assoc, hc, mul_smul_comm, mul_one]
  have hc2 : c * c = 1 := by
    have e := hκ _ h.fixed_sq
    rw [map_mul, hw, smul_mul_smul_comm] at e
    have e' : (c * c - 1) • (1 : A) = 0 := by
      have h1 : w * w * (star w * star w) = 1 := by
        rw [mul_assoc, ← mul_assoc w (star w), h.mul_star_self, one_mul, h.mul_star_self]
      rw [← h1, ← smul_mul_assoc, sub_smul, e, one_smul, sub_self, zero_mul]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_right one_ne_zero)
  rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl
  · refine Or.inl fun x => ?_
    obtain ⟨x₀, x₁, h₀, h₁, rfl⟩ := h.exists_add x
    rw [map_add, map_mul, hκ _ h₀, hκ _ h₁, hw, one_smul]
  · refine Or.inr fun x => ?_
    obtain ⟨x₀, x₁, h₀, h₁, rfl⟩ := h.exists_add x
    rw [map_add, map_mul, hκ _ h₀, hκ _ h₁, hw, map_add, map_mul, h₀, h₁, h.sigma_apply,
      neg_one_smul]

end IsInvolutionPair

/-- A homomorphism that carries the fixed algebra of `σ` onto that of `σ₁` carries `σ` to `σ₁`. -/
theorem IsInvolutionPair.map_sigma {A₁ : Type*} [Ring A₁] [StarRing A₁] [Algebra ℂ A₁]
    [Nontrivial A₁] {σ₁ τ₁ : A₁ ≃⋆ₐ[ℂ] A₁} {w₁ : A₁} (h : IsInvolutionPair σ τ w)
    (h₁ : IsInvolutionPair σ₁ τ₁ w₁) (hA₁ : HasTrivialCentre A₁) {α : A →ₐ[ℂ] A₁}
    (hα : Function.Surjective α) (hN : ∀ x, σ x = x → σ₁ (α x) = α x)
    (hN' : ∀ y, σ₁ y = y → ∃ x, σ x = x ∧ α x = y) (x : A) : σ₁ (α x) = α (σ x) := by
  have hw1 : α w * α (star w) = 1 := by rw [← map_mul, h.mul_star_self, map_one]
  have hw2 : α (star w) * α w = 1 := by rw [← map_mul, h.star_mul_self, map_one]
  obtain ⟨c, hc⟩ := h₁.eq_smul_one hA₁ (a := α (star w) * σ₁ (α w)) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hN' y hy
    calc α (star w) * σ₁ (α w) * α x = α (star w) * σ₁ (α (w * x * star w * w)) := by
          rw [mul_assoc (w * x), h.star_mul_self, mul_one, map_mul, map_mul, hy, mul_assoc]
      _ = α x * (α (star w) * σ₁ (α w)) := by
          rw [map_mul, map_mul, hN _ (h.fixed_conj hx), map_mul, map_mul]
          simp only [← mul_assoc, hw2, one_mul]
  have hw : σ₁ (α w) = c • α w := by
    rw [← one_mul (σ₁ (α w)), ← hw1, mul_assoc, hc, mul_smul_comm, mul_one]
  have hc2 : c * c = 1 := by
    have e := h₁.sigma_sigma (α w)
    rw [hw, map_smul, hw, smul_smul] at e
    have e' : (c * c - 1) • (1 : A₁) = 0 := by
      rw [← hw1, ← smul_mul_assoc, sub_smul, e, one_smul, sub_self, zero_mul]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_right one_ne_zero)
  rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl
  · -- then `σ₁` would be the identity
    refine absurd (h₁.isFree_sigma 1 fun y => ?_) one_ne_zero
    obtain ⟨x, rfl⟩ := hα y
    obtain ⟨x₀, x₁, e₀, e₁, rfl⟩ := h.exists_add x
    rw [map_add, map_mul, map_add, map_mul, hN _ e₀, hN _ e₁, hw, one_smul, mul_one, one_mul]
  · obtain ⟨x₀, x₁, e₀, e₁, rfl⟩ := h.exists_add x
    rw [map_add, map_mul, map_add, map_mul, hN _ e₀, hN _ e₁, hw, map_add, map_mul, e₀, e₁,
      h.sigma_apply, neg_one_smul, map_add, map_mul, map_neg]

/-- An element that carries the fixed algebra of `σ` to a set with trivial commutant is zero or
invertible. -/
theorem IsInvolutionPair.eq_zero_or_exists_inv [Nontrivial A] (h : IsInvolutionPair σ τ w)
    (hA : HasTrivialCentre A) (hpos : ∀ a : A, star a * a = 0 → a = 0) {φ : A → A}
    (hφ : ∀ x, σ x = x → φ (star x) = star (φ x))
    (hφ' : ∀ a, (∀ x, σ x = x → a * φ x = φ x * a) → ∃ c : ℂ, a = c • 1) {b : A}
    (hb : ∀ x, σ x = x → x * b = b * φ x) : b = 0 ∨ ∃ b', b * b' = 1 ∧ b' * b = 1 := by
  have hb' : ∀ x, σ x = x → star b * x = φ x * star b := fun x hx => by
    have hx' : σ (star x) = star x := by rw [map_star, hx]
    have e := congrArg star (hb _ hx')
    rwa [star_mul, star_mul, star_star, hφ x hx, star_star] at e
  obtain ⟨c, hc⟩ := h.eq_smul_one hA (a := b * star b) fun x hx => by
    rw [mul_assoc, hb' x hx, ← mul_assoc, ← hb x hx, mul_assoc]
  obtain ⟨d, hd⟩ := hφ' (star b * b) fun x hx => by
    rw [mul_assoc, ← hb x hx, ← mul_assoc, hb' x hx, mul_assoc]
  rcases eq_or_ne c 0 with rfl | hc0
  · refine Or.inl (star_eq_zero.1 (hpos _ ?_))
    rw [star_star, hc, zero_smul]
  · refine Or.inr ⟨c⁻¹ • star b, ?_, ?_⟩
    · rw [mul_smul_comm, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    · have e : (c - d) • (b * star b) = 0 := by
        have e1 : b * star b * b = b * (star b * b) := mul_assoc _ _ _
        rw [hc, hd, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at e1
        rw [← smul_mul_assoc, sub_smul, e1, sub_self, zero_mul]
      rw [hc, smul_smul] at e
      have e2 := ((smul_eq_zero.1 e).resolve_right one_ne_zero)
      rw [mul_eq_zero, or_iff_left hc0, sub_eq_zero] at e2
      rw [smul_mul_assoc, hd, ← e2, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The products of an odd number of factors `σ` and `τ` in turn are outer. -/
theorem IsInvolutionPair.isFree_zpow_mul (h : IsInvolutionPair σ τ w) (j : ℤ) :
    IsFree ((τ * σ) ^ j * σ) := by
  have hσ : σ * σ = 1 := StarAlgEquiv.ext h.sigma_sigma
  have hσθ : SemiconjBy σ (τ * σ)⁻¹ (τ * σ) := by
    rw [SemiconjBy, mul_inv_rev, mul_inv_cancel_left, mul_assoc, hσ, mul_one, inv_eq_iff_mul_eq_one]
    exact StarAlgEquiv.ext h.tau_tau
  have hk : ∀ k : ℤ, (τ * σ) ^ k * σ = σ * ((τ * σ) ^ k)⁻¹ := fun k => by
    rw [← inv_zpow]
    exact (hσθ.zpow_right k).symm
  obtain ⟨k, rfl | rfl⟩ := j.even_or_odd'
  · rw [two_mul, zpow_add, mul_assoc, hk, ← mul_assoc]
    exact h.isFree_sigma.conj _
  · rw [two_mul, add_right_comm, zpow_add, mul_assoc, hk, ← mul_assoc, zpow_add_one,
      mul_assoc _ (τ * σ), mul_assoc τ, hσ, mul_one]
    exact h.isFree_tau.conj _

/-- An element that intertwines the identity with a power of `τ σ` on the fixed algebra of `σ` does
so on the whole algebra. -/
theorem IsInvolutionPair.eq_zero_or_forall_mul [Nontrivial A] (h : IsInvolutionPair σ τ w)
    (hA : HasTrivialCentre A) (hpos : ∀ a : A, star a * a = 0 → a = 0) {j : ℤ} {b : A}
    (hb : ∀ x, σ x = x → x * b = b * ((τ * σ) ^ j) x) :
    b = 0 ∨ ∀ x, x * b = b * ((τ * σ) ^ j) x := by
  obtain ⟨ρ, hρ, hρσ⟩ : ∃ ρ : A ≃⋆ₐ[ℂ] A, (τ * σ) ^ j = ρ ∧ IsFree (ρ * σ) :=
    ⟨_, rfl, h.isFree_zpow_mul j⟩
  rcases h.eq_zero_or_exists_inv hA hpos (φ := ρ) (fun x _ => map_star ρ x) (fun a ha => by
    obtain ⟨c, hc⟩ := h.eq_smul_one hA (a := ρ.symm a) fun x hx => by
      rw [← ρ.symm_apply_apply (_ * x), map_mul, ρ.apply_symm_apply, ha x hx, map_mul,
        ρ.symm_apply_apply]
    exact ⟨c, by rw [← ρ.apply_symm_apply a, hc, map_smul, map_one]⟩)
    (fun x hx => hρ ▸ hb x hx) with rfl | ⟨b', hbb', hb'b⟩
  · exact Or.inl rfl
  obtain ⟨κ, hκ⟩ := exists_conj (ρ.symm.toAlgEquiv : A →ₐ[ℂ] A) (g := ρ.symm b') (g' := ρ.symm b)
    (by rw [← map_mul, hb'b, map_one]) (by rw [← map_mul, hbb', map_one])
  replace hκ : ∀ x, x * b = b * ρ (κ x) := fun x => by
    rw [hκ, map_mul, map_mul, ρ.apply_symm_apply, ρ.apply_symm_apply, ← mul_assoc, ← mul_assoc,
      hbb', one_mul]
    exact congrArg (· * b) (ρ.apply_symm_apply x).symm
  rcases h.eq_self_or_eq_sigma hA (κ := κ) fun x hx => by
    have e := (hκ x).symm.trans (hb x hx)
    rw [hρ] at e
    have e' := congrArg (b' * ·) e
    simp only [← mul_assoc, hb'b, one_mul] at e'
    exact EquivLike.injective ρ e' with e | e
  · exact Or.inr fun x => by rw [hκ, e, hρ]
  · exact Or.inl (hρσ b fun x => by rw [hκ, e]; rfl)

end FurtherTheorems.IndexFour
