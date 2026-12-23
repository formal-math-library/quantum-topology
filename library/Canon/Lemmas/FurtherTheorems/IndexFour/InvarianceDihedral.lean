/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.IndexFour.FixedAlgebra

/-!
# The obstruction of two involutions is an invariant of their subfactor

Let `σ` and `τ` be outer involutions whose product `τ σ` has a finite outer period and the
obstruction `γ`. The fixed algebra of `σ` in the crossed product by `τ` is an inclusion of index
four. An isomorphism of two such inclusions carries the algebra in the middle to the other one,
unless both obstructions are one, and so the inclusion determines `γ`.

## Main definitions

* `FurtherTheorems.IndexFour.IsInvolutionProduct`: the crossed product by an involution.

## Main results

* `FurtherTheorems.IndexFour.IsDihedralTwist.eq_of_isInvolutionProduct`: the obstruction is an
  invariant of the inclusion.
-/

namespace FurtherTheorems.IndexFour

variable {A M : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring M] [StarRing M] [Algebra ℂ M]
  {σ τ : A ≃⋆ₐ[ℂ] A} {m : ℕ} {u w : A} {γ : ℂ} {ι : A →⋆ₐ[ℂ] M} {s : M}

/-- The algebra is the crossed product by an involution `τ`, implemented by `s`. -/
structure IsInvolutionProduct (ι : A →⋆ₐ[ℂ] M) (τ : A ≃⋆ₐ[ℂ] A) (s : M) : Prop where
  /-- `s` is an involution. -/
  mul_self : s * s = 1
  /-- `s` implements `τ`. -/
  mul_apply : ∀ x, s * ι x = ι (τ x) * s
  /-- Every element is a sum of two parts. -/
  exists_add : ∀ z, ∃ a b, z = ι a + ι b * s
  /-- The two parts are unique. -/
  eq_zero : ∀ a b, ι a + ι b * s = 0 → a = 0 ∧ b = 0

/-- The algebra embeds in the crossed product. -/
theorem IsInvolutionProduct.injective (H : IsInvolutionProduct ι τ s) : Function.Injective ι :=
  (injective_iff_map_eq_zero ι).2 fun a ha => (H.eq_zero a 0 (by rw [ha, map_zero, zero_mul,
    add_zero])).1

/-- The two parts of an element are unique. -/
theorem IsInvolutionProduct.ext (H : IsInvolutionProduct ι τ s) {a b a' b' : A}
    (h : ι a + ι b * s = ι a' + ι b' * s) : a = a' ∧ b = b' := by
  have := H.eq_zero (a - a') (b - b') (by
    rw [map_sub, map_sub, sub_mul, sub_add_sub_comm, h, sub_self])
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- A unitary of the crossed product that normalises the fixed algebra of `σ`. -/
theorem IsDihedralTwist.exists_or_eq_one [Nontrivial A] (h : IsDihedralTwist σ τ m u w γ)
    (H : IsInvolutionProduct ι τ s) (hA : HasTrivialCentre A)
    (hpos : ∀ a : A, star a * a = 0 → a = 0) {t : M} (ht : star t * t = 1) (ht' : t * star t = 1)
    {ψ : A → A} (hψ : ∀ y, σ y = y → σ (ψ y) = ψ y)
    (hψt : ∀ y, σ y = y → ι y * t = t * ι (ψ y))
    (hψ' : ∀ x, σ x = x → ∃ y, σ y = y ∧ ψ y = x) {v : A} (hv : σ v = v) (htv : t * t = ι v)
    (hp : ∀ p, σ p = p → (∀ y, σ y = y → y * p = p * ψ y) → p = 0) :
    (∃ q q', σ q = q ∧ σ q' = q' ∧ q * q' = 1 ∧ q' * q = 1 ∧ t = ι (q * w)) ∨ γ = 1 := by
  have hψs : ∀ y, σ y = y → ψ (star y) = star (ψ y) := fun y hy => by
    have hy' : σ (star y) = star y := by rw [map_star, hy]
    have e := congrArg star (hψt _ hy')
    rw [star_mul, star_mul, ← map_star, ← map_star, star_star] at e
    refine star_injective (H.injective ?_)
    rw [star_star, ← mul_one (ι (star (ψ (star y)))), ← ht, ← mul_assoc, ← e, mul_assoc, hψt _ hy,
      ← mul_assoc, ht, one_mul]
  obtain ⟨a, b, rfl⟩ := H.exists_add t
  have hab : ∀ y, σ y = y → y * a = a * ψ y ∧ y * b = b * τ (ψ y) := fun y hy => by
    refine H.ext ?_
    have e := hψt y hy
    rwa [mul_add, add_mul, ← map_mul, ← map_mul, ← mul_assoc, ← map_mul, mul_assoc _ s,
      H.mul_apply, ← mul_assoc, ← map_mul] at e
  -- the part in the algebra is odd under `σ`
  have ha : σ a = -a := by
    have e := hp (a + σ a) (by rw [map_add, h.sigma_sigma, add_comm]) fun y hy => by
      have e1 := congrArg σ (hab y hy).1
      rw [map_mul, map_mul, hy, hψ y hy] at e1
      rw [mul_add, add_mul, (hab y hy).1, e1]
    exact eq_neg_of_add_eq_zero_right e
  have ha' := h.eq_zero_or_exists_inv hA hpos (b := a) hψs
    (fun c hc => h.eq_smul_one hA fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hψ' x hx
      exact hc y hy) fun y hy => (hab y hy).1
  have hb' := h.eq_zero_or_exists_inv hA hpos (b := b) (φ := τ ∘ ψ)
    (fun y hy => by rw [Function.comp_apply, hψs y hy, map_star, Function.comp_apply])
    (fun c hc => by
      obtain ⟨d, hd⟩ := h.eq_smul_one hA (a := τ c) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hψ' x hx
        have := congrArg τ (hc y hy)
        rwa [map_mul, map_mul, Function.comp_apply, h.tau_tau] at this
      exact ⟨d, by rw [← h.tau_tau c, hd, map_smul, map_one]⟩) fun y hy => (hab y hy).2
  have h0 : ∀ {c c' d d' : A}, c' * c = 1 → d * d' = 1 → c * d ≠ 0 := fun {c c' d d'} hc hd e => by
    refine one_ne_zero (α := A) ?_
    rw [← hd, ← one_mul d, ← hc, mul_assoc c', e, mul_zero, zero_mul]
  rcases hb' with rfl | ⟨b', hbb', hb'b⟩
  · -- then `t` lies in the algebra
    rw [map_zero, zero_mul, add_zero] at ht ⊢
    rcases ha' with rfl | ⟨a', haa', ha'a⟩
    · rw [map_zero, mul_zero, ← map_one ι, ← map_zero ι] at ht
      exact absurd (H.injective ht) zero_ne_one
    · refine Or.inl ⟨a * star w, w * a', ?_, ?_, ?_, ?_, ?_⟩
      · rw [map_mul, ha, h.star_apply, neg_mul_neg]
      · have e := congrArg (a' * σ ·) haa'
        simp only [map_mul, map_one, mul_one, ha, neg_mul, mul_neg, ← mul_assoc, ha'a,
          one_mul] at e
        rw [map_mul, h.sigma_apply, neg_mul, ← mul_neg, e]
      · rw [mul_assoc, ← mul_assoc (star w), h.star_mul_self, one_mul, haa']
      · rw [mul_assoc, ← mul_assoc a', ha'a, one_mul, h.mul_star_self]
      · rw [mul_assoc, h.star_mul_self, mul_one]
  · rcases ha' with rfl | ⟨a', haa', ha'a⟩
    · -- then `σ` and `τ` commute up to an inner automorphism
      refine Or.inr ?_
      rw [map_zero, zero_add] at htv
      have hbb : b * τ b = v := H.injective <| by
        rw [← htv, mul_assoc (ι b), ← mul_assoc s, H.mul_apply, mul_assoc (ι (τ b)), H.mul_self,
          mul_one, map_mul]
      obtain ⟨κ, hκ⟩ := exists_conj (τ.toAlgEquiv : A →ₐ[ℂ] A) hbb' hb'b
      replace hκ : ∀ x, κ x = b * τ x * b' := hκ
      have hκψ : ∀ y, σ y = y → κ (ψ y) = y := fun y hy => by
        rw [hκ, ← (hab y hy).2, mul_assoc, hbb', mul_one]
      have hκσ := h.map_sigma h.toIsInvolutionPair hA (α := κ) (fun y => ⟨τ (b' * y * b), by
          rw [hκ, h.tau_tau, ← mul_assoc, ← mul_assoc, hbb', one_mul, mul_assoc, hbb', mul_one]⟩)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := hψ' x hx
          rw [hκψ y hy, hy])
        fun y hy => ⟨ψ y, hψ y hy, hκψ y hy⟩
      have hm : m = 2 := by
        refine (lt_or_eq_of_le h.two_le).resolve_left (fun hm => ?_) |>.symm
        refine h0 ?_ hbb' (h.isTwist.isFree 2 two_pos hm (σ b' * b) fun y => ?_) (c' := σ b)
        · rw [← map_mul, hbb', map_one]
        · have e := hκσ (τ (σ y))
          rw [hκ, hκ, h.tau_tau, map_mul, map_mul, h.sigma_sigma] at e
          have hσ : σ b' * σ b = 1 := by rw [← map_mul, hb'b, map_one]
          calc y * (σ b' * b) = σ b' * (σ b * y * σ b') * b := by
                rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hσ, one_mul]
            _ = σ b' * b * τ (σ (τ (σ y))) := by
                rw [e, mul_assoc, mul_assoc _ b', hb'b, mul_one, mul_assoc]
      subst hm
      refine (obstruction_eq_of_conj (θ := fun x => κ (σ x)) (α := AlgHom.id ℂ A)
        (θ₁ := ((τ * σ).toAlgEquiv : A →ₐ[ℂ] A)) (n := 2) (u := v) (u' := τ b' * b') hA
        Function.surjective_id hb'b hbb' (fun x => ?_) ?_ ?_ (fun x => ?_) ?_
        h.isTwist.mul_star_self h.isTwist.star_mul_self h.isTwist.pow_apply
        h.isTwist.apply_self).symm
      · change τ (σ x) = b' * κ (σ x) * b
        rw [hκ, ← mul_assoc, ← mul_assoc, hb'b, one_mul, mul_assoc, hb'b, mul_one]
      · rw [← hbb, mul_assoc, ← mul_assoc (τ b), ← map_mul, hbb', map_one, one_mul, hbb']
      · rw [← hbb, mul_assoc, ← mul_assoc b', hb'b, one_mul, ← map_mul, hb'b, map_one]
      · change κ (σ (κ (σ x))) = _
        rw [hκσ, h.sigma_sigma, hκ, hκ, map_mul, map_mul, h.tau_tau, ← hbb]
        simp only [mul_assoc]
      · rw [hv, hκ, ← hbb, map_mul, h.tau_tau, one_smul, ← mul_assoc, mul_assoc _ b b', hbb',
          mul_one]
    · -- then `τ` or `τ σ` would be inner
      exfalso
      have hg : a' * b * (b' * a) = 1 := by rw [mul_assoc, ← mul_assoc b, hbb', one_mul, ha'a]
      have hg' : b' * a * (a' * b) = 1 := by rw [mul_assoc, ← mul_assoc a, haa', one_mul, hb'b]
      obtain ⟨κ, hκ⟩ := exists_conj (τ.toAlgEquiv : A →ₐ[ℂ] A) hg hg'
      replace hκ : ∀ x, κ x * (a' * b) = a' * b * τ x := fun x => by
        rw [hκ, mul_assoc, hg', mul_one]
        rfl
      rcases h.eq_self_or_eq_sigma hA (κ := κ) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hψ' x hx
        rw [← mul_one (κ (ψ y)), ← hg, ← mul_assoc, hκ, mul_assoc a', ← (hab y hy).2, mul_assoc,
          mul_assoc y, ← mul_assoc b, hbb', one_mul, (hab y hy).1, ← mul_assoc, ha'a,
          one_mul] with e | e
      · exact h0 haa' hbb' (h.isFree_tau _ fun x => by rw [← hκ, e])
      · have := h.isTwist.isFree 1 one_pos h.two_le
        rw [pow_one] at this
        refine h0 haa' hbb' (this _ fun x => ?_)
        change _ = _ * τ (σ x)
        rw [← hκ, e, h.sigma_sigma]

section Isomorphism

variable {A₁ M₁ : Type*} [Ring A₁] [StarRing A₁] [Algebra ℂ A₁] [Ring M₁] [StarRing M₁]
  [Algebra ℂ M₁] {σ₁ τ₁ : A₁ ≃⋆ₐ[ℂ] A₁} {u₁ w₁ : A₁} {γ₁ : ℂ} {ι₁ : A₁ →⋆ₐ[ℂ] M₁} {s₁ : M₁}

/-- An isomorphism of the inclusions that carries the algebra in the middle to the other. -/
theorem IsDihedralTwist.eq_of_surjective [Nontrivial A₁] (h : IsDihedralTwist σ τ m u w γ)
    (h₁ : IsDihedralTwist σ₁ τ₁ m u₁ w₁ γ₁) (H : IsInvolutionProduct ι τ s)
    (H₁ : IsInvolutionProduct ι₁ τ₁ s₁) (hA₁ : HasTrivialCentre A₁) (Φ : M ≃⋆ₐ[ℂ] M₁)
    (hΦ' : (fun x => Φ (ι x)) '' {x | σ x = x} = ι₁ '' {x | σ₁ x = x}) {α : A →ₐ[ℂ] A₁}
    (hα : Function.Surjective α) (hΦ : ∀ x, Φ (ι x) = ι₁ (α x)) : γ = γ₁ := by
  have hN : ∀ x, σ x = x → σ₁ (α x) = α x := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hΦ'.subset ⟨x, hx, rfl⟩
    rwa [← H₁.injective (hxy.trans (hΦ x))]
  have hN' : ∀ y, σ₁ y = y → ∃ x, σ x = x ∧ α x = y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hΦ'.superset ⟨y, hy, rfl⟩
    exact ⟨x, hx, H₁.injective ((hΦ x).symm.trans hxy)⟩
  obtain ⟨a, b, hab⟩ := H₁.exists_add (Φ s)
  have hx : ∀ x, a * α x = α (τ x) * a ∧ b * τ₁ (α x) = α (τ x) * b := fun x => by
    refine H₁.ext ?_
    have e := congrArg Φ (H.mul_apply x)
    rw [map_mul, map_mul, hΦ, hΦ, hab, add_mul, mul_add, mul_assoc, H₁.mul_apply] at e
    simpa only [map_mul, ← mul_assoc] using e
  have ha : a = 0 := by
    obtain ⟨a, rfl⟩ := hα a
    have hinj : Function.Injective α := fun x y e => H.injective <| EquivLike.injective Φ <| by
      rw [hΦ, hΦ, e]
    rw [h.isFree_tau a fun x => ?_, map_zero]
    apply hinj
    rw [map_mul, map_mul, (hx _).1, h.tau_tau]
  rw [ha, map_zero, zero_add] at hab
  have hb : b * τ₁ b = 1 := H₁.injective <| by
    have e := congrArg Φ H.mul_self
    rwa [map_mul, hab, mul_assoc (ι₁ b), ← mul_assoc s₁, H₁.mul_apply, mul_assoc (ι₁ (τ₁ b)),
      H₁.mul_self, mul_one, ← map_mul, map_one, ← map_one ι₁] at e
  have hb' : τ₁ b * b = 1 := by rw [← h₁.tau_tau (τ₁ b * b), map_mul, h₁.tau_tau, hb, map_one]
  refine h.isTwist.eq_of_conj hA₁ h₁.isTwist hα hb' hb fun x => ?_
  change τ₁ (σ₁ (α x)) = τ₁ b * α (τ (σ x)) * b
  rw [h.map_sigma h₁.toIsInvolutionPair hA₁ hα hN hN', mul_assoc, ← (hx _).2, ← mul_assoc, hb',
    one_mul]

/-- An isomorphism of the inclusions carries the algebra in the middle to the other, unless the
obstruction is one. -/
theorem IsDihedralTwist.exists_surjective_or_eq_one [Nontrivial A₁]
    (h : IsDihedralTwist σ τ m u w γ)
    (h₁ : IsDihedralTwist σ₁ τ₁ m u₁ w₁ γ₁) (H₁ : IsInvolutionProduct ι₁ τ₁ s₁)
    (H : IsInvolutionProduct ι τ s) (hA : HasTrivialCentre A)
    (hA₁ : HasTrivialCentre A₁) (hpos₁ : ∀ a : A₁, star a * a = 0 → a = 0) (Φ : M ≃⋆ₐ[ℂ] M₁)
    (hΦ : (fun x => Φ (ι x)) '' {x | σ x = x} = ι₁ '' {x | σ₁ x = x}) :
    (∃ α : A →ₐ[ℂ] A₁, Function.Surjective α ∧ ∀ x, Φ (ι x) = ι₁ (α x)) ∨ γ₁ = 1 := by
  have hN : ∀ x, σ x = x → ∃ y, σ₁ y = y ∧ ι₁ y = Φ (ι x) := fun x hx => hΦ.subset ⟨x, hx, rfl⟩
  have hN' : ∀ y, σ₁ y = y → ∃ x, σ x = x ∧ Φ (ι x) = ι₁ y := fun y hy => hΦ.superset ⟨y, hy, rfl⟩
  -- the automorphism of the fixed algebra that `w` implements
  have hex : ∀ y, ∃ y', σ₁ y = y → σ₁ y' = y' ∧ ι₁ y * Φ (ι w) = Φ (ι w) * ι₁ y' := fun y => by
    by_cases hy : σ₁ y = y
    · obtain ⟨x, hx, hxy⟩ := hN' y hy
      obtain ⟨y', hy', hxy'⟩ := hN _ (h.fixed_conj' hx)
      refine ⟨y', fun _ => ⟨hy', ?_⟩⟩
      rw [hxy', ← hxy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc,
        h.mul_star_self, one_mul]
    · exact ⟨0, fun e => absurd e hy⟩
  choose ψ hψ using hex
  have ht : star (Φ (ι w)) * Φ (ι w) = 1 := by
    rw [← map_star, ← map_star, ← map_mul, ← map_mul, h.star_mul_self, map_one, map_one]
  have ht' : Φ (ι w) * star (Φ (ι w)) = 1 := by
    rw [← map_star, ← map_star, ← map_mul, ← map_mul, h.mul_star_self, map_one, map_one]
  have hψw : ∀ x, σ x = x → ∃ y, σ₁ y = y ∧ ι₁ y = Φ (ι (w * x * star w)) ∧
      ι₁ (ψ y) = Φ (ι x) := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hN _ (h.fixed_conj hx)
    refine ⟨y, hy, hxy, ?_⟩
    have e := (hψ y hy).2
    rw [hxy, ← map_mul, ← map_mul, mul_assoc _ _ w, h.star_mul_self, mul_one, map_mul, map_mul] at e
    rw [← one_mul (ι₁ _), ← ht, mul_assoc, ← e, ← mul_assoc, ht, one_mul]
  obtain ⟨v, hv, hvw⟩ := hN _ h.fixed_sq
  refine (h₁.exists_or_eq_one H₁ hA₁ hpos₁ ht ht' (fun y hy => (hψ y hy).1)
    (fun y hy => (hψ y hy).2) (fun x₁ hx₁ => ?_) hv (by rw [hvw, map_mul, map_mul])
    fun p hp hpy => ?_).imp_left ?_
  · obtain ⟨x, hx, hxx₁⟩ := hN' x₁ hx₁
    obtain ⟨y, hy, -, hxy⟩ := hψw x hx
    exact ⟨y, hy, H₁.injective (hxy.trans hxx₁)⟩
  · obtain ⟨p₀, hp₀, hpp⟩ := hN' p hp
    obtain ⟨c, hc⟩ := h.eq_smul_one hA (a := star w * p₀) fun x hx => by
      obtain ⟨y, hy, hxy, hxy'⟩ := hψw x hx
      have e := congrArg ι₁ (hpy y hy)
      rw [map_mul, map_mul, hxy, hxy', ← hpp, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
      have e' : w * x * star w * p₀ = p₀ * x := H.injective (EquivLike.injective Φ e)
      rw [mul_assoc, ← e', ← mul_assoc, ← mul_assoc, ← mul_assoc, h.star_mul_self, one_mul,
        mul_assoc]
    have hw : p₀ = c • w := by
      rw [← one_mul p₀, ← h.mul_star_self, mul_assoc, hc, mul_smul_comm, mul_one]
    have h0 : p₀ = 0 := by
      have e : (2 : ℂ) • p₀ = 0 := by
        rw [two_smul]
        nth_rw 1 [← hp₀]
        rw [hw, map_smul, h.sigma_apply, smul_neg, neg_add_cancel]
      exact (smul_eq_zero.1 e).resolve_left two_ne_zero
    refine H₁.injective ?_
    rw [← hpp, h0, map_zero, map_zero, map_zero]
  · rintro ⟨q, q', hq, hq', hqq', hq'q, hqw⟩
    have h1 : ∀ x, ∃ y, ι₁ y = Φ (ι x) := fun x => by
      obtain ⟨x₀, x₁, h₀, h₁, rfl⟩ := h.exists_add x
      obtain ⟨y₀, -, h₀⟩ := hN _ h₀
      obtain ⟨y₁, -, h₁⟩ := hN _ h₁
      exact ⟨y₀ + y₁ * (q * w₁), by simp only [map_add, map_mul, h₀, h₁, ← hqw]⟩
    have h2 : ∀ y, ∃ x, Φ (ι x) = ι₁ y := fun y => by
      obtain ⟨y₀, y₁, e₀, e₁, rfl⟩ := h₁.exists_add y
      obtain ⟨x₀, -, h₀⟩ := hN' _ e₀
      obtain ⟨x₁, -, h₁⟩ := hN' (y₁ * q') (by rw [map_mul, e₁, hq'])
      refine ⟨x₀ + x₁ * w, ?_⟩
      rw [map_add, map_mul, map_add, map_mul, h₀, h₁, hqw, ← map_mul, mul_assoc, ← mul_assoc q',
        hq'q, one_mul, map_add]
    let e := AlgEquiv.ofInjective (ι₁ : A₁ →ₐ[ℂ] M₁) H₁.injective
    let f := ((Φ.toAlgEquiv : M →ₐ[ℂ] M₁).comp (ι : A →ₐ[ℂ] M)).codRestrict
      (ι₁ : A₁ →ₐ[ℂ] M₁).range h1
    have hf : ∀ x, Φ (ι x) = ι₁ (e.symm (f x)) := fun x =>
      (congrArg Subtype.val (e.apply_symm_apply (f x))).symm
    refine ⟨e.symm.toAlgHom.comp f, fun y => ?_, hf⟩
    obtain ⟨x, hx⟩ := h2 y
    exact ⟨x, H₁.injective ((hf x).symm.trans hx)⟩

/-- **The obstruction is an invariant of the inclusion.** -/
theorem IsDihedralTwist.eq_of_isInvolutionProduct [Nontrivial A] [Nontrivial A₁]
    (h : IsDihedralTwist σ τ m u w γ) (h₁ : IsDihedralTwist σ₁ τ₁ m u₁ w₁ γ₁)
    (H : IsInvolutionProduct ι τ s) (H₁ : IsInvolutionProduct ι₁ τ₁ s₁)
    (hA : HasTrivialCentre A) (hA₁ : HasTrivialCentre A₁)
    (hpos : ∀ a : A, star a * a = 0 → a = 0) (hpos₁ : ∀ a : A₁, star a * a = 0 → a = 0)
    (Φ : M ≃⋆ₐ[ℂ] M₁) (hΦ : (fun x => Φ (ι x)) '' {x | σ x = x} = ι₁ '' {x | σ₁ x = x}) :
    γ = γ₁ := by
  rcases h.exists_surjective_or_eq_one h₁ H₁ H hA hA₁ hpos₁ Φ hΦ with ⟨α, hα, hαΦ⟩ | e₁
  · exact h.eq_of_surjective h₁ H H₁ hA₁ Φ hΦ hα hαΦ
  have hΦ' : (fun y => Φ.symm (ι₁ y)) '' {y | σ₁ y = y} = ι '' {x | σ x = x} := by
    rw [← Set.image_image Φ.symm ι₁, ← hΦ, Set.image_image]
    simp only [StarAlgEquiv.symm_apply_apply]
  rcases h₁.exists_surjective_or_eq_one h H H₁ hA₁ hA hpos Φ.symm hΦ' with ⟨α, hα, hαΦ⟩ | e
  · exact (h₁.eq_of_surjective h H₁ H hA Φ.symm hΦ' hα hαΦ).symm
  · rw [e, e₁]

end Isomorphism

end FurtherTheorems.IndexFour
