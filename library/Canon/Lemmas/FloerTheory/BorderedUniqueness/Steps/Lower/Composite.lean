/-
Two matched maps out of a complex with pairs dying that compose to a step map.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Step

/-!
# Steps through a middle complex with pairs dying

A slide of lower circles is undone by two maps through a middle complex.  The complex after the
slide has, besides the partners, pairs with one as the coefficient of the differential of its
quotient.  The first map has ones at the partners and the second one carries these on to the
generators before the slide.  When the other entries, read on those generators and the pairs, have
no cycle, the product and the differential after the slide match the cone of the composite, so
going back along the slide has a step map.

## Main results

* `FloerTheory.BorderedUniqueness.hasStepMap_of_matched_death`: the step map.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A Y Y₁ Y₂ X X₁ X₂ E : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype X] [Fintype X₁] [Fintype X₂] [Fintype E]
  [DecidableEq E]
  {s : A → ZMod 2} {t : Y → ZMod 2} {t₁ : Y₁ → ZMod 2} {t₂ : Y₂ → ZMod 2}
  {e : {p : A × Y // s p.1 = t p.2} → X} {e₁ : {p : A × Y₁ // s p.1 = t₁ p.2} → X₁}
  {e₂ : {p : A × Y₂ // s p.1 = t₂ p.2} → X₂} {d : Matrix X X (ZMod 2)}
  {d₁ : Matrix X₁ X₁ (ZMod 2)} {d₂ : Matrix X₂ X₂ (ZMod 2)} {dA : Matrix A A (ZMod 2)}
  {dR₂ : Matrix Y₂ Y₂ (ZMod 2)}

/-- **The step map of two matched maps with pairs dying.** -/
theorem hasStepMap_of_matched_death (hd : d * d = 0) (hd₂ : d₂ * d₂ = 0)
    (he₁ : Function.Injective e₁) (hR₂ : IsIdemCompatible t₂ t₂ dR₂)
    (hq₂ : IsSplitQuotient e₂ d₂ dA dR₂)
    {F : Matrix X X₁ (ZMod 2)} {F' : Matrix X₁ X₂ (ZMod 2)} (hF : d * F = F * d₁)
    (hF' : d₁ * F' = F' * d₂) {G : Matrix Y Y₁ (ZMod 2)} {G' : Matrix Y₁ Y₂ (ZMod 2)}
    (hG : IsIdemCompatible t t₁ G) (hG' : IsIdemCompatible t₁ t₂ G')
    (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e₁ q) = 0)
    (hblock : ∀ p q, F (e p) (e₁ q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (hout' : ∀ x, x ∉ Set.range e₁ → ∀ q, F' x (e₂ q) = 0)
    (hblock' : ∀ p q, F' (e₁ p) (e₂ q) = if p.1.1 = q.1.1 then G' p.1.2 q.1.2 else 0)
    (σ : Y ≃ Y₂ ⊕ (E ⊕ E)) (σ₁ : Y₂ ≃ Y₁) (one : ∀ z, G (σ.symm (.inl z)) (σ₁ z) = 1)
    (one' : ∀ z, G' (σ₁ z) z = 1)
    (dead : ∀ dR, IsIdemCompatible t t dR → IsSplitQuotient e d dA dR →
      ∀ i, dR (σ.symm (.inr (.inl i))) (σ.symm (.inr (.inr i))) = 1)
    {r : Y₂ ⊕ E → Y₂ ⊕ E → Prop}
    (hr : ∀ p z, p ≠ .inl z → G (σ.symm (Sum.map id Sum.inl p)) (σ₁ z) ≠ 0 → r p (.inl z))
    (hr' : ∀ z b, z ≠ b → G' (σ₁ z) b ≠ 0 → r (.inl z) (.inl b))
    (hdead : ∀ dR, IsIdemCompatible t t dR → IsSplitQuotient e d dA dR → ∀ p i, p ≠ .inr i →
      dR (σ.symm (Sum.map id Sum.inl p)) (σ.symm (.inr (.inr i))) ≠ 0 → r p (.inr i))
    (acyclic : ∀ p, ¬ Relation.TransGen r p p) : HasStepMap e e₂ d d₂ dA := by
  refine ⟨hd, hd₂, fun dR hR hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := actsOnSecond_mul (e := e) (e' := e₁) (e'' := e₂) he₁ hG hG' hout hblock
    hout' hblock'
  -- the composed partners, and the entries of the product off them
  have hone : ∀ b, (G * G') (σ.symm (.inl b)) b = 1 := fun b => by
    rw [mul_apply, Finset.sum_eq_single (σ₁ b) (fun m _ hm => ?_)
      fun h => absurd (Finset.mem_univ _) h, one, one', mul_one]
    obtain ⟨z, rfl⟩ := σ₁.surjective m
    have hne : z ≠ b := fun h => hm (congrArg σ₁ h)
    by_contra h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    exact acyclic (.inl b) ((Relation.TransGen.single
      (hr (.inl b) z (fun h => hne (Sum.inl.inj h).symm) h₁)).tail (hr' z b hne h₂))
  have hoff : ∀ p b, p ≠ .inl b → (G * G') (σ.symm (Sum.map id Sum.inl p)) b ≠ 0 →
      Relation.TransGen r p (.inl b) := fun p b hpb h => by
    rw [mul_apply] at h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hm
    obtain ⟨z, rfl⟩ := σ₁.surjective m
    by_cases hpz : p = .inl z
    · exact hpz ▸ .single (hr' z b (fun e => hpb (e ▸ hpz)) h₂)
    by_cases hzb : z = b
    · exact .single (hzb ▸ hr p z hpz h₁)
    exact (Relation.TransGen.single (hr p z hpz h₁)).tail (hr' z b hzb h₂)
  refine ⟨dR₂, F * F', G * G', hR₂, hq₂, h3, by rw [← Matrix.mul_assoc, hF, Matrix.mul_assoc,
    hF', ← Matrix.mul_assoc], h1, h2, fun hsq hsq₂ hcomm => ?_⟩
  refine isMatrixEquivalence_of_death hR hR₂ h3 hsq hsq₂ hcomm σ (fun b => ?_) (fun i => ?_)
    fun p hp => acyclic p (Relation.TransGen.closed (p := r) ?_ _ _ hp)
  · exact ne_of_eq_of_ne (hone b) one_ne_zero
  · exact ne_of_eq_of_ne (dead dR hR hq i) one_ne_zero
  · rintro q (b | i) ⟨hne, h⟩
    · exact hoff q b hne h
    · exact .single (hdead dR hR hq q i hne h)

end FloerTheory.BorderedUniqueness

end
