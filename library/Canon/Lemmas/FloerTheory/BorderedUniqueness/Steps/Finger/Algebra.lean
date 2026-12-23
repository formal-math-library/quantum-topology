/-
A death followed by a translate gives a step map.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Step

/-!
# A death and a translate

The finger read backwards is a death followed by a translate.  The translate has an invertible
matrix, which carries the last differential to the middle, where the first matrix is a death.  So
the product is a homotopy equivalence as soon as it commutes with the outer differentials and the
first has ones on the pairs, and the step has a step map.

## Main results

* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_death_translate`: the product.
* `FloerTheory.BorderedUniqueness.hasStepMap_of_death_translate`: the step map.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A Y Y₁ Y₂ X X₁ X₂ E : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype X] [Fintype X₁]
  [Fintype X₂] [Fintype E] [DecidableEq E]
  {s : A → ZMod 2} {t : Y → ZMod 2} {t₁ : Y₁ → ZMod 2} {t₂ : Y₂ → ZMod 2}
  {dR : Matrix Y Y (ZMod 2)} {dR₂ : Matrix Y₂ Y₂ (ZMod 2)} {G : Matrix Y Y₁ (ZMod 2)}
  {G' : Matrix Y₁ Y₂ (ZMod 2)}

/-- **A death and a translate.**  A matrix matched up to pairs dying, followed by a triangular
one, is an equivalence of any differentials that it commutes with, with ones on the pairs. -/
theorem isMatrixEquivalence_of_death_translate (hR : IsIdemCompatible t t dR)
    (hR₂ : IsIdemCompatible t₂ t₂ dR₂) (hG : IsIdemCompatible t t₁ G)
    (hG' : IsIdemCompatible t₁ t₂ G') (hsq : dR * dR = 0) (hsq₂ : dR₂ * dR₂ = 0)
    (hcomm : dR * (G * G') = G * G' * dR₂) (σ : Y ≃ Y₁ ⊕ (E ⊕ E))
    (one : ∀ m, G (σ.symm (.inl m)) m ≠ 0)
    (dead : ∀ i, dR (σ.symm (.inr (.inl i))) (σ.symm (.inr (.inr i))) ≠ 0)
    (acyclic : ∀ p : Y₁ ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
      Sum.elim (fun m => G (σ.symm (Sum.map id Sum.inl p)) m)
        (fun i => dR (σ.symm (Sum.map id Sum.inl p)) (σ.symm (.inr (.inr i)))) q ≠ 0) p p)
    (σ' : Y₁ ≃ Y₂) (one' : ∀ m, G' m (σ' m) ≠ 0)
    (acyclic' : ∀ m, ¬ Relation.TransGen (fun a b => a ≠ b ∧ G' a (σ' b) ≠ 0) m m) :
    IsMatrixEquivalence t dR t₂ dR₂ (G * G') := by
  -- the inverse of the translate carries the last differential to the middle
  obtain ⟨-, -, K, h, k, hK, -, -, -, hGK, hKG⟩ :=
    isMatrixEquivalence_of_bijection (dA := 0) (dB := 0) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hG'
      (zero_mul _) (zero_mul _) (by simp) σ' one' acyclic'
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero] at hGK hKG
  set d₁ := G' * dR₂ * K with hd₁
  have hd : d₁ * G' = G' * dR₂ := by rw [hd₁, Matrix.mul_assoc, hKG, Matrix.mul_one]
  have hsq₁ : d₁ * d₁ = 0 := by
    calc d₁ * d₁ = d₁ * G' * dR₂ * K := by rw [hd₁]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hd, Matrix.mul_assoc G', hsq₂, Matrix.mul_zero, Matrix.zero_mul]
  have hid : IsIdemCompatible t₁ t₁ d₁ := (hG'.mul hR₂).mul hK
  refine (isMatrixEquivalence_of_death hR hid hG hsq hsq₁ ?_ σ one dead acyclic).trans
    (isMatrixEquivalence_of_bijection hid hR₂ hG' hsq₁ hsq₂ hd σ' one' acyclic')
  calc dR * G = dR * (G * G') * K := by
        rw [Matrix.mul_assoc dR, Matrix.mul_assoc G, hGK, Matrix.mul_one]
    _ = G * d₁ := by rw [hcomm, hd₁]; simp only [Matrix.mul_assoc]

variable {e : {p : A × Y // s p.1 = t p.2} → X} {e₁ : {p : A × Y₁ // s p.1 = t₁ p.2} → X₁}
  {e₂ : {p : A × Y₂ // s p.1 = t₂ p.2} → X₂} {d : Matrix X X (ZMod 2)}
  {d₁ : Matrix X₁ X₁ (ZMod 2)} {d₂ : Matrix X₂ X₂ (ZMod 2)} {dA : Matrix A A (ZMod 2)}

/-- **The step map of a death and a translate.** -/
theorem hasStepMap_of_death_translate (hd : d * d = 0) (hd₂ : d₂ * d₂ = 0)
    (he₁ : Function.Injective e₁)
    (hsplit : ∃ dR₂, IsIdemCompatible t₂ t₂ dR₂ ∧ IsSplitQuotient e₂ d₂ dA dR₂)
    {F : Matrix X X₁ (ZMod 2)} {F' : Matrix X₁ X₂ (ZMod 2)} (hF : d * F = F * d₁)
    (hF' : d₁ * F' = F' * d₂) (hG : IsIdemCompatible t t₁ G) (hG' : IsIdemCompatible t₁ t₂ G')
    (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e₁ q) = 0)
    (hblock : ∀ p q, F (e p) (e₁ q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (hout' : ∀ x, x ∉ Set.range e₁ → ∀ q, F' x (e₂ q) = 0)
    (hblock' : ∀ p q, F' (e₁ p) (e₂ q) = if p.1.1 = q.1.1 then G' p.1.2 q.1.2 else 0)
    (σ : Y ≃ Y₁ ⊕ (E ⊕ E)) (one : ∀ m, G (σ.symm (.inl m)) m ≠ 0)
    (hdead : ∀ dR, IsIdemCompatible t t dR → IsSplitQuotient e d dA dR →
      (∀ i, dR (σ.symm (.inr (.inl i))) (σ.symm (.inr (.inr i))) ≠ 0) ∧
      ∀ p : Y₁ ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
        Sum.elim (fun m => G (σ.symm (Sum.map id Sum.inl p)) m)
          (fun i => dR (σ.symm (Sum.map id Sum.inl p)) (σ.symm (.inr (.inr i)))) q ≠ 0) p p)
    (σ' : Y₁ ≃ Y₂) (one' : ∀ m, G' m (σ' m) ≠ 0)
    (acyclic' : ∀ m, ¬ Relation.TransGen (fun a b => a ≠ b ∧ G' a (σ' b) ≠ 0) m m) :
    HasStepMap e e₂ d d₂ dA := by
  obtain ⟨dR₂, hR₂, hq₂⟩ := hsplit
  refine ⟨hd, hd₂, fun dR hR hq => ?_⟩
  obtain ⟨dead, acyclic⟩ := hdead dR hR hq
  obtain ⟨h1, h2, h3⟩ := actsOnSecond_mul (e := e) (e' := e₁) (e'' := e₂) he₁ hG hG' hout hblock
    hout' hblock'
  exact ⟨dR₂, F * F', G * G', hR₂, hq₂, h3, by rw [← Matrix.mul_assoc, hF, Matrix.mul_assoc,
    hF', ← Matrix.mul_assoc], h1, h2, fun hsq hsq₂ hcomm =>
      isMatrixEquivalence_of_death_translate hR hR₂ hG hG' hsq hsq₂ hcomm σ one dead acyclic σ'
        one' acyclic'⟩

end FloerTheory.BorderedUniqueness

end
