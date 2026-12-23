/-
Two matched maps that compose to a step map.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Step

/-!
# Steps through a middle complex

A small move is two maps through a middle complex, each of which has ones at the partners and
other entries only along a relation.  When the two relations together, read on the generators
before the move, have no cycle, the product has ones at the composed partners and is triangular,
so the move has a step map as soon as the complex after it has a split quotient.

## Main results

* `FloerTheory.BorderedUniqueness.mul_triangular`: the product of two triangular matrices.
* `FloerTheory.BorderedUniqueness.hasStepMap_of_matched`: the step map.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A Y Y₁ Y₂ X X₁ X₂ : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype X] [Fintype X₁]
  [Fintype X₂]

omit [Fintype Y] [DecidableEq Y] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] in
/-- **The product of two triangular matrices** has ones at the composed partners and is triangular
when the two relations together have no cycle. -/
theorem mul_triangular {G : Matrix Y Y₁ (ZMod 2)} {G' : Matrix Y₁ Y₂ (ZMod 2)} (σ : Y ≃ Y₁)
    (σ' : Y₁ ≃ Y₂) (one : ∀ y, G y (σ y) = 1) (one' : ∀ m, G' m (σ' m) = 1) {r : Y → Y → Prop}
    (hr : ∀ y z, y ≠ z → G y (σ z) ≠ 0 → r y z)
    (hr' : ∀ y z, y ≠ z → G' (σ y) (σ' (σ z)) ≠ 0 → r y z)
    (acyclic : ∀ y, ¬ Relation.TransGen r y y) :
    (∀ y, (G * G') y (σ' (σ y)) ≠ 0) ∧
      ∀ y, ¬ Relation.TransGen (fun a b => a ≠ b ∧ (G * G') a (σ' (σ b)) ≠ 0) y y := by
  refine ⟨fun y => ?_, fun y hy => acyclic y ?_⟩
  · have hprod : (G * G') y (σ' (σ y)) = 1 := by
      rw [mul_apply, Finset.sum_eq_single (σ y) (fun m _ hm => ?_)
        fun h => absurd (Finset.mem_univ _) h, one, one', mul_one]
      obtain ⟨z, rfl⟩ := σ.surjective m
      have hne : y ≠ z := fun h => hm (congrArg σ h.symm)
      by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      exact acyclic y ((Relation.TransGen.single (hr y z hne h1)).tail (hr' z y hne.symm h2))
    rw [hprod]
    exact one_ne_zero
  · refine Relation.TransGen.closed (p := r) ?_ _ _ hy
    rintro a b ⟨hab, h⟩
    rw [mul_apply] at h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hm
    obtain ⟨z, rfl⟩ := σ.surjective m
    by_cases haz : a = z
    · exact .single (hr' a b hab (haz ▸ h2))
    by_cases hzb : z = b
    · exact .single (hzb ▸ hr a z haz h1)
    exact (Relation.TransGen.single (hr a z haz h1)).tail (hr' z b hzb h2)

variable {s : A → ZMod 2} {t : Y → ZMod 2} {t₁ : Y₁ → ZMod 2} {t₂ : Y₂ → ZMod 2}
  {e : {p : A × Y // s p.1 = t p.2} → X} {e₁ : {p : A × Y₁ // s p.1 = t₁ p.2} → X₁}
  {e₂ : {p : A × Y₂ // s p.1 = t₂ p.2} → X₂} {d : Matrix X X (ZMod 2)}
  {d₁ : Matrix X₁ X₁ (ZMod 2)} {d₂ : Matrix X₂ X₂ (ZMod 2)} {dA : Matrix A A (ZMod 2)}

omit [DecidableEq Y₁] in
/-- **The step map of two matched maps.** -/
theorem hasStepMap_of_matched (hd : d * d = 0) (hd₂ : d₂ * d₂ = 0) (he₁ : Function.Injective e₁)
    (hsplit : ∃ dR₂, IsIdemCompatible t₂ t₂ dR₂ ∧ IsSplitQuotient e₂ d₂ dA dR₂)
    {F : Matrix X X₁ (ZMod 2)} {F' : Matrix X₁ X₂ (ZMod 2)} (hF : d * F = F * d₁)
    (hF' : d₁ * F' = F' * d₂) {G : Matrix Y Y₁ (ZMod 2)} {G' : Matrix Y₁ Y₂ (ZMod 2)}
    (hG : IsIdemCompatible t t₁ G) (hG' : IsIdemCompatible t₁ t₂ G')
    (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e₁ q) = 0)
    (hblock : ∀ p q, F (e p) (e₁ q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (hout' : ∀ x, x ∉ Set.range e₁ → ∀ q, F' x (e₂ q) = 0)
    (hblock' : ∀ p q, F' (e₁ p) (e₂ q) = if p.1.1 = q.1.1 then G' p.1.2 q.1.2 else 0)
    (σ : Y ≃ Y₁) (σ' : Y₁ ≃ Y₂) (one : ∀ y, G y (σ y) = 1) (one' : ∀ m, G' m (σ' m) = 1)
    {r : Y → Y → Prop} (hr : ∀ y z, y ≠ z → G y (σ z) ≠ 0 → r y z)
    (hr' : ∀ y z, y ≠ z → G' (σ y) (σ' (σ z)) ≠ 0 → r y z)
    (acyclic : ∀ y, ¬ Relation.TransGen r y y) : HasStepMap e e₂ d d₂ dA := by
  obtain ⟨dR₂, hR₂, hq₂⟩ := hsplit
  refine ⟨hd, hd₂, fun dR hR hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := actsOnSecond_mul (e := e) (e' := e₁) (e'' := e₂) he₁ hG hG' hout hblock
    hout' hblock'
  obtain ⟨hone, hacyc⟩ := mul_triangular σ σ' one one' hr hr' acyclic
  refine ⟨dR₂, F * F', G * G', hR₂, hq₂, h3, by rw [← Matrix.mul_assoc, hF, Matrix.mul_assoc,
    hF', ← Matrix.mul_assoc], h1, h2, fun hsq hsq₂ hcomm => ?_⟩
  exact isMatrixEquivalence_of_bijection hR hR₂ h3 hsq hsq₂ hcomm (σ.trans σ')
    (fun y => by simpa using hone y) fun y => by simpa using hacyc y

end FloerTheory.BorderedUniqueness
