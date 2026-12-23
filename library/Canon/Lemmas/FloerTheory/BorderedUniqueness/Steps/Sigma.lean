/-
Translates and births given on the parts of finitely many idempotents.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Relation

/-!
# Partners by parts

A translate and a birth are given on parts of the generators with different idempotents, as on the
capped pieces of a glued diagram.  Matrices that join only equal idempotents then have partners
and pairs on all generators, with ones there and no cycle when this is so on each part.

## Main results

* `FloerTheory.BorderedUniqueness.exists_partners_of_parts`: the numberings.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open Function Relation

/-- A relation that keeps the part has no cycle when it has none on each part. -/
theorem not_transGen_parts {ι : Type*} {α : ι → Type*} {r : (Σ i, α i) → (Σ i, α i) → Prop}
    {r' : ∀ i, α i → α i → Prop}
    (h : ∀ p q, r p q → ∃ e : p.1 = q.1, r' q.1 (e ▸ p.2) q.2)
    (hr : ∀ i a, ¬ TransGen (r' i) a a) (p : Σ i, α i) : ¬ TransGen r p p := by
  suffices key : ∀ p q, TransGen r p q → ∃ e : p.1 = q.1, TransGen (r' q.1) (e ▸ p.2) q.2 by
    intro hp
    obtain ⟨e, he⟩ := key p p hp
    exact hr _ _ he
  intro p q hpq
  induction hpq with
  | single hq =>
    obtain ⟨e, he⟩ := h _ _ hq
    exact ⟨e, .single he⟩
  | @tail b c _ hbc ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := h _ _ hbc
    obtain ⟨i, u⟩ := b
    obtain ⟨j, v⟩ := c
    obtain rfl : i = j := e'
    exact ⟨e, he.tail he'⟩

variable {Y Y₁ Y₂ : Type*} {ι : Type*} {C C₁ C₂ E : ι → Type*} {t : Y → ZMod 2}
  {t₁ : Y₁ → ZMod 2} {t₂ : Y₂ → ZMod 2} {G : Matrix Y Y₁ (ZMod 2)} {G' : Matrix Y₁ Y₂ (ZMod 2)}
  {dR : Matrix Y₂ Y₂ (ZMod 2)}

/-- **Partners of a translate and a birth from parts.** -/
theorem exists_partners_of_parts (f : (Σ i, C i) ≃ Y) (f₁ : (Σ i, C₁ i) ≃ Y₁)
    (f₂ : (Σ i, C₂ i) ≃ Y₂) {z : ι → ZMod 2} (hz : Injective z) (hf : ∀ p, t (f p) = z p.1)
    (hf₁ : ∀ p, t₁ (f₁ p) = z p.1) (hf₂ : ∀ p, t₂ (f₂ p) = z p.1)
    (hG : IsIdemCompatible t t₁ G) (hG' : IsIdemCompatible t₁ t₂ G')
    (hR : IsIdemCompatible t₂ t₂ dR) (σ : ∀ i, C i ≃ C₁ i)
    (σ' : ∀ i, C₁ i ⊕ (E i ⊕ E i) ≃ C₂ i) (one : ∀ i x, G (f ⟨i, x⟩) (f₁ ⟨i, σ i x⟩) ≠ 0)
    (acyclic : ∀ i x, ¬ TransGen (fun a b => a ≠ b ∧ G (f ⟨i, a⟩) (f₁ ⟨i, σ i b⟩) ≠ 0) x x)
    (one' : ∀ i m, G' (f₁ ⟨i, m⟩) (f₂ ⟨i, σ' i (.inl m)⟩) ≠ 0)
    (born : ∀ i m, dR (f₂ ⟨i, σ' i (.inr (.inl m))⟩) (f₂ ⟨i, σ' i (.inr (.inr m))⟩) ≠ 0)
    (acyclic' : ∀ i (p : C₁ i ⊕ E i), ¬ TransGen (fun a b => a ≠ b ∧
      Sum.elim (fun m => G' (f₁ ⟨i, m⟩)) (fun m => dR (f₂ ⟨i, σ' i (.inr (.inl m))⟩)) a
        (f₂ ⟨i, σ' i (Sum.map id Sum.inr b)⟩) ≠ 0) p p) :
    ∃ (τ : Y ≃ Y₁) (τ' : Y₁ ⊕ ((Σ i, E i) ⊕ Σ i, E i) ≃ Y₂),
      (∀ y, G y (τ y) ≠ 0) ∧ (∀ y, ¬ TransGen (fun a b => a ≠ b ∧ G a (τ b) ≠ 0) y y) ∧
      (∀ m, G' m (τ' (.inl m)) ≠ 0) ∧
      (∀ m, dR (τ' (.inr (.inl m))) (τ' (.inr (.inr m))) ≠ 0) ∧
      ∀ p : Y₁ ⊕ Σ i, E i, ¬ TransGen (fun p q => p ≠ q ∧
        Sum.elim G' (fun m => dR (τ' (.inr (.inl m)))) p (τ' (Sum.map id Sum.inr q)) ≠ 0) p p := by
  let τ : Y ≃ Y₁ := f.symm.trans ((Equiv.sigmaCongrRight σ).trans f₁)
  let τ' : Y₁ ⊕ ((Σ i, E i) ⊕ Σ i, E i) ≃ Y₂ :=
    (Equiv.sumCongr f₁.symm (Equiv.sigmaSumDistrib E E).symm).trans
      ((Equiv.sigmaSumDistrib C₁ fun i => E i ⊕ E i).symm.trans
        ((Equiv.sigmaCongrRight σ').trans f₂))
  refine ⟨τ, τ', fun y => ?_, fun y hy => ?_, fun m => ?_, fun m => ?_, fun p hp => ?_⟩
  · obtain ⟨⟨i, x⟩, rfl⟩ := f.surjective y
    simpa [τ] using one i x
  · refine not_transGen_parts (r := fun a b => a ≠ b ∧ G (f a) (τ (f b)) ≠ 0) ?_ acyclic
      (f.symm y) (TransGen.lift f.symm (fun a b h => ⟨fun e => h.1 (f.symm.injective e), ?_⟩)
        _ _ hy)
    · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hne, h⟩
      obtain rfl : i = j := hz (by
        by_contra hij
        exact h (hG _ _ (by rw [hf]; simpa [τ, hf₁] using hij)))
      exact ⟨rfl, fun e => hne (congrArg _ e), by simpa [τ] using h⟩
    · simpa [Function.onFun] using h.2
  · obtain ⟨⟨i, x⟩, rfl⟩ := f₁.surjective m
    simpa [τ', Sigma.map] using one' i x
  · obtain ⟨i, x⟩ := m
    simpa [τ', Sigma.map] using born i x
  · let g : (Σ i, C₁ i ⊕ E i) ≃ Y₁ ⊕ Σ i, E i :=
      (Equiv.sigmaSumDistrib C₁ E).trans (Equiv.sumCongr f₁ (Equiv.refl _))
    have hrow : ∀ i (a : C₁ i ⊕ E i) w,
        Sum.elim G' (fun m => dR (τ' (.inr (.inl m)))) (g ⟨i, a⟩) w ≠ 0 → t₂ w = z i := by
      intro i a w h
      by_contra hne
      rcases a with a | a
      · exact h (hG' _ _ (by simpa [g, hf₁] using Ne.symm hne))
      · exact h (hR _ _ (by simpa [g, τ', hf₂, Sigma.map] using Ne.symm hne))
    have hcol : ∀ i (b : C₁ i ⊕ E i),
        τ' (Sum.map id Sum.inr (g ⟨i, b⟩)) = f₂ ⟨i, σ' i (Sum.map id Sum.inr b)⟩ := fun i b => by
      rcases b with b | b <;> simp [g, τ', Sigma.map]
    refine not_transGen_parts (r := fun a b => a ≠ b ∧ Sum.elim G'
      (fun m => dR (τ' (.inr (.inl m)))) (g a) (τ' (Sum.map id Sum.inr (g b))) ≠ 0) ?_ acyclic'
      (g.symm p) (TransGen.lift g.symm (fun a b h => ⟨fun e => h.1 (g.symm.injective e), ?_⟩)
        _ _ hp)
    · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hne, h⟩
      rw [hcol] at h
      obtain rfl : i = j := hz ((hrow i a _ h).symm.trans (hf₂ _))
      refine ⟨rfl, fun e => hne (congrArg _ e), ?_⟩
      rcases a with a | a <;> exact h
    · simpa [Function.onFun] using h.2

end FloerTheory.BorderedUniqueness
