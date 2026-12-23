/-
Codes with the circles numbered another way.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology

/-!
# Renumbered circles

Numbering the α-circles and the β-circles of a code another way keeps the loop code, the
generators with their idempotents and the structure.

## Main results

* `FloerTheory.BorderedUniqueness.isLoopCode_relabel`: the loop code.
* `FloerTheory.BorderedUniqueness.exists_relabel`: the generators and the structure.
-/

open BorderedFloer BorderedFloer.CodeGluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g g' : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  (π : Fin g ≃ Fin g') (τ : Fin (g + 1) ≃ Fin (g' + 1))

/-- Renumbering the α-circles keeps the loop code. -/
theorem isLoopCode_relabel (h : IsLoopCode p₀ edge low P) :
    IsLoopCode p₀ edge (Sum.map π id ∘ low) P where
  edge_edge := h.edge_edge
  edge_ne := h.edge_ne
  isAlphaEnd_edge := h.isAlphaEnd_edge
  alphaLabel_edge d hd := by
    have he : ∀ e, alphaLabel p₀ (Sum.map π id ∘ low) e = Sum.map π id (alphaLabel p₀ low e) :=
      fun e => by simp only [alphaLabel, Function.comp_apply]; split_ifs <;> rfl
    rw [he, he, h.alphaLabel_edge d hd]
  faceNext_mem := h.faceNext_mem
  base_mem := h.base_mem
  hasSmallFaces := h.hasSmallFaces

/-- The idempotent does not see the numbering. -/
theorem generatorIdem_relabel (x : Finset (Fin m)) :
    generatorIdem (Sum.map π id ∘ low) x = generatorIdem low x := by
  have h : ∀ p, (Sum.map π id ∘ low) p = Sum.inr (0 : Fin 2) ↔ low p = Sum.inr 0 := fun p => by
    simp only [Function.comp_apply]
    cases low p <;> simp
  simp only [generatorIdem, h]

/-- Nor do the generators. -/
theorem isBorderedGenerator_relabel (x : Finset (Fin m)) :
    IsBorderedGenerator p₀ (Sum.map π id ∘ low) (τ ∘ up) x ↔
      IsBorderedGenerator p₀ low up x := by
  have hs : ∀ p, (∃ s, (Sum.map π id ∘ low) p = Sum.inr s) ↔ ∃ s, low p = Sum.inr s := fun p => by
    simp only [Function.comp_apply]
    cases low p <;> simp
  have hi : ∀ p i, (Sum.map π id ∘ low) p = Sum.inl (π i) ↔ low p = Sum.inl i := fun p i => by
    simp only [Function.comp_apply]
    cases low p <;> simp
  unfold IsBorderedGenerator
  refine and_congr Iff.rfl
    (and_congr (τ.forall_congr_right.symm.trans (forall_congr' fun j => ?_))
      (and_congr (π.forall_congr_right.symm.trans (forall_congr' fun i => ?_)) ?_))
  · exact Eq.congr_left (congrArg Finset.card
      (Finset.filter_congr fun p _ => τ.injective.eq_iff))
  · exact Eq.congr_left (congrArg Finset.card (Finset.filter_congr fun p _ => hi p i))
  · exact Eq.congr_left (congrArg Finset.card (Finset.filter_congr fun p _ => hs p))

/-- **The structure of the renumbered code.** -/
theorem exists_relabel {N : TypeD (BorderedGenerators p₀ low up)}
    (hi : ∀ x, N.idem x = generatorIdem low x.1) (hδ : N.δ = typeDMatrix p₀ edge low up P) :
    ∃ (X : TypeD (BorderedGenerators p₀ (Sum.map π id ∘ low) (τ ∘ up)))
      (φ : BorderedGenerators p₀ low up ≃
        BorderedGenerators p₀ (Sum.map π id ∘ low) (τ ∘ up)),
      (∀ x, X.idem x = generatorIdem (Sum.map π id ∘ low) x.1) ∧
        X.δ = typeDMatrix p₀ edge (Sum.map π id ∘ low) (τ ∘ up) P ∧
        (∀ x, (φ x).1 = x.1) ∧ (∀ x, X.idem (φ x) = N.idem x) ∧
        ∀ x y, X.δ (φ x) (φ y) = N.δ x y := by
  let φ : BorderedGenerators p₀ low up ≃
      BorderedGenerators p₀ (Sum.map π id ∘ low) (τ ∘ up) :=
    Equiv.subtypeEquivRight fun x => (isBorderedGenerator_relabel π τ x).symm
  have hM : ∀ x y, typeDMatrix p₀ edge (Sum.map π id ∘ low) (τ ∘ up) P x y =
      N.δ (φ.symm x) (φ.symm y) := fun x y => by
    rw [hδ]
    simp only [typeDMatrix, generatorIdem_relabel]
    rfl
  refine ⟨⟨fun x => N.idem (φ.symm x), N.δ.submatrix φ.symm φ.symm,
      fun x y => N.idem_mul_δ_mul_idem _ _, by
        rw [Matrix.submatrix_mul_equiv, N.δ_mul_δ, Matrix.submatrix_zero]
        rfl⟩, φ, fun x => ?_, Matrix.ext fun x y => (hM x y).symm, fun _ => rfl, fun _ => rfl,
    fun x y => rfl⟩
  exact (hi _).trans (generatorIdem_relabel π x.1).symm

end FloerTheory.BorderedUniqueness

end
