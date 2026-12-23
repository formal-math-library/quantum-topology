/-
Every step between generic fields keeps the class.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.KeptSteps
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Reverse.Class

/-!
# Steps between generic fields keep the class

A step between generic fields is by a flow map, a family, or a birth of the fields or of their
opposites in a chart off a guard, and each of these keeps the class.

## Main results

* `HandleCalculus.Trisect.keepsClass_of_isFieldBirth`: a birth.
* `HandleCalculus.Trisect.keepsClass_of_isFieldStep`: one step.
-/

noncomputable section

open Set Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 4) M} {X Y : M → EuclideanSpace ℝ (Fin 4)}

/-- A birth off a guard keeps the class. -/
theorem keepsClass_of_isFieldBirth (hY : IsGenericField Y)
    (h : IsFieldBirth X Y) : KeepsClass o X Y := by
  obtain ⟨f, g, j, a, b, ψ, φ, N, c, T, r, k, hf, hg, hfX, hgY, hb, hj2, hN, hguard, hoff, hout,
    hread, h0, h1, h3, hcut, hneg, hk, hk1⟩ := h
  have hout' : ∀ x ∉ ψ.source, Y x = X x := fun x hx =>
    hout x fun h => hx (hb.core_subset_source (by norm_num) h)
  by_cases hj : j = 1
  · subst hj
    exact keepsClass_of_isBirth_one o hf hg hfX hgY hb hN hguard hoff hout hread (h1 rfl) hcut
      hneg (fun x hx => hk x (.inr hx)) (hk1 rfl)
  have hside : (j = 0 ∧ closure ψ.source ⊆ N.low) ∨ (j = 3 ∧ ∃ k, IsFlowCut X k ∧
      (∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2)) ∧
      closure ψ.source ⊆ {x | 0 < N.cut x ∧ 0 < k x}) := by
    rcases (show j = 0 ∨ j = 3 by have := hb.le; omega) with rfl | rfl
    exacts [.inl ⟨rfl, h0 rfl⟩, .inr ⟨rfl, h3 rfl⟩]
  exact keepsClass_of_isBirth_side o hf hg hfX hgY hb hout' hN hY hside hcut hneg hk

/-- **A step keeps the class.** -/
theorem keepsClass_of_isFieldStep (h : IsFieldStep X Y) : KeepsClass o X Y := by
  obtain ⟨hX, hY, ⟨ψ, hψ, rfl⟩ | ⟨W, hW, rfl, rfl⟩ | hb | hb⟩ := h
  · exact keepsClass_fieldImage o hX hψ
  · exact keepsClass_of_isFieldFamily o hW
  · exact keepsClass_of_isFieldBirth hY hb
  · exact keepsClass_of_neg hX hY
      (keepsClass_of_isFieldBirth (isGenericField_neg hY) hb)

end HandleCalculus.Trisect

end
