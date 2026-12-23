/-
The next filling of the exterior of a solid torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach

/-!
# Refillings

A solid torus in a 3-manifold `Y` is cut out and glued back by a turn of order three of its
boundary.  So three refillings one after the other give `Y` back, and three such manifolds make up a
triangle of surgeries.

## Main definitions

* `FurtherProofs.InstantonKnot.IsRefilling`: the next filling.

## Main results

* `FurtherProofs.InstantonKnot.IsRefilling.third`: two refillings give the third one.
* `FurtherProofs.InstantonKnot.IsRefilling.between`: refillings along one solid torus with
  neighbouring parallels.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y Y' Y'' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [TopologicalSpace Y''] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'']

/-- By the partial map `ψ` the manifold `Y'` is `Y` with the solid torus `τ` cut out and glued back
by the turn, as the solid torus `τ'`. -/
structure IsRefilling (τ : Circle × ℂ → Y) (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞)
    (τ' : Circle × ℂ → Y') : Prop where
  left : IsTube τ
  right : IsTube τ'
  source_eq : ψ.source = (range fun a => τ (a, 0))ᶜ
  target_eq : ψ.target = (range fun a => τ' (a, 0))ᶜ
  apply_tube (q : Circle × ℂ) : q.2 ≠ 0 → ψ (τ q) = τ' (turn q)

variable {τ : Circle × ℂ → Y} {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}
  {τ'' : Circle × ℂ → Y''}

namespace IsRefilling

section

variable (h : IsRefilling τ ψ τ')
include h

theorem tube_mem_source_iff {q : Circle × ℂ} : τ q ∈ ψ.source ↔ q.2 ≠ 0 := by
  rw [h.source_eq, mem_compl_iff, not_iff_not]
  exact ⟨fun ⟨a, ha⟩ => (congrArg Prod.snd (h.left.injective ha)).symm, fun hq => ⟨q.1, by
    rw [← hq]⟩⟩

theorem tube_mem_target_iff {q : Circle × ℂ} : τ' q ∈ ψ.target ↔ q.2 ≠ 0 := by
  rw [h.target_eq, mem_compl_iff, not_iff_not]
  exact ⟨fun ⟨a, ha⟩ => (congrArg Prod.snd (h.right.injective ha)).symm, fun hq => ⟨q.1, by
    rw [← hq]⟩⟩

/-- A point of the new manifold is in the new tube, or it comes from a point off the old one. -/
theorem exists_tube_or_apply (y' : Y') :
    (∃ q, τ' q = y') ∨ ∃ y ∈ ψ.source, y ∉ range τ ∧ ψ y = y' := by
  by_cases h1 : y' ∈ range τ'
  · exact Or.inl h1
  · have h2 : y' ∈ ψ.target := h.target_eq ▸ fun ⟨a, ha⟩ => h1 ⟨_, ha⟩
    have h3 := ψ.map_target h2
    refine Or.inr ⟨ψ.symm y', h3, fun ⟨q, hq⟩ => h1 ⟨turn q, ?_⟩, ψ.right_inv h2⟩
    rw [← h.apply_tube q (h.tube_mem_source_iff.1 (hq ▸ h3)), hq]
    exact ψ.right_inv h2

theorem symm_apply_tube {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    ψ.symm (τ' (turn q)) = τ q := by
  rw [← h.apply_tube q hq]
  exact ψ.left_inv (h.tube_mem_source_iff.2 hq)

end

/-- **Two refillings one after the other give the third one.** -/
theorem third {ψ' : PartialDiffeomorph (𝓡 3) (𝓡 3) Y' Y'' ∞} (h : IsRefilling τ ψ τ')
    (h' : IsRefilling τ' ψ' τ'') : IsRefilling τ'' (ψ.trans ψ').symm τ where
  left := h'.right
  right := h.left
  source_eq := by
    refine Eq.trans ?_ h'.target_eq
    refine inter_eq_left.2 fun y hy => ?_
    exact h.target_eq.trans h'.source_eq.symm ▸ ψ'.map_target hy
  target_eq := by
    refine Eq.trans ?_ h.source_eq
    refine inter_eq_left.2 fun y hy => ?_
    exact h'.source_eq.trans h.target_eq.symm ▸ ψ.map_source hy
  apply_tube q hq := by
    have h1 := turn_snd_ne_zero_iff.2 hq
    show ψ.symm (ψ'.symm (τ'' q)) = τ (turn q)
    conv_lhs => rw [← turn_turn_turn hq]
    rw [h'.symm_apply_tube (turn_snd_ne_zero_iff.2 h1), h.symm_apply_tube h1]

/-- **Two refillings along one solid torus with neighbouring parallels give the one between
them.** -/
theorem between {ψ' : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y'' ∞} (h : IsRefilling τ ψ τ')
    (h' : IsRefilling (τ ∘ spin) ψ' τ'') :
    IsRefilling τ' (ψ.symm.trans ψ') (τ'' ∘ cross.symm) := by
  have h0 : ψ'.source = ψ.source := by
    rw [h'.source_eq, h.source_eq]
    exact congrArg (fun f : Circle → Y => (range f)ᶜ) (funext fun a =>
      congrArg τ (Prod.ext rfl (mul_zero _)))
  have h1 (a : Circle) : cross.symm (a, (0 : ℂ)) = (a⁻¹, 0) :=
    Prod.ext rfl ((congrArg _ (mul_zero _)).trans (map_zero _))
  refine ⟨h.right, h'.right.comp _, ?_, ?_, fun q hq => ?_⟩
  · refine Eq.trans ?_ h.target_eq
    refine inter_eq_left.2 fun y hy => ?_
    exact h0 ▸ ψ.map_target hy
  · refine Eq.trans ?_ (h'.target_eq.trans ?_)
    · refine inter_eq_left.2 fun y hy => ?_
      show ψ'.symm y ∈ ψ.source
      exact h0 ▸ ψ'.map_target hy
    · simp only [Function.comp_apply, h1]
      exact congrArg compl ((Equiv.inv Circle).surjective.range_comp fun a => τ'' (a, 0)).symm
  · have h2 := turn_snd_ne_zero_iff.2 hq
    have h3 := turn_snd_ne_zero_iff.2 h2
    obtain ⟨p, hp⟩ : ∃ p, spin p = turn (turn q) := spin.surjective _
    have h4 : p.2 ≠ 0 := fun h => h3 (by rw [← hp]; exact (congrArg _ h).trans (mul_zero _))
    show ψ' (ψ.symm (τ' q)) = τ'' (cross.symm (turn q))
    have h5 : cross (turn p) = turn q := by rw [cross_turn h4, hp, turn_turn_turn h2]
    conv_lhs => rw [← turn_turn_turn hq, h.symm_apply_tube h3, ← hp]
    rw [← h5, cross.symm_apply_apply]
    exact h'.apply_tube p h4

end IsRefilling

end FurtherProofs.InstantonKnot
