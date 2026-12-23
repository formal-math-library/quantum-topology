/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Topology.DiscCone

/-!
# Proper discs in handlebodies

A circle on the boundary surface of a handlebody which is null-homotopic in the handlebody is the
rim of an embedded disc meeting that surface only there: the handlebody is placed as a side of a
splitting of the three-sphere, where this is Dehn's lemma with a push off the surface.

## Main result

* `FloerTheory.BorderedUniqueness.exists_properDisc`: the disc.
-/

noncomputable section

open Set Metric Topology

namespace FloerTheory.BorderedUniqueness

/-- **A null-homotopic circle on the surface of a handlebody bounds a proper disc.** -/
theorem exists_properDisc {X : Type*} [TopologicalSpace X] [T2Space X] {T S : Set X} {g : ℕ}
    (Φ : T ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ x : T, (x : X) ∈ S ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {γ : C(Circle, T)} (hγ : IsEmbedding γ) (hγS : ∀ u, (γ u : X) ∈ S)
    (hnull : γ.Nullhomotopic) :
    ∃ F : closedBall (0 : ℂ) 1 → X, IsEmbedding F ∧ range F ⊆ T ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ S ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨V₁, V₂, hV⟩ := Manifold3.exists_isHeegaardSplitting_sphere g
  obtain ⟨e, he⟩ := hV.exists_homeomorph_fst
  let ψ : T ≃ₜ V₁ := Φ.trans e.symm
  have hψ : ∀ x : T, (ψ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ V₂ ↔ (x : X) ∈ S :=
    fun x => by rw [he, hΦ, show e (ψ x) = Φ x from e.apply_symm_apply _]
  obtain ⟨f, hf⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hnull
  obtain ⟨G, hG, hG₁, hGz, hGγ⟩ := Bridge.exists_attachingDisc hV
    (γ := fun u => (ψ (γ u) : _)) (f := fun z => (ψ (f z) : _))
    (IsEmbedding.subtypeVal.comp (ψ.isEmbedding.comp hγ))
    (range_subset_iff.2 fun u => ⟨(ψ (γ u)).2, (hψ _).2 (hγS u)⟩)
    (continuous_subtype_val.comp (ψ.continuous.comp f.continuous))
    (range_subset_iff.2 fun z => (ψ (f z)).2)
    (fun z u h => by rw [show z = Circle.toClosedBall u from Subtype.ext h, hf u])
  let F₀ : closedBall (0 : ℂ) 1 → T := fun z => ψ.symm ⟨G z, hG₁ (mem_range_self z)⟩
  have hF₀ : ∀ z, (ψ (F₀ z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = G z := fun z => by
    simp [F₀]
  refine ⟨fun z => F₀ z, IsEmbedding.subtypeVal.comp
      (ψ.symm.isEmbedding.comp (hG.codRestrict _ fun z => hG₁ (mem_range_self z))),
    range_subset_iff.2 fun z => (F₀ z).2,
    fun z => by rw [← hψ, hF₀, hGz], fun z u h => ?_⟩
  exact congrArg Subtype.val (ψ.injective (Subtype.ext ((hF₀ z).trans (hGγ z u h))))

end FloerTheory.BorderedUniqueness

end
