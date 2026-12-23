/-
Lemmas of `Exact`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled

/-!
# Exact placements

The lemmas of `FloerTheory.BorderedSides.Exact` that the proofs of the Floer groups use.

## Main results

* `FloerTheory.BorderedSides.ExtendsKilled'`
* `FloerTheory.BorderedSides.ExtendsKilled'.comp`
-/

open Set Filter Topology FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

/-- Every local cocycle on `X` with potentials on the sets `A` is, after a change by a potential,
the pullback of one on `S` by the map `f` of `X` into `S`. -/
def ExtendsKilled' {X Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (S : Set Y) (A : κ → Set X) : Prop :=
  ∃ hf : ∀ x, f x ∈ S,
    ∀ (G : Type) [Group G] (φ : X → X → G), IsLocalCocycle φ → (∀ j, Killed φ (A j)) →
      ∃ (ψ : S → S → G) (u : X → G), IsLocalCocycle ψ ∧
        ∀ x, ∀ᶠ y in 𝓝 x, ψ ⟨f x, hf x⟩ ⟨f y, hf y⟩ = (u x)⁻¹ * φ x y * u y

/-- A homeomorphism carries extensions along. -/
theorem ExtendsKilled'.comp {X Y Y' κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] {f : X → Y} {S : Set Y} {A : κ → Set X} (h : ExtendsKilled' f S A)
    (G : Y ≃ₜ Y') : ExtendsKilled' (G ∘ f) (G '' S) A := by
  obtain ⟨hf, hext⟩ := h
  refine ⟨fun x => mem_image_of_mem G (hf x), fun Γ _ φ hφ hA => ?_⟩
  obtain ⟨ψ, u, hψ, hu⟩ := hext Γ φ hφ hA
  set r : G '' S ≃ₜ S := (G.image S).symm
  refine ⟨fun a b => ψ (r a) (r b), u, ⟨fun a => hψ.self _, fun a => ?_⟩,
    fun x => (hu x).mono fun y hy => ?_⟩
  · filter_upwards [(r.continuous.tendsto a).eventually (hψ.trans (r a))] with b hb
    exact (r.continuous.tendsto b).eventually hb
  · have hr : ∀ z, r ⟨(G ∘ f) z, mem_image_of_mem G (hf z)⟩ = ⟨f z, hf z⟩ := fun z =>
      (G.image S).symm_apply_eq.2 rfl
    simpa only [hr] using hy

end FloerTheory.BorderedSides

end
