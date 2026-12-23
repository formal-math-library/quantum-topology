/-
Homeomorphisms of the sphere that agree on the frontier of a component.
-/
import Canon.Lemmas.Kleinian.Deformation.Representation
import Canon.Lemmas.Kleinian.Skinning.Plane
import Canon.Lemmas.MeasurableRiemannMapping.Closure

/-!
# The sides of a component are kept

Two homeomorphisms of the sphere that agree on the frontier of a component and at one point of
its exterior send the component to the same set, which is what makes skinning a map of classes.

## Main results

* `Kleinian.Skinning.image_eq_image_of_eqOn_frontier`: the sides are kept.
-/

open MeasureTheory Set Topology Function
open Hyperbolic Kleinian.Deformation MeasurableRiemann
open scoped MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Skinning

variable {k d : ℝ} {μ ν : ℂ → ℂ}

/-- **The sides are kept.**  Two homeomorphisms that agree on the frontier of a connected open
set with connected exterior, and at a point of that exterior, send the set to the same image. -/
theorem image_eq_image_of_eqOn_frontier {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X}
    {W : Set X} (hW : IsOpen W) (hWc : IsPreconnected W) (hext : IsPreconnected (closure W)ᶜ)
    (heq : EqOn f g (frontier W)) {x : X} (hx : x ∈ (closure W)ᶜ) (hfx : f x = g x) :
    f '' W = g '' W := by
  suffices key : ∀ f g : X ≃ₜ X, EqOn f g (frontier W) → f x = g x → g '' W ⊆ f '' W from
    (key g f heq.symm hfx.symm).antisymm (key f g heq hfx)
  intro f g heq hfx
  -- the image under `g` of each side lies in one side of `f`
  have hsplit : ∀ {A : Set X}, IsPreconnected A → Disjoint A (frontier W) →
      g '' A ⊆ f '' W ∨ g '' A ⊆ f '' (closure W)ᶜ := by
    intro A hA hd
    refine (hA.image _ g.continuous.continuousOn).subset_or_subset (f.isOpenMap _ hW)
      (f.isOpenMap _ isClosed_closure.isOpen_compl)
      (Set.disjoint_image_of_injective f.injective
        (disjoint_compl_right.mono_left subset_closure)) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := f.surjective (g a)
    by_cases hbW : b ∈ W
    · exact Or.inl ⟨b, hbW, hb⟩
    refine Or.inr ⟨b, fun hbc => ?_, hb⟩
    have hbf : b ∈ frontier W := ⟨hbc, by rwa [hW.interior_eq]⟩
    have hab : a = b := g.injective (by rw [← hb, heq hbf])
    exact Set.disjoint_left.1 hd ha (hab ▸ hbf)
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  refine (hsplit hWc ?_).resolve_right fun hWsub => ?_
  · exact Set.disjoint_left.2 fun a ha haf => haf.2 (by rwa [hW.interior_eq])
  · have hext' : g '' (closure W)ᶜ ⊆ f '' (closure W)ᶜ :=
      (hsplit hext (Set.disjoint_left.2 fun a ha haf => ha haf.1)).resolve_left fun h => by
        obtain ⟨b, hb, hbx⟩ := h ⟨x, hx, rfl⟩
        exact hx (subset_closure (f.injective (hbx.trans hfx.symm) ▸ hb))
    obtain ⟨a, ha⟩ := hne
    -- `f` of a point of `W` would have no preimage under `g`
    obtain ⟨c, hc⟩ := g.surjective (f a)
    by_cases hcW : c ∈ W
    · obtain ⟨e, he, hec⟩ := hWsub ⟨c, hcW, rfl⟩
      exact he (subset_closure (f.injective (hec.trans hc) ▸ ha))
    by_cases hcc : c ∈ closure W
    · have hcf : c ∈ frontier W := ⟨hcc, by rwa [hW.interior_eq]⟩
      exact hcW (f.injective ((heq hcf).trans hc) ▸ ha)
    · obtain ⟨e, he, hec⟩ := hext' ⟨c, hcc, rfl⟩
      exact he (subset_closure (f.injective (hec.trans hc) ▸ ha))

end Kleinian.Skinning
