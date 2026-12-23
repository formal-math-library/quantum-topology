/-
Composites of edges as maps of lists of edges, read in the order of the list.
-/
import Canon.FloerAnalysis.Naturality.System

/-!
# Paths of edges

A composite along a path of edges is what repeated composition gives that starts from the
identity of the first vertex and follows with the map of one edge at a time, and conversely.

## Main results

* `FloerTheory.NaturalitySystem.isMoveComposite_iff_reflTransGen`: the composites edge by edge.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalitySystem

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- One edge after a map out of `n₀`: the vertex and the map become the far end of the edge and
the composite with the map of the edge. -/
def EdgeStep {n₀ : FloerVertex X f s}
    (a b : Σ n : FloerVertex X f s, n₀.floerGroup ≃ₗ[(ZMod 2)[X]] n.floerGroup) : Prop :=
  ∃ (μ : ElementaryMove a.1 b.1) (e : a.1.floerGroup ≃ₗ[(ZMod 2)[X]] b.1.floerGroup),
    μ.IsMap e.toLinearMap ∧ b.2 = a.2.trans e

/-- A composite followed by edges is a composite. -/
theorem reflTransGen_edgeStep_trans {n₀ n n' : FloerVertex X f s}
    (a : n₀.floerGroup ≃ₗ[(ZMod 2)[X]] n.floerGroup)
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} (h : IsMoveComposite n n' m) :
    Relation.ReflTransGen EdgeStep (⟨n, a⟩ : Σ k : FloerVertex X f s,
      n₀.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup) ⟨n', a.trans m⟩ := by
  induction h generalizing n₀ with
  | refl n => rw [LinearEquiv.trans_refl]
  | move μ m hm => exact .single ⟨μ, m, hm, rfl⟩
  | @trans n n' n'' m m' _ _ ih ih' =>
    rw [← LinearEquiv.trans_assoc]
    exact (ih a).trans (ih' (a.trans m))

/-- **The composites along paths are the maps `F(eₖ) ∘ ⋯ ∘ F(e₁)`**, formed edge by edge from
the identity of the first vertex. -/
theorem isMoveComposite_iff_reflTransGen {n₀ n : FloerVertex X f s}
    (m : n₀.floerGroup ≃ₗ[(ZMod 2)[X]] n.floerGroup) :
    IsMoveComposite n₀ n m ↔ Relation.ReflTransGen EdgeStep
      (⟨n₀, LinearEquiv.refl _ _⟩ : Σ k : FloerVertex X f s,
        n₀.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup) ⟨n, m⟩ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := reflTransGen_edgeStep_trans (LinearEquiv.refl _ n₀.floerGroup) h
    rwa [LinearEquiv.refl_trans] at this
  · suffices ∀ p : Σ k : FloerVertex X f s, n₀.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup,
        Relation.ReflTransGen EdgeStep ⟨n₀, LinearEquiv.refl _ _⟩ p → IsMoveComposite n₀ p.1 p.2
      from this ⟨n, m⟩ h
    intro p hp
    induction hp with
    | refl => exact .refl n₀
    | tail _ hs ih =>
      obtain ⟨μ, e, he, hb⟩ := hs
      rw [hb]
      exact ih.trans (.move μ e he)

end FloerTheory.NaturalitySystem

end
