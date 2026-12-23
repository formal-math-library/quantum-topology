/-
Relations between cobordisms of linked balls without framings.
-/
import Canon.FoamCategories.Ball.Cobordism

/-!
# Unframed cobordisms of linked balls

Without framings the clauses on framings say nothing.

## Main results

* `FoamCat.BallCobordism.framing_eq_empty`: there is no framing.
* `FoamCat.BallCobordism.equivalent_iff`, `FoamCat.BallCobordism.equivalent_rel_iff`,
  `FoamCat.BallCobordism.isComposite_iff`, `FurtherNotions.LinkedBalls.isCylinder_unframed_iff`: the
  relations between unframed cobordisms.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FoamCat.BallCobordism

variable {X Y Z : BallLink}

/-- An unframed cobordism has no framing. -/
@[simp]
theorem framing_eq_empty (f : BallCobordism X Y) : f.framing = ∅ := f.isFraming'.2.2

/-- The ends of an unframed cobordism have no framing. -/
@[simp]
theorem outer_eq_empty (f : BallCobordism X Y) : f.outer = ∅ := f.isFraming'.2.1

/-- Equivalence of unframed cobordisms. -/
theorem equivalent_iff {f g : BallCobordism X Y} : f.Equivalent g ↔
    ∃ ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space, IsIsotopyFixing ((𝓡∂ 4).boundary Y.space) ψ ∧
      (∀ x ∈ (𝓡∂ 4).boundary X.space, ψ 1 (f.embedding x) = g.embedding x) ∧
      ψ 1 '' f.surface.carrier = g.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
        f.surface.frames = g.surface.frames := by
  simp [Equivalent]

/-- Isotopy of unframed cobordisms relative to both boundary spheres. -/
theorem equivalent_rel_iff {f g : BallCobordism X Y} : f.Equivalent g true ↔
    ∃ ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space,
      IsIsotopyFixing ((𝓡∂ 4).boundary Y.space ∪ f.embedding '' (𝓡∂ 4).boundary X.space) ψ ∧
      (∀ x ∈ (𝓡∂ 4).boundary X.space, f.embedding x = g.embedding x) ∧
      ψ 1 '' f.surface.carrier = g.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
        f.surface.frames = g.surface.frames := by
  refine exists_congr fun ψ => ⟨fun ⟨⟨hs, h0, ho⟩, hi, he, hc, hf, _⟩ =>
    ⟨⟨hs, h0, fun t y hy => ?_⟩, fun x hx => (hi rfl 1 x hx).symm.trans (he x hx), hc, hf⟩,
    fun ⟨⟨hs, h0, hb⟩, he, hc, hf⟩ => ?_⟩
  · exact hy.elim (ho t y) fun ⟨x, hx, e⟩ => e ▸ hi rfl t x hx
  · have hi : ∀ t, ∀ x ∈ (𝓡∂ 4).boundary X.space, ψ t (f.embedding x) = f.embedding x :=
      fun t _ hx => hb t _ (Or.inr (Set.mem_image_of_mem _ hx))
    exact ⟨⟨hs, h0, fun t y hy => hb t y (Or.inl hy)⟩, fun _ => hi,
      fun x hx => (hi 1 x hx).trans (he x hx), hc, hf, by simp⟩

/-- Composites of unframed cobordisms. -/
theorem isComposite_iff {h : BallCobordism X Z} {f : BallCobordism X Y} {g : BallCobordism Y Z} :
    h.IsComposite f g ↔
    ∃ (U : Set Y.space) (V : Set Z.space) (φ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
      (χ : ℝ → Z.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.space),
      IsOpen U ∧ Set.range f.embedding ⊆ U ∧
      IsIsotopyFixing (U ∪ (𝓡∂ 4).boundary Y.space) φ ∧
      IsOpen V ∧ (𝓡∂ 4).boundary Z.space ⊆ V ∧
      IsIsotopyFixing (V ∪ g.embedding '' (𝓡∂ 4).boundary Y.space) χ ∧
      (∀ x, h.embedding x = g.embedding (f.embedding x)) ∧
      h.surface.carrier =
        χ 1 '' g.surface.carrier ∪ (fun y => g.embedding (φ 1 y)) '' f.surface.carrier ∧
      h.surface.frames =
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) ''
          g.surface.frames ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ 1 y))
            (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ 1 y)) '' f.surface.frames := by
  simp [IsComposite]

end FoamCat.BallCobordism

namespace FurtherNotions.LinkedBalls

open FoamCat

variable {X : BallLink}

/-- Unframed cylinders. -/
theorem isCylinder_unframed_iff {c : BallCobordism X X} : IsCylinder c ↔
    ∃ Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → X.space,
      let D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := Set.univ ×ˢ Set.Icc 0 1
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ D ∧ Set.InjOn Θ D ∧
      (∀ q ∈ D, Function.Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ D q)) ∧
      Θ '' D = (c.embedding '' (𝓡∂ 4).interior X.space)ᶜ ∧
      (Manifold.sphereOrientation 3).IsBoundary (fun p => Θ (p, 1)) X.orientation ∧
      (∀ p, Θ (p, 0) = c.embedding (Θ (p, 1))) ∧
      ∀ p, ∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (p, t) ∈ c.surface.carrier ↔ Θ (p, 1) ∈ X.link.carrier := by
  simp [IsCylinder]

end FurtherNotions.LinkedBalls

end
