/-
Lemmas only: renumbered stacks of layers, and the orientation of open parts of the sphere.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.LayerStack
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface

/-!
# Adapters for the discs of a twisted pair

The lines of a stack may be renumbered, and an open nonempty part of the three-sphere, where the
lifted exterior of a closed tangle lives, is orientable.

## Main results

* `FloerLinks.GrigsbyNi.IsLayerStack.reindex`
* `FloerLinks.GrigsbyNi.isOrientableManifold_opens_sphere`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- The lines of a stack may be renumbered. -/
theorem IsLayerStack.reindex {ι κ : Type*} {γ : ι → ℝ → ℂ × ℝ} {τ : ℕ → ℝ}
    {D : ℕ → ℂ → ℂ × ℝ} {N : ℕ} (h : IsLayerStack γ τ D N) (e : κ ≃ ι) :
    IsLayerStack (fun i => γ (e i)) τ D N where
  lt := h.lt
  disc := h.disc
  disjoint := h.disjoint
  contDiff i := h.contDiff (e i)
  deriv_ne_zero i := h.deriv_ne_zero (e i)
  mapsTo i := h.mapsTo (e i)
  injective := h.injective.comp (e.prodCongr (Equiv.refl ℝ)).injective
  crossing i := h.crossing (e i)
  square j hj i := by
    obtain ⟨F, hF⟩ := h.square j hj (e i)
    exact ⟨F, hF.contDiff, hF.deriv_ne_zero, hF.injOn, hF.start, hF.finish, hF.interior,
      fun s hs t ht l => hF.avoid s hs t ht (e l), hF.line, hF.side⟩

/-- A nonempty open part of the three-sphere is orientable. -/
theorem isOrientableManifold_opens_sphere
    (U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) [Nonempty U] :
    Canon.IsOrientableManifold 3 U :=
  Canon.isOrientableManifold_sphere.of_isOpenEmbedding U.2.isOpenEmbedding_subtypeVal

end FloerLinks.GrigsbyNi

end
