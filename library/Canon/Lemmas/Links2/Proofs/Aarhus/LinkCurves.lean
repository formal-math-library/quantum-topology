import Canon.Lemmas.Aarhus.Closure.Curves

/-!
# Links in space given by coordinates

The proofs on closures of string links give links in space by curves in `ℝ × ℝ × ℝ`.  These curves
are exactly the components of links in Euclidean space, read in coordinates.
-/

open scoped Manifold

namespace Published2.Links.Aarhus

open _root_.Aarhus.Closure

/-- Curves in coordinates satisfy `Aarhus.Closure.IsLinkCurves` exactly when they are the components
of an official link `Knot.Link` in Euclidean three-space. -/
theorem isLinkCurves_iff {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ × ℝ) :
    IsLinkCurves γ ↔ ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ i t, K i t = TangleB.spaceEquiv (γ i t) := by
  refine ⟨fun h => ⟨h.link, fun _ _ => rfl⟩, fun ⟨K, hK⟩ => ?_⟩
  have h := isLinkCurves_coords K
  simp only [hK, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

end Published2.Links.Aarhus
