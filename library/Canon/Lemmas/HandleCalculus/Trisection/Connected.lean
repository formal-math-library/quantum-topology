/-
Connectedness of trisected manifolds.
-/
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.Manifold3.SmoothHandlebody

/-!
# A trisected manifold is connected

* `HandleCalculus.IsTrisection.connectedSpace`: the three pieces are connected and share the
  triple intersection, which is not empty, so their union is connected.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- A manifold with a trisection is connected. -/
theorem IsTrisection.connectedSpace (h : IsTrisection g k T) : ConnectedSpace M := by
  obtain ⟨f, U, -, hsub, -, -, -, -, hfr⟩ := h.inter 0
  obtain ⟨p, hp⟩ : (⋂ c, T c).Nonempty := by
    rw [← hfr, Manifold3.frontier_smoothHandlebody]
    exact (Surface.StandardModel.isPathConnected_carrier g).nonempty.image f
  refine connectedSpace_iff_univ.2 ⟨⟨p, trivial⟩, h.iUnion_eq ▸ ?_⟩
  refine isPreconnected_iUnion ⟨p, hp⟩ fun c => ?_
  obtain ⟨F, hF, -, he, -, -⟩ := h.piece c
  exact he ▸ (Model.isPathConnected_model (k c)).isConnected.isPreconnected.image F hF

end HandleCalculus
