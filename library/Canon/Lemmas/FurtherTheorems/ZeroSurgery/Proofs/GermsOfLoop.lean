/-
The small germs along a connected part of the edge.
-/
import Canon.KnotFloer.Proofs.Fibred.ChildGerms

/-!
# Connected germs along the edge

A small germ along one part of the edge of a piece retracts up to homotopy onto this part, so it is
path connected if the part is connected.  Then a loop of the germ can be based anywhere in it.

## Main results

* `FurtherTheorems.ZeroSurgery.eventually_isPathConnected_sideGerm`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The small germs along a connected part of the edge are path connected. -/
theorem eventually_isPathConnected_sideGerm (P : Piece N) (hc : IsConnected P.rMinus) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsPathConnected (sideGerm P.height P.sign η) := by
  have : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) N
  filter_upwards [eventually_exists_maps_sideGerm P] with η h
  obtain ⟨ρ, L, ⟨H⟩, -⟩ := h
  have hL : IsPreconnected (range fun y => (L y : N)) := by
    have : ConnectedSpace P.rMinus := isConnected_iff_connectedSpace.1 hc
    exact isPreconnected_range (continuous_subtype_val.comp L.continuous)
  obtain ⟨y, hy⟩ := hc.nonempty
  refine ((isOpen_sideGerm P.continuous_height P.continuous_sign η).isConnected_iff_isPathConnected
    ).1 ⟨⟨_, (L ⟨y, hy⟩).2⟩, isPreconnected_of_forall (L ⟨y, hy⟩ : N) fun x hx => ?_⟩
  have hH : IsPreconnected (range fun t => (H (t, ⟨x, hx⟩) : N)) :=
    isPreconnected_range (continuous_subtype_val.comp (H.continuous.comp (by fun_prop)))
  refine ⟨range (fun y => (L y : N)) ∪ range fun t => (H (t, ⟨x, hx⟩) : N), union_subset ?_ ?_,
    .inl ⟨_, rfl⟩, .inr ⟨1, by simp⟩, hL.union (L (ρ ⟨x, hx⟩) : N) ⟨_, rfl⟩ ⟨0, by simp⟩ hH⟩
  · rintro _ ⟨z, rfl⟩
    exact (L z).2
  · rintro _ ⟨t, rfl⟩
    exact (H (t, ⟨x, hx⟩)).2

end FurtherTheorems.ZeroSurgery
