/-
Bordisms over the first homology are the spin four-manifolds without closed components.
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Lemmas.TopManifold.SpinStiefelWhitney

/-!
# Bordisms over the first homology and closed components

* `TopManifold.isH1Bordism_iff_stiefelWhitney`: the `H₁`-bordisms of a connected space `M` are the
  compact 4-manifolds with `w₁ = 0`, `w₂ = 0` and boundary `M` that have the first homology of `M`
  and no closed components.
-/

open AlgebraicTopology Set Topology

namespace TopManifold

/-- **`H₁`-bordisms as spin manifolds without closed components**: for a non-empty connected space
`M`, an `H₁`-bordism is a compact 4-manifold `W` with `w₁ = 0` and `w₂ = 0` and with boundary `M`,
such that the inclusion gives an isomorphism `H₁(M) ≅ H₁(W)` and every component of `W` meets the
boundary. -/
theorem isH1Bordism_iff_stiefelWhitney {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ConnectedSpace M] (i : C(M, W)) :
    IsH1Bordism i ↔ IsStiefelWhitneySpin W ∧ (IsEmbedding i ∧ range i = boundary 4 W) ∧
      Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)) ∧
      ∀ w : W, (connectedComponent w ∩ boundary 4 W).Nonempty := by
  obtain ⟨m₀⟩ : Nonempty M := inferInstance
  rw [← isSpinFourManifold_iff_stiefelWhitney]
  constructor
  · rintro ⟨hW, hc, hi, hr, hH⟩
    exact ⟨hW, ⟨hi, hr⟩, hH, fun w => ⟨i m₀, by simp [← hr]⟩⟩
  · rintro ⟨hW, ⟨hi, hr⟩, hH, hc⟩
    refine ⟨hW, connectedSpace_iff_connectedComponent.2 ⟨i m₀, eq_univ_of_forall fun w => ?_⟩, hi,
      hr, hH⟩
    obtain ⟨_, hw, hb⟩ := hc w
    obtain ⟨m, rfl⟩ := hr.symm ▸ hb
    have h := (isConnected_range i.continuous).isPreconnected.subset_connectedComponent
      (mem_range_self m₀) (mem_range_self m)
    rw [connectedComponent_eq h, ← connectedComponent_eq hw]
    exact mem_connectedComponent

end TopManifold
