/-
The fundamental group of a Seifert surface without its knot.
-/
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.PlanarPush

/-!
# The group of a Seifert surface

The fundamental group of a Seifert surface of genus `g` without the knot is free of rank `2 g`
(`Knot.IsSeifertSurface.nonempty_mulEquiv_freeGroup`).
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Knot

/-- The fundamental group of a Seifert surface of genus `g` without the knot is free of rank
`2 g`. -/
theorem IsSeifertSurface.nonempty_mulEquiv_freeGroup {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsSeifertSurface K F) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) (b₀ : ↥(F \ K.carrier)) :
    Nonempty (FundamentalGroup ↥(F \ K.carrier) b₀ ≃* FreeGroup (Fin g ⊕ Fin g)) := by
  let φ : ↥(F \ K.carrier) ≃ₜ {p : F // Surface.IsPlanarAt p} :=
    { toFun := fun p => ⟨⟨p, p.2.1⟩, (h.isPlanarAt_iff _).2 p.2.2⟩
      invFun := fun p => ⟨p.1, p.1.2, (h.isPlanarAt_iff _).1 p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨p, hp⟩ := carrier_nonempty K
  let x : F := ⟨p, h.carrier_subset hp⟩
  have hx : x ∈ TopManifold.boundary 2 F := by
    rw [hg.topManifold_boundary_eq_setOf_not_isPlanarAt]
    exact fun hpl => (h.isPlanarAt_iff x).1 hpl hp
  obtain ⟨γ, hγi, hγr, hγ1⟩ := hg.exists_boundaryCircle hx
  obtain ⟨e, -⟩ := hg.exists_mulEquiv_circleClass γ hγi fun z => by
    have hz : γ z ∈ range γ := mem_range_self z
    rw [hγr, hg.topManifold_boundary_eq_setOf_not_isPlanarAt] at hz
    exact hz
  -- join the base point to the boundary
  obtain ⟨r, ⟨H⟩, hr⟩ := hg.exists_homotopic_id_isPlanarAt
  have hpc : PathConnectedSpace ↥(F \ K.carrier) :=
    isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_diff
  have hj : Joined (φ b₀).1 (γ 1) := by
    let y : ↥(F \ K.carrier) := φ.symm ⟨r (γ 1), hr _⟩
    have h1 : Joined (φ b₀).1 (φ y).1 :=
      ⟨(PathConnectedSpace.somePath b₀ y).map (continuous_subtype_val.comp φ.continuous)⟩
    rw [φ.apply_symm_apply] at h1
    exact h1.trans ⟨(H.evalAt (γ 1)).symm⟩
  obtain ⟨q⟩ := hj
  exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective φ b₀)).trans
    ((MulEquiv.ofBijective _ (hg.bijective_map_isPlanarAt (φ b₀))).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).trans e))⟩

end Knot
