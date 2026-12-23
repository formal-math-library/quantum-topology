/-
Base points and surface groups of a surface bundle.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.Surface.OrientedSurfaceGroup

/-!
# Base data of a surface bundle

Finitely many base points meet every path component of the surface once, at each of them the
opposite of the fundamental group is a surface group, and every point of the surface has a point
of the bundle over it.

## Main results

* `ChernSimons.SurfaceBundle.exists_baseData`
-/

open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Base points, one in each component, with their surface groups, and points over all points. -/
theorem exists_baseData (P : SurfaceBundle I G) :
    ∃ (C : Type) (_ : Fintype C) (x : C → P.surface.carrier) (g : C → ℕ)
      (q : P.surface.carrier → P.bundle.E), (∀ y, P.bundle.proj (q y) = y) ∧
      (∀ y, ∃! c, Joined (x c) y) ∧
      ∀ c, Nonempty ((FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ ≃* SurfaceGroup (g c)) := by
  have : Finite (ConnectedComponents P.surface.carrier) := Surface.finite_connectedComponents
  have : LocallyPathConnectedSpace P.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  choose x hx using fun c : ConnectedComponents P.surface.carrier =>
    ConnectedComponents.surjective_coe c
  choose g hg e using fun c =>
    Surface.exists_fundamentalGroup_mulOpposite_mulEquiv P.surface.orientation (x c)
  choose q hq using fun y : P.surface.carrier =>
    show ∃ p, P.bundle.proj p = y by
      obtain ⟨t, ht, -⟩ := P.bundle.exists_trivialization y
      exact ⟨t.toPartialEquiv.symm (y, 1), t.proj_symm_apply' ht⟩
  have hj : ∀ c y, Joined (x c) y ↔ c = ConnectedComponents.mk y := fun c y => by
    show y ∈ pathComponent (x c) ↔ _
    rw [pathComponent_eq_connectedComponent, ← ConnectedComponents.coe_eq_coe', hx c, eq_comm]
  exact ⟨_, Fintype.ofFinite _, x, g, q, hq,
    fun y => ⟨_, (hj _ y).2 rfl, fun c hc => (hj c y).1 hc⟩, e⟩

end ChernSimons.SurfaceBundle

end
