import Canon.Lemmas.FundamentalGroup.KillsLoop
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Homomorphisms that kill the parallels factor through a surgery along parallels

Let the oriented manifold `M` be obtained from a path-connected Hausdorff 3-manifold `Y` by oriented
Dehn surgery with coefficient `0 / 1` on every component of a link. The embedding of the link
complement in `M` is onto on fundamental groups and kills the parallels
(`FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.exists_continuousMap_complementOf_surjective_killsLoop`).
Conversely, a homomorphism from the fundamental group of the link complement that kills the parallel
`z ↦ T i (arg z, 1)` of every component factors through the fundamental group of `M`: the new solid
tori form a tube around the link of their cores in `M`, whose meridians are these parallels, and
filling solid tori kills exactly their meridians. -/

open scoped Topology

open Set unitInterval FundamentalGroup TopologicalSpace

namespace FurtherProofs.DInvariant.FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [Group G]

/-- Every homomorphism from the fundamental group of a space factors through the isomorphism of
fundamental groups induced by a homeomorphism onto another space. -/
theorem exists_monoidHom_comp_map_homeomorph (f : X ≃ₜ Y) {x₀ : X}
    (φ : FundamentalGroup X x₀ →* G) :
    ∃ ψ : FundamentalGroup Y (f x₀) →* G,
      ψ.comp (FundamentalGroup.map (f : C(X, Y)) x₀) = φ := by
  let E : FundamentalGroup X x₀ ≃* FundamentalGroup Y (f x₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map (f : C(X, Y)) x₀) (map_homeomorph_bijective f x₀)
  refine ⟨φ.comp E.symm.toMonoidHom, ?_⟩
  ext c
  exact congrArg φ (E.symm_apply_apply c)

/-- If `ψ ∘ f_*` kills a free loop `γ`, for a homeomorphism `f`, then `ψ` kills `f ∘ γ`. -/
theorem KillsLoop.of_comp_map_homeomorph (f : X ≃ₜ Y) {x₀ : X} {γ : C(Circle, X)}
    {ψ : FundamentalGroup Y (f x₀) →* G}
    (h : KillsLoop (ψ.comp (FundamentalGroup.map (f : C(X, Y)) x₀)) γ) :
    KillsLoop ψ ((f : C(X, Y)).comp γ) := by
  intro g hg
  obtain ⟨c, rfl⟩ := (map_homeomorph_bijective f x₀).2 g
  exact h c ((representsLoop_map_homeomorph_iff f).1 hg)

end FurtherProofs.DInvariant.FundamentalGroup
