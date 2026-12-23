/-
The class of a fibration over the circle has a finitely generated kernel.
-/
import Canon.Lemmas.CircleFibration.Components
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# The kernel of the class of a fibration over the circle

The kernel of the class of a locally trivial map from a closed manifold to the circle is the
fundamental group of a component of a fibre.  The fibre is a retract of an open part of the
manifold, so this group is finitely generated.

## Main results

* `FurtherProofs.InstantonKnot.semilocallySimplyConnected_of_isClopen`
* `FurtherProofs.InstantonKnot.fg_ker_of_trivializations`
-/

open Set Topology Bundle Topology.CircleBundle

namespace FurtherProofs.InstantonKnot

/-- A closed and open part of a semilocally simply connected space is semilocally simply
connected. -/
theorem semilocallySimplyConnected_of_isClopen {X : Type*} [TopologicalSpace X]
    (hX : SemilocallySimplyConnected X) {C : Set X} (hC : IsClopen C) :
    SemilocallySimplyConnected C := by
  classical
  intro x
  have hc : Continuous fun y => if y ∈ C then y else x := by
    refine continuous_id.piecewise (s := C) (fun a ha => ?_) continuous_const
    rw [hC.frontier_eq] at ha
    exact ha.elim
  have hmem : ∀ y, (if y ∈ C then y else x.1) ∈ C := fun y => by
    split_ifs with h
    exacts [h, x.2]
  exact hX.of_retraction ⟨Subtype.val, continuous_subtype_val⟩ ⟨_, hc.subtype_mk hmem⟩
    (fun y => Subtype.ext (if_pos y.2)) x

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]

/-- **The class of a fibration has a finitely generated kernel.** -/
theorem fg_ker_of_trivializations (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V N] (f : C(N, Circle))
    (h : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) : φ.ker.FG := by
  have : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace V N
  obtain ⟨Φ, mon, hΦ⟩ := exists_isUnwrapping f h x₀
  rw [← (injective_map_component_and_range_eq_ker f hΦ hφ).2]
  set F : Set N := f ⁻¹' {f x₀}
  have hx₀ : x₀ ∈ F := rfl
  have hFc : CompactSpace F := isCompact_iff_compactSpace.1
    (isClosed_singleton.preimage f.continuous).isCompact
  have hFl : LocallyPathConnectedSpace F := locallyPathConnectedSpace_of_homeomorph f Φ
  -- the fibre is a retract of an open part
  obtain ⟨e, he⟩ := h (f x₀)
  have hFs : SemilocallySimplyConnected F := by
    have hmem : ∀ y : F, (f x₀, y) ∈ e.target := fun y => e.mem_target.2 he
    refine (e.open_source.semilocallySimplyConnected_of_chartedSpace V).of_retraction
      ⟨fun y => ⟨e.toOpenPartialHomeomorph.symm (f x₀, y),
        e.toOpenPartialHomeomorph.map_target (hmem y)⟩, ?_⟩ ⟨fun x => (e x.1).2, ?_⟩ fun y => ?_
    · exact (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
        hmem).subtype_mk _
    · exact continuous_snd.comp (e.toOpenPartialHomeomorph.continuousOn.comp_continuous
        continuous_subtype_val fun x => x.2)
    · exact congrArg Prod.snd (e.toOpenPartialHomeomorph.right_inv (hmem y))
  -- the component of the point
  set C : Set F := connectedComponent ⟨x₀, hx₀⟩
  have hC : IsClopen C := isClopen_connectedComponent
  have hCc : CompactSpace C := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  have hCl : LocallyPathConnectedSpace C := hC.isOpen.locallyPathConnectedSpace
  have hCp : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hCp' : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 hCp
  have hCs := semilocallySimplyConnected_of_isClopen hFs hC
  let η : C ≃ₜ ↥(connectedComponentIn F x₀) :=
    (IsEmbedding.subtypeVal.homeomorphImage C).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hx₀).symm)
  have hfg : Group.FG (FundamentalGroup ↥(connectedComponentIn F x₀)
      ⟨x₀, mem_connectedComponentIn hx₀⟩) := by
    have h1 := hCs.fundamentalGroup_fg ⟨⟨x₀, hx₀⟩, mem_connectedComponent⟩
    let g : FundamentalGroup C ⟨⟨x₀, hx₀⟩, mem_connectedComponent⟩ →*
        FundamentalGroup ↥(connectedComponentIn F x₀) ⟨x₀, mem_connectedComponentIn hx₀⟩ :=
      FundamentalGroup.map (η : C(C, ↥(connectedComponentIn F x₀))) _
    exact Group.fg_of_surjective (f := g) (FundamentalGroup.map_homeomorph_bijective η _).2
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_range _)

end FurtherProofs.InstantonKnot
