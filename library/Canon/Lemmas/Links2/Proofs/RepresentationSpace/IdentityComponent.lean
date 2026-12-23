/-
The identity component of a Lie group.
-/
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus

/-!
# The identity component of a Lie group

The connected component of the identity of a Lie group is an open subgroup, hence a connected Lie
group of its own, with the same Lie algebra.

## Main results

* `Published2.Links.RepresentationSpace.IdentityComponent`: the Lie group.
* `Published2.Links.RepresentationSpace.IdentityComponent.centerSubmodule_eq`: the centre of its
  Lie algebra is that of the whole group.
-/

open Filter LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RepresentationSpace

variable (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]

/-- The connected component of the identity of a Lie group, as an open subset. -/
def identityOpens : Opens G where
  carrier := connectedComponent 1
  is_open' := by
    let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
    have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    exact isOpen_connectedComponent

/-- **The identity component** of a Lie group: the connected component of the identity, with the
group structure of a subgroup and the smooth structure of an open subset. -/
def IdentityComponent : Type _ := identityOpens 𝕜 E G

namespace IdentityComponent

instance : TopologicalSpace (IdentityComponent 𝕜 E G) :=
  inferInstanceAs (TopologicalSpace (identityOpens 𝕜 E G))

instance : ChartedSpace E (IdentityComponent 𝕜 E G) :=
  inferInstanceAs (ChartedSpace E (identityOpens 𝕜 E G))

instance : IsManifold 𝓘(𝕜, E) ∞ (IdentityComponent 𝕜 E G) :=
  inferInstanceAs (IsManifold 𝓘(𝕜, E) ∞ (identityOpens 𝕜 E G))

instance : ConnectedSpace (IdentityComponent 𝕜 E G) :=
  Subtype.connectedSpace isConnected_connectedComponent

instance : Group (IdentityComponent 𝕜 E G) :=
  have := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞ (G := G)
  inferInstanceAs (Group (Subgroup.connectedComponentOfOne G))

/-- The inclusion of the identity component in the group. -/
def incl : IdentityComponent 𝕜 E G →* G where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl

variable {𝕜 E G}

/-- The inclusion of the identity component is smooth. -/
theorem contMDiff_incl : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (incl 𝕜 E G) :=
  contMDiff_subtype_val (U := identityOpens 𝕜 E G)

/-- A map to the identity component is smooth when it is smooth as a map to the whole group. -/
theorem contMDiff_of_incl {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N : Type*}
    [TopologicalSpace N] {J : ModelWithCorners 𝕜 F N} {P : Type*} [TopologicalSpace P]
    [ChartedSpace N P] {f : P → IdentityComponent 𝕜 E G}
    (hf : ContMDiff J 𝓘(𝕜, E) ∞ fun p => incl 𝕜 E G (f p)) : ContMDiff J 𝓘(𝕜, E) ∞ f := fun x =>
  contMDiffAt_iff_target.2 ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hf x).continuousAt,
    (contMDiffAt_iff_target.1 (hf x)).2⟩

instance : LieGroup 𝓘(𝕜, E) ∞ (IdentityComponent 𝕜 E G) where
  contMDiff_mul := contMDiff_of_incl
    ((contMDiff_incl.comp contMDiff_fst).mul (contMDiff_incl.comp contMDiff_snd))
  contMDiff_inv := contMDiff_of_incl contMDiff_incl.inv

variable (𝕜 E G)

/-- Near the origin the charts at the identity of the component and of the group have the same
inverse. -/
theorem eventually_incl_param : ∀ᶠ a in 𝓝 (origin 𝓘(𝕜, E) G),
    incl 𝕜 E G (param 𝓘(𝕜, E) (IdentityComponent 𝕜 E G) a) = param 𝓘(𝕜, E) G a := by
  filter_upwards [Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) (identityOpens 𝕜 E G)
    (x := (1 : IdentityComponent 𝕜 E G))] with a ha using ha.symm

/-- The identity component and the group have the same bracket on the Lie algebra. -/
theorem structureForm_eq :
    structureForm 𝓘(𝕜, E) (IdentityComponent 𝕜 E G) = structureForm 𝓘(𝕜, E) G := by
  have h : chartLogDeriv 𝓘(𝕜, E) (IdentityComponent 𝕜 E G) =ᶠ[𝓝 (origin 𝓘(𝕜, E) G)]
      chartLogDeriv 𝓘(𝕜, E) G := by
    filter_upwards [eventually_incl_param 𝕜 E G,
      (eventually_incl_param 𝕜 E G).eventually_nhds] with a ha hev
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hev] with b hb
    exact congrArg (chart 𝓘(𝕜, E) G) ((map_mul (incl 𝕜 E G) _ _).trans (by rw [map_inv, ha, hb]))
  rw [structureForm, structureForm,
    show origin 𝓘(𝕜, E) (IdentityComponent 𝕜 E G) = origin 𝓘(𝕜, E) G from rfl, h.fderiv_eq]

/-- The identity component and the group have the same centre of the Lie algebra. -/
theorem centerSubmodule_eq : Goldman.centerSubmodule 𝓘(𝕜, E) (IdentityComponent 𝕜 E G) =
    Goldman.centerSubmodule 𝓘(𝕜, E) G := by
  rw [Goldman.centerSubmodule, Goldman.centerSubmodule, structureForm_eq]

end IdentityComponent

end Published2.Links.RepresentationSpace
