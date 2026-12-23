import Canon.Lemmas.Topology.CechHolonomy
import Canon.Published2.LocalGauges.Transport
import Canon.Published2.PathTransport.Holonomy

/-!
# Local primitives and local gauges

A system of local primitives, `Topology.LocalPrimitives`, is a flat structure given by local gauges
whose gauges are defined on the whole space. Its holonomy along a path is the parallel transport of
the flat structure, and its holonomy representation is that of the parallel transport.

## Main results

* `Published2.Links.LocalPrimitives.gauges_surjective`: the flat structures agree.
* `Published2.Links.LocalPrimitives.transport_gauges`: the holonomy along a path agrees with the
  parallel transport, and `Published2.Links.LocalPrimitives.holQuotient_mk_eq_transport` says the
  same for homotopy classes of paths.
* `Published2.Links.LocalPrimitives.holonomy_transport_gauges`: the holonomy representations agree.
-/

open Topology unitInterval

universe u v w

namespace Published2.Links.LocalPrimitives

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The flat structure whose local gauges are the local primitives, restricted to the sets of the
cover. -/
def gauges (c : Topology.LocalPrimitives ι X G) : LocalGauges ι X G where
  baseSet := c.U
  isOpen_baseSet := c.isOpen_U
  exists_mem_baseSet := c.exists_mem_U
  gauge i x := c.g i x
  isLocallyConstant i j := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨V, hV, h⟩ := c.eventually_eq j i x x.2.2 x.2.1
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hV] with y hy
    exact h y hy y.2.2 y.2.1

/-- **The flat structures agree.** Every flat structure given by local gauges comes from a system of
local primitives: the values of a primitive outside its set of the cover play no role. -/
theorem gauges_surjective :
    Function.Surjective (gauges : Topology.LocalPrimitives ι X G → LocalGauges ι X G) := by
  classical
  rintro ⟨U, hU, hX, g, hg⟩
  refine ⟨⟨U, fun i x => if h : x ∈ U i then g i ⟨x, h⟩ else 1, hU, hX, fun i j x hi hj => ?_⟩, ?_⟩
  · obtain ⟨V, hV, h⟩ := mem_nhds_subtype _ _ _ |>.1
      ((IsLocallyConstant.iff_eventually_eq _).1 (hg j i) ⟨x, hj, hi⟩)
    refine ⟨V, hV, fun y hy hyi hyj => ?_⟩
    rw [dif_pos hi, dif_pos hj, dif_pos hyi, dif_pos hyj]
    exact h (show (⟨y, hyj, hyi⟩ : ↥(U j ∩ U i)) ∈ Subtype.val ⁻¹' V from hy)
  · show LocalGauges.mk _ _ _ _ _ = LocalGauges.mk _ _ _ _ _
    congr 1
    funext i x
    exact dif_pos x.2

/-- The lift of a path to the covering of the local primitives is a parallel section. -/
theorem isParallel_lift (c : Topology.LocalPrimitives ι X G) {x y : X} (γ : Path x y) :
    (gauges c).IsParallel γ fun t => (c.lift γ t).val := by
  intro i
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  have ht : c.lift γ t ∈ c.sheet i ((c.lift γ t).val * (c.g i (γ t))⁻¹) := by
    refine ⟨(c.pt_lift γ t).symm ▸ t.2, ?_⟩
    rw [c.pt_lift, inv_mul_cancel_right]
  filter_upwards [((c.isOpen_sheet i _).preimage
    ((c.lift γ).continuous.comp continuous_subtype_val)).mem_nhds ht] with t' ht'
  refine mul_inv_eq_of_eq_mul (ht'.2.trans ?_)
  rw [Function.comp_apply, c.pt_lift]
  rfl

/-- **The holonomy along a path** of a system of local primitives is the parallel transport of the
flat structure, for every path. -/
theorem transport_gauges (c : Topology.LocalPrimitives ι X G) {x y : X} (γ : Path x y) :
    (gauges c).transport.toFun γ = c.hol γ := by
  refine (((gauges c).exists_isParallel γ).choose_spec.inv_mul_eq (isParallel_lift c γ)
    (.refl γ)).trans ?_
  rw [c.lift_zero, c.lift_one, inv_one, one_mul]

/-- **The holonomy of a homotopy class of paths** is the parallel transport of its paths. -/
theorem holQuotient_mk_eq_transport (c : Topology.LocalPrimitives ι X G) {x y : X} (γ : Path x y) :
    c.holQuotient (Path.Homotopic.Quotient.mk γ) = (gauges c).transport.toFun γ :=
  (transport_gauges c γ).symm

/-- **The holonomy representation** of a system of local primitives is that of the parallel
transport
of the flat structure, at every point. -/
theorem holonomy_transport_gauges (c : Topology.LocalPrimitives ι X G) (x : X) :
    PathTransport.holonomy (gauges c).transport x = c.holHom x := by
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨⟨γ⟩⟩ := γ
  exact transport_gauges c γ

end Published2.Links.LocalPrimitives
