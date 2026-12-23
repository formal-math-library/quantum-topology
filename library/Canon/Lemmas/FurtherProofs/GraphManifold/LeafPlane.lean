/-
Universal covers of the leaves of a foliated three-manifold, and nearby points in them.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafHeight
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

/-!
# Leaf planes

The universal cover of a leaf that is not compact is a plane.  This file describes it by its map to
the foliated space, and measures distances in it by the diameters of the images of paths.

## Main definitions

* `IsLeafPlane F p`: the map `p` from the plane to the space is the universal cover of a leaf.
* `IsNear p r a b`: a path joins `a` to `b` whose image under `p` has diameter less than `r`.
* `IsLeafNear F r y z`: a path in a leaf, of diameter less than `r`, joins `y` to `z`.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

section Near

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {p : X → Y} {r s : ℝ} {a b c : X}

/-- The points `a` and `b` are *near* for the map `p`: a path joins them whose image under `p` has
diameter less than `r`. -/
def IsNear (p : X → Y) (r : ℝ) (a b : X) : Prop :=
  ∃ δ : Path a b, ∀ s t, dist (p (δ s)) (p (δ t)) < r

namespace IsNear

theorem refl (p : X → Y) (hr : 0 < r) (a : X) : IsNear p r a a :=
  ⟨.refl a, fun _ _ => by simpa using hr⟩

theorem symm (h : IsNear p r a b) : IsNear p r b a :=
  let ⟨δ, hδ⟩ := h
  ⟨δ.symm, fun _ _ => hδ _ _⟩

theorem mono (h : IsNear p r a b) (hrs : r ≤ s) : IsNear p s a b :=
  let ⟨δ, hδ⟩ := h
  ⟨δ, fun _ _ => (hδ _ _).trans_le hrs⟩

theorem dist_lt (h : IsNear p r a b) : dist (p a) (p b) < r := by
  obtain ⟨δ, hδ⟩ := h
  simpa using hδ 0 1

theorem pos (h : IsNear p r a b) : 0 < r :=
  dist_nonneg.trans_lt h.dist_lt

theorem trans (h : IsNear p r a b) (h' : IsNear p s b c) : IsNear p (r + s) a c := by
  have hr := h.pos
  have hs := h'.pos
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨ε, hε⟩ := h'
  have hb : ∀ t, dist (p (δ t)) (p b) < r := fun t => by simpa using hδ t 1
  have hb' : ∀ t, dist (p b) (p (ε t)) < s := fun t => by simpa using hε 0 t
  refine ⟨δ.trans ε, fun t u => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · linarith [hδ ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ‹_›⟩⟩
      ⟨2 * u, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨u.2.1, ‹_›⟩⟩]
  · exact (dist_triangle _ (p b) _).trans_lt (add_lt_add (hb _) (hb' _))
  · rw [dist_comm]
    exact (dist_triangle _ (p b) _).trans_lt (add_lt_add (hb _) (hb' _))
  · linarith [hε ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ‹_›).le, t.2.2⟩⟩
      ⟨2 * u - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ‹_›).le, u.2.2⟩⟩]

/-- All points of a path with a small image are near its first point. -/
theorem of_path {δ : Path a b} (hδ : ∀ s t, dist (p (δ s)) (p (δ t)) < r) (t : I) :
    IsNear p r a (δ t) :=
  ⟨(δ.subpath 0 t).cast δ.source.symm rfl, fun _ _ => hδ _ _⟩

theorem exists_lt (hp : Continuous p) (h : IsNear p r a b) : ∃ q < r, IsNear p q a b := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨⟨s, t⟩, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f := fun z : I × I => dist (p (δ z.1)) (p (δ z.2))) (by fun_prop)
  obtain ⟨q, h1, h2⟩ := exists_between (hδ s t)
  exact ⟨q, h2, δ, fun s t => (hm (mem_univ (s, t))).trans_lt h1⟩

end IsNear

/-- The points close to a given point are near it. -/
theorem eventually_isNear [LocallyPathConnectedSpace X] (hp : Continuous p) (hr : 0 < r) (a : X) :
    ∀ᶠ b in 𝓝 a, IsNear p r a b := by
  have h : p ⁻¹' Metric.ball (p a) (r / 2) ∈ 𝓝 a :=
    hp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))
  filter_upwards [pathComponentIn_mem_nhds h] with b hb
  obtain ⟨δ, hδ⟩ := hb
  refine ⟨δ, fun s t => ?_⟩
  have h1 : dist (p (δ s)) (p a) < r / 2 := hδ s
  have h2 : dist (p (δ t)) (p a) < r / 2 := hδ t
  linarith [dist_triangle_right (p (δ s)) (p (δ t)) (p a)]

/-- The points near a given point form an open set. -/
theorem isOpen_setOf_isNear [LocallyPathConnectedSpace X] (hp : Continuous p) (r : ℝ) (a : X) :
    IsOpen {b | IsNear p r a b} := by
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  obtain ⟨q, hq, hb⟩ := hb.exists_lt hp
  filter_upwards [eventually_isNear hp (sub_pos.2 hq) b] with c hc
  exact (hb.trans hc).mono (by linarith)

end Near

/-- A path in a leaf of `F`, with an image of diameter less than `r`, joins the points `y` and
`z`. -/
def IsLeafNear {Y : Type u} [PseudoMetricSpace Y] (F : CodimensionFoliation 3 1 Y) (r : ℝ)
    (y z : Y) : Prop :=
  IsNear (Leafwise.of F).symm r (Leafwise.of F y) (Leafwise.of F z)

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y} {p : ℂ → Y}

/-- The map `p` from the plane to the foliated space `Y` is the universal cover of a leaf. -/
def IsLeafPlane (F : CodimensionFoliation 3 1 Y) (p : ℂ → Y) : Prop :=
  IsCoveringMap fun z => Leafwise.of F (p z)

namespace IsLeafPlane

variable (hp : IsLeafPlane F p)
include hp

theorem continuous_of : Continuous fun z => Leafwise.of F (p z) :=
  IsCoveringMap.continuous hp

theorem continuous : Continuous p :=
  Leafwise.continuous_of_symm.comp hp.continuous_of

theorem isLeafMap : IsLeafMap F p :=
  (Leafwise.continuous_of_comp_iff.1 hp.continuous_of).2

end IsLeafPlane

end FurtherProofs.GraphManifold
