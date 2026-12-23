/-
Finitely many positively oriented coordinate systems with boxes and a partition of unity.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Frame
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coordinate systems of a three-manifold for the cylinder model

`Gauge.CylinderDecay.Charts o U ι` holds the part of a coordinate model that does not depend on
the metric and on the bundle: positively oriented coordinate systems inside the members of a
cover, nested boxes and a partition of unity.  Its overlaps, changes of coordinates and functions
of the partition satisfy the corresponding fields of `Gauge.CylinderDecay.Model`.

## Main definitions

* `Gauge.CylinderDecay.Charts`: the coordinate systems with boxes and partition.
* `Gauge.CylinderDecay.Charts.partition`: the functions of the partition in the coordinates.

## Main results

* `Gauge.CylinderDecay.Charts.det_jac_pos`: changes of coordinates preserve the orientation.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.CylinderDecay

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coordinates of the first system of the points that lie in the second one. -/
def chartOverlap (e e' : OpenPartialHomeomorph M Coord) : Set Coord :=
  e.target ∩ e.symm ⁻¹' e'.source

/-- The change of coordinates from the first system to the second one. -/
def chartChange (e e' : OpenPartialHomeomorph M Coord) (z : Coord) : Coord :=
  e' (e.symm z)

variable [IsManifold (𝓡 3) ∞ M]

/-- Positively oriented coordinate systems, each inside a member of the cover `U`, with nested
boxes and a partition of unity subordinate to the inner boxes. -/
structure Charts (o : Manifold.Orientation (𝓡 3) M) {κ : Type v} (U : κ → Set M) (ι : Type)
    [Fintype ι] where
  /-- The coordinate systems. -/
  ψ : ι → OpenPartialHomeomorph M Coord
  /-- The member of the cover that contains a system. -/
  index : ι → κ
  /-- The lower corner of the inner box. -/
  lo : ι → Coord
  /-- The upper corner of the inner box. -/
  hi : ι → Coord
  /-- The lower corner of the outer box. -/
  lo' : ι → Coord
  /-- The upper corner of the outer box. -/
  hi' : ι → Coord
  /-- The partition of unity. -/
  ρ : ι → M → ℝ
  /-- A system lies in its member of the cover. -/
  source_subset : ∀ γ, (ψ γ).source ⊆ U (index γ)
  /-- The systems are smooth in both directions. -/
  smooth : ∀ γ, IsSmoothSystem (ψ γ)
  /-- The coordinate frames are positively oriented. -/
  positive : ∀ γ, IsPositiveSystem o (ψ γ)
  /-- The outer box contains the closed inner box: lower corners. -/
  lo'_lt : ∀ γ i, lo' γ i < lo γ i
  /-- The inner box is not empty. -/
  lo_lt_hi : ∀ γ i, lo γ i < hi γ i
  /-- The outer box contains the closed inner box: upper corners. -/
  hi_lt : ∀ γ i, hi γ i < hi' γ i
  /-- The closed outer box lies in the domain. -/
  outer_subset : ∀ γ, Icc (lo' γ) (hi' γ) ⊆ (ψ γ).target
  /-- A closed inner box that meets another one lies in the outer box of that one. -/
  near : ∀ γ δ, (∃ x ∈ openBox (lo γ) (hi γ), x ∈ chartOverlap (ψ γ) (ψ δ) ∧
      chartChange (ψ γ) (ψ δ) x ∈ openBox (lo δ) (hi δ)) →
    Icc (lo δ) (hi δ) ⊆ chartOverlap (ψ δ) (ψ γ) ∧
      MapsTo (chartChange (ψ δ) (ψ γ)) (Icc (lo δ) (hi δ)) (openBox (lo' γ) (hi' γ))
  /-- The partition is smooth. -/
  ρ_smooth : ∀ γ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ρ γ)
  /-- The partition is not negative. -/
  ρ_nonneg : ∀ γ p, 0 ≤ ρ γ p
  /-- Each function of the partition has its support in its inner box. -/
  ρ_support : ∀ γ, tsupport (ρ γ) ⊆ (ψ γ).source ∩ ψ γ ⁻¹' openBox (lo γ) (hi γ)
  /-- The partition adds up to one. -/
  ρ_sum : ∀ p, ∑ γ, ρ γ p = 1

namespace Charts

variable {o : Manifold.Orientation (𝓡 3) M} {κ : Type v} {U : κ → Set M} {ι : Type} [Fintype ι]
  (C : Charts o U ι)

/-- Every point lies in a coordinate system. -/
theorem exists_mem_source (p : M) : ∃ γ, p ∈ (C.ψ γ).source := by
  by_contra! h
  refine one_ne_zero ((C.ρ_sum p).symm.trans (Finset.sum_eq_zero fun γ _ => ?_))
  exact image_eq_zero_of_notMem_tsupport fun hp => h γ (C.ρ_support γ hp).1

/-- The overlaps are open. -/
theorem isOpen_chartOverlap (γ δ : ι) : IsOpen (chartOverlap (C.ψ γ) (C.ψ δ)) :=
  (C.ψ γ).isOpen_inter_preimage_symm (C.ψ δ).open_source

/-- A system overlaps itself in its whole domain. -/
theorem chartOverlap_self (γ : ι) : chartOverlap (C.ψ γ) (C.ψ γ) = (C.ψ γ).target :=
  inter_eq_left.2 fun _ hx => (C.ψ γ).map_target hx

/-- A system changes to itself by the identity. -/
theorem chartChange_self (γ : ι) {x : Coord} (hx : x ∈ (C.ψ γ).target) :
    chartChange (C.ψ γ) (C.ψ γ) x = x :=
  (C.ψ γ).right_inv hx

/-- A change of coordinates carries overlaps to overlaps. -/
theorem mapsTo_chartChange (γ δ : ι) :
    MapsTo (chartChange (C.ψ γ) (C.ψ δ)) (chartOverlap (C.ψ γ) (C.ψ δ))
      (chartOverlap (C.ψ δ) (C.ψ γ)) := by
  intro x hx
  refine ⟨(C.ψ δ).map_source hx.2, ?_⟩
  show (C.ψ δ).symm (C.ψ δ ((C.ψ γ).symm x)) ∈ (C.ψ γ).source
  rw [(C.ψ δ).left_inv hx.2]
  exact (C.ψ γ).map_target hx.1

/-- The point with changed coordinates is the same. -/
theorem symm_chartChange {γ δ : ι} {x : Coord} (hx : x ∈ chartOverlap (C.ψ γ) (C.ψ δ)) :
    (C.ψ δ).symm (chartChange (C.ψ γ) (C.ψ δ) x) = (C.ψ γ).symm x :=
  (C.ψ δ).left_inv hx.2

/-- The changes of coordinates compose. -/
theorem chartChange_trans (γ δ ε : ι) {x : Coord} (hx : x ∈ chartOverlap (C.ψ γ) (C.ψ δ))
    (hx' : chartChange (C.ψ γ) (C.ψ δ) x ∈ chartOverlap (C.ψ δ) (C.ψ ε)) :
    x ∈ chartOverlap (C.ψ γ) (C.ψ ε) ∧ chartChange (C.ψ γ) (C.ψ ε) x =
      chartChange (C.ψ δ) (C.ψ ε) (chartChange (C.ψ γ) (C.ψ δ) x) := by
  refine ⟨⟨hx.1, ?_⟩, ?_⟩
  · show (C.ψ γ).symm x ∈ (C.ψ ε).source
    rw [← C.symm_chartChange hx]
    exact hx'.2
  · exact congrArg (C.ψ ε) (C.symm_chartChange hx).symm

/-- The changes of coordinates are smooth. -/
theorem contDiffOn_chartChange (γ δ : ι) :
    ContDiffOn ℝ ∞ (chartChange (C.ψ γ) (C.ψ δ)) (chartOverlap (C.ψ γ) (C.ψ δ)) :=
  ((C.smooth δ).contMDiffOn.comp ((C.smooth γ).contMDiffOn_symm.mono inter_subset_left)
    fun _ hx => hx.2).contDiffOn

/-- The changes of coordinates preserve the orientation. -/
theorem det_jac_pos (γ δ : ι) {x : Coord} (hx : x ∈ chartOverlap (C.ψ γ) (C.ψ δ)) :
    0 < (jac (chartChange (C.ψ γ) (C.ψ δ)) x).det :=
  (C.positive γ).det_jac_pos (C.positive δ) (C.smooth γ) (C.smooth δ) hx.1 hx.2

open scoped Classical in
/-- The function `δ` of the partition in the coordinates `γ`, zero outside the domain. -/
def partition (γ δ : ι) (x : Coord) : ℝ :=
  if x ∈ (C.ψ γ).target then C.ρ δ ((C.ψ γ).symm x) else 0

/-- The partition is not negative. -/
theorem partition_nonneg (γ δ : ι) (x : Coord) : 0 ≤ C.partition γ δ x := by
  unfold partition
  split_ifs
  exacts [C.ρ_nonneg δ _, le_rfl]

/-- The partition is smooth in every system. -/
theorem contDiffOn_partition (γ δ : ι) :
    ContDiffOn ℝ ∞ (C.partition γ δ) (C.ψ γ).target :=
  (((C.ρ_smooth δ).comp_contMDiffOn (C.smooth γ).contMDiffOn_symm).congr fun _ hx => if_pos hx).contDiffOn

/-- The functions of the partition vanish off their systems. -/
theorem partition_eq_zero (γ δ : ι) {x : Coord} (hx : x ∈ (C.ψ γ).target)
    (hx' : x ∉ chartOverlap (C.ψ γ) (C.ψ δ)) : C.partition γ δ x = 0 :=
  (if_pos hx).trans
    (image_eq_zero_of_notMem_tsupport fun h => hx' ⟨hx, (C.ρ_support δ h).1⟩)

/-- The coordinates of the functions of the partition agree. -/
theorem partition_trans (γ δ ε : ι) {x : Coord} (hx : x ∈ chartOverlap (C.ψ γ) (C.ψ δ)) :
    C.partition γ ε x = C.partition δ ε (chartChange (C.ψ γ) (C.ψ δ) x) := by
  rw [partition, partition, if_pos hx.1, if_pos (C.mapsTo_chartChange γ δ hx).1,
    C.symm_chartChange hx]

/-- The partition adds up to one. -/
theorem sum_partition (γ : ι) {x : Coord} (hx : x ∈ (C.ψ γ).target) :
    ∑ δ, C.partition γ δ x = 1 := by
  simp only [partition, if_pos hx, C.ρ_sum]

variable [CompactSpace M]

/-- A function of the partition vanishes in its own system off a compact part of its inner
box. -/
theorem exists_isCompact_partition_support (γ : ι) :
    ∃ K ⊆ openBox (C.lo γ) (C.hi γ), IsCompact K ∧ ∀ x ∉ K, C.partition γ γ x = 0 := by
  refine ⟨C.ψ γ '' tsupport (C.ρ γ), ?_, ?_, fun x hx => ?_⟩
  · exact image_subset_iff.2 fun p hp => (C.ρ_support γ hp).2
  · exact (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((C.ψ γ).continuousOn.mono fun p hp => (C.ρ_support γ hp).1)
  · unfold partition
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport fun hp => hx ⟨_, hp, (C.ψ γ).right_inv h⟩
    · rfl

/-- A function of the partition has its support in its inner box. -/
theorem tsupport_partition_subset (γ : ι) :
    tsupport (C.partition γ γ) ⊆ openBox (C.lo γ) (C.hi γ) := by
  obtain ⟨K, hKb, hK, h0⟩ := C.exists_isCompact_partition_support γ
  refine (closure_minimal (fun x hx => ?_) hK.isClosed).trans hKb
  by_contra h
  exact hx (h0 x h)

/-- A function of the partition is smooth in its own coordinates, extended by zero. -/
theorem contDiff_partition (γ : ι) : ContDiff ℝ ∞ (C.partition γ γ) := by
  obtain ⟨K, hKb, hK, h0⟩ := C.exists_isCompact_partition_support γ
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ K
  · refine (C.contDiffOn_partition γ γ).contDiffAt ((C.ψ γ).open_target.mem_nhds
      (C.outer_subset γ ?_))
    exact openBox_subset_Icc _ _
      (Icc_subset_openBox (C.lo'_lt γ) (C.hi_lt γ) (openBox_subset_Icc _ _ (hKb hx)))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h0 y hy

end Charts

end Gauge.CylinderDecay

end
