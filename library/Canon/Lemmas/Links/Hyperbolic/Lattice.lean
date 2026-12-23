/-
Discrete groups of hyperbolic isometries and the volume of their orbit spaces.
-/
import Canon.Lemmas.Agreement.Mostow.HaarQuotient
import Canon.Lemmas.Links.Hyperbolic.Covolume
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.MeasureTheory.FiniteCovolume
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Finite covolume and the volume of the orbit space

A group of isometries of hyperbolic space is discrete if and only if it acts properly
discontinuously, and a discrete group without torsion acts freely. A discrete group has finite
covolume if its orbit space has finite volume, and conversely if it acts freely.

## Main results

* `Published.Hyperbolic.discreteTopology_iff`: discrete groups act properly discontinuously.
* `Published.Hyperbolic.hasFiniteCovolume_of_hyperbolicVolume_lt_top` and
  `exists_hyperbolicVolume_lt_top`: finite covolume by the volume of the orbit space.
-/

noncomputable section

open Hyperbolic MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Published.Hyperbolic

variable {n : ℕ}

local instance : MeasurableSpace (HalfSpaceModel n) := borel _

local instance : BorelSpace (HalfSpaceModel n) := ⟨rfl⟩

local instance : TopologicalSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
  IsometryEquiv.compactOpenTopology _ _

/-- A group of isometries of hyperbolic space is discrete if and only if it acts properly
discontinuously. -/
theorem discreteTopology_iff (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    DiscreteTopology Γ ↔ ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) := by
  have := IsometryEquiv.isTopologicalGroup_compactOpen (HalfSpaceModel n)
  have := IsometryEquiv.t2Space_compactOpen (X := HalfSpaceModel n)
  let o : HalfSpaceModel n := point 0 1 one_pos
  constructor
  · intro hd
    rw [Subgroup.properlyDiscontinuousSMul_iff]
    intro K L hK hL
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall o
    obtain ⟨s, hs⟩ := hL.isBounded.subset_closedBall o
    have h1 : IsCompact ((Subtype.val : Γ → _) ⁻¹' {g | dist (g o) o ≤ r + s}) :=
      (Subgroup.isClosed_of_discrete (H := Γ)).isClosedEmbedding_subtypeVal.isCompact_preimage
        (IsometryEquiv.isCompact_setOf_dist_le o _)
    refine (h1.finite_of_discrete.image Subtype.val).subset ?_
    rintro g ⟨hg, _, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    have h2 : dist (g o) (g x) ≤ r := by
      rw [g.dist_eq, dist_comm]
      exact hr hx
    exact (dist_triangle _ (g x) _).trans (add_le_add h2 (hs hy))
  · intro hp
    have h1 := ((Subgroup.properlyDiscontinuousSMul_iff Γ).1 hp (isCompact_closedBall o 1)
      (isCompact_closedBall o 1)).preimage (Subtype.val_injective (p := (· ∈ Γ))).injOn
    set V : Set Γ := {γ | dist (γ.1 o) o < 1}
    have hV : V.Finite := h1.subset fun γ (hγ : dist (γ.1 o) o < 1) =>
      ⟨γ.2, γ.1 o, ⟨o, mem_closedBall_self zero_le_one, rfl⟩, mem_closedBall.2 hγ.le⟩
    have hVo : IsOpen V := isOpen_lt (((IsometryEquiv.continuous_eval_compactOpen _ o).comp
      continuous_subtype_val).dist continuous_const) continuous_const
    refine discreteTopology_of_isOpen_singleton_one ?_
    have h2 : ({1} : Set Γ) = V \ (V \ {1}) := by
      rw [sdiff_sdiff_right_self, eq_comm, inter_eq_right, singleton_subset_iff]
      exact (dist_self o).trans_lt one_pos
    rw [h2]
    exact hVo.sdiff (hV.subset sdiff_subset).isClosed

/-- A torsion-free discrete group acts freely. -/
theorem eq_one_of_apply_eq {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    [ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)]
    (h : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1) {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hγ : γ ∈ Γ)
    {x : HalfSpaceModel n} (hx : γ x = x) : γ = 1 := by
  refine h γ hγ ?_
  have h1 : IsOfFinOrder (⟨γ, hγ⟩ : Γ) := by
    refine finite_powers.1 ((ProperlyDiscontinuousSMul.finite_stabilizer' Γ x).subset ?_)
    rintro _ ⟨k, rfl⟩
    exact (MulAction.stabilizer Γ x).pow_mem (x := ⟨γ, hγ⟩) hx k
  exact Submonoid.isOfFinOrder_coe.2 h1

/-- A discrete subgroup of a unimodular group has finite covolume if and only if a given fundamental
domain has finite Haar measure. -/
theorem hasFiniteCovolume_iff_measure_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {F : Set G} (hF : IsFundamentalDomain Γ.op F μ) :
    Γ.HasFiniteCovolume ↔ μ F < ∞ := by
  let _ : MeasurableSpace (G ⧸ Γ) := borel _
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  rw [← RefAgreement.Mostow.exists_finite_smulInvariantMeasure_iff Γ μ hF]
  exact ⟨fun ⟨_, ν, h0, hf, hi⟩ => ⟨ν, h0, hf.measure_univ_lt_top, hi⟩,
    fun ⟨ν, h0, hf, hi⟩ => ⟨Subgroup.isClosed_of_discrete, ν, h0, ⟨hf⟩, hi⟩⟩

/-- A discrete group of isometries of hyperbolic space has finite covolume if a set of finite volume
meets each of its orbits. -/
theorem hasFiniteCovolume_of_hyperbolicVolume_lt_top
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} [DiscreteTopology Γ]
    {D : Set (HalfSpaceModel n)} (hD : hyperbolicVolume D < ∞) (hcov : ∀ x, ∃ γ ∈ Γ, γ x ∈ D) :
    Γ.HasFiniteCovolume := by
  have := IsometryEquiv.isTopologicalGroup_compactOpen (HalfSpaceModel n)
  have := IsometryEquiv.secondCountableTopology_compactOpen (HalfSpaceModel n)
  have := IsometryEquiv.locallyCompactSpace_compactOpen (X := HalfSpaceModel n)
  have := IsometryEquiv.t2Space_compactOpen (X := HalfSpaceModel n)
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  let _ : MeasurableSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := borel _
  have : BorelSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := ⟨rfl⟩
  let μ : Measure (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := Measure.haar
  have := isMulRightInvariant_of_closure_eq_top closure_involutions μ
  let o : HalfSpaceModel n := point 0 1 one_pos
  obtain ⟨c, -, hct, hc⟩ := exists_measure_setOf_symm_mem μ o
  obtain ⟨F, hF, hFu⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem (G := Γ.op)
    (E := HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (Γ.isQuotientCoveringMap ⟨inferInstance⟩).disjoint
  have hev : Continuous fun g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => g.symm o :=
    (IsometryEquiv.continuous_eval_compactOpen _ o).comp continuous_inv
  have hDm : MeasurableSet {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
      g.symm o ∈ toMeasurable (volumeMeasure n) D} :=
    hev.measurable (measurableSet_toMeasurable _ _)
  rw [hasFiniteCovolume_iff_measure_lt_top Γ μ (.mk' hF.nullMeasurableSet hFu)]
  refine (measure_le_of_forall_disjoint_of_covers (G := Γ.op) hF (fun γ hγ => ?_) hDm
    fun g => ?_).trans_lt ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hγx
    exact hγ ((hFu x).unique hγx (by rwa [one_smul]))
  · obtain ⟨γ, hγ, hx⟩ := hcov (g.symm o)
    exact ⟨⟨MulOpposite.op γ⁻¹, Γ.inv_mem hγ⟩, subset_toMeasurable _ _ hx⟩
  · rw [hc _ (measurableSet_toMeasurable _ _), ← volumeMeasure_apply, measure_toMeasurable,
      volumeMeasure_apply]
    exact ENNReal.mul_lt_top hct.lt_top hD

/-- If a group that acts freely and properly discontinuously has finite covolume, then a set of
finite volume meets each of its orbits. -/
theorem exists_hyperbolicVolume_lt_top {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    [ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)] (h : ∀ γ ∈ Γ, ∀ x, γ x = x → γ = 1)
    (hΓ : Γ.HasFiniteCovolume) : ∃ D, hyperbolicVolume D < ∞ ∧ ∀ x, ∃ γ ∈ Γ, γ x ∈ D := by
  have := IsometryEquiv.isTopologicalGroup_compactOpen (HalfSpaceModel n)
  have := IsometryEquiv.secondCountableTopology_compactOpen (HalfSpaceModel n)
  have := IsometryEquiv.locallyCompactSpace_compactOpen (X := HalfSpaceModel n)
  have := IsometryEquiv.t2Space_compactOpen (X := HalfSpaceModel n)
  have : ContinuousConstSMul Γ (HalfSpaceModel n) := ⟨fun g => g.1.continuous⟩
  have : DiscreteTopology Γ := (discreteTopology_iff Γ).2 inferInstance
  let _ : MeasurableSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := borel _
  have : BorelSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := ⟨rfl⟩
  let μ : Measure (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := Measure.haar
  have := isMulRightInvariant_of_closure_eq_top closure_involutions μ
  let o : HalfSpaceModel n := point 0 1 one_pos
  obtain ⟨c, hc0, -, hc⟩ := exists_measure_setOf_symm_mem μ o
  obtain ⟨F, hF, hFu⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem (G := Γ)
    (E := HalfSpaceModel n) fun x => by
      obtain ⟨U, hU, hx⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ x
      exact ⟨U, hU, fun g hg => Subtype.ext (h g.1 g.2 x (hx g hg))⟩
  have hE : IsFundamentalDomain Γ.op {g | g.symm o ∈ F} μ := by
    refine .mk' (((IsometryEquiv.continuous_eval_compactOpen _ o).comp
      continuous_inv).measurable hF).nullMeasurableSet fun g => ?_
    obtain ⟨γ, hγ, huniq⟩ := hFu (g.symm o)
    refine ⟨⟨MulOpposite.op γ⁻¹, Γ.inv_mem γ.2⟩, hγ, fun δ hδ => Subtype.ext ?_⟩
    have h1 := huniq ⟨δ.1.unop⁻¹, Γ.inv_mem δ.2⟩ hδ
    rw [← h1]
    exact MulOpposite.unop_injective (inv_inv _).symm
  have hv := (hasFiniteCovolume_iff_measure_lt_top Γ μ hE).1 hΓ
  rw [hc F hF] at hv
  refine ⟨F, ENNReal.lt_top_of_mul_ne_top_right hv.ne hc0, fun x => ?_⟩
  obtain ⟨γ, hγ, -⟩ := hFu x
  exact ⟨γ, γ.2, hγ⟩

end Published.Hyperbolic

end
