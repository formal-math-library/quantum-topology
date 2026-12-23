/-
Charts that exhaust a cellulated manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushData

/-!
# Cell systems of a manifold

A cell system of an oriented three-manifold for a thickened graph consists of a chart of an open
part of the thickened graph containing its core, of slabs, one for each two-cell, attached along
tubes of the graph, and of balls, one for each three-cell, such that every point is either in the
chart, or in the middle of a slab, or in a ball. Radial pushes then move graphs off the axes of the
slabs and off the centres of the balls into the chart.

## Main definitions

* `LatticeConjectures.Skein.thinPart`: the chart together with the middles of the slabs.
* `LatticeConjectures.Skein.slabAxes`, `LatticeConjectures.Skein.ballCentres`: what is removed.
* `LatticeConjectures.Skein.IsCellSystem`: the cell systems.

## Main results

* `LatticeConjectures.Skein.IsCellSystem.isOpen_thinPart`: the thin part is open.
* `LatticeConjectures.Skein.IsCellSystem.mapsTo_ballPush`: the push of the balls carries the
  complement of the centres into the thin part.
* `LatticeConjectures.Skein.IsCellSystem.mapsTo_slabPush`: the push of the slabs carries the thin
  part off the axes into the chart.
-/

open CombinatorialMapB Set RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P ι : Type*}

/-- The chart together with the middle heights of the slabs. -/
def thinPart (chart : ℝ × ℝ × ℝ → M) (Ω : Set (ℝ × ℝ × ℝ)) (slab : P → ℝ × ℝ × ℝ → M) : Set M :=
  chart '' Ω ∪ ⋃ p, slab p '' {q ∈ slabDom | |q.2.2| < 1 / 2}

/-- The axes of the slabs. -/
def slabAxes (slab : P → ℝ × ℝ × ℝ → M) : Set M :=
  ⋃ p, slab p '' (slabDom ∩ {q | planarNorm q = 0})

/-- The centres of the balls. -/
def ballCentres (ball : ι → ℝ × ℝ × ℝ → M) : Set M :=
  ⋃ i, ball i '' (univ ∩ {q | spaceNorm q = 0})

variable {Γ : CombinatorialMapB D V E F}

/-- A cell system of the oriented manifold for the thickened graph `G`: a chart on `Ω`, slabs
that continue the tubes `tube` across `1 < r < 3` and leave the chart inside, and balls. -/
structure IsCellSystem (o : Manifold.Orientation I M) (G : ThickGraph Γ)
    (tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (chart : ℝ × ℝ × ℝ → M)
    (slab : P → ℝ × ℝ × ℝ → M) (ball : ι → ℝ × ℝ × ℝ → M) : Prop where
  chart_isSpaceChart : IsSpaceChart o chart Ω
  subset_region : Ω ⊆ G.region
  core_subset : G.core ⊆ Ω
  slab_family : IsChartFamily o slab slabDom
  slab_annulus : ∀ p, ∀ q ∈ slabDom, 1 < planarNorm q →
    tube p q ∈ Ω ∧ slab p q = chart (tube p q)
  slab_inner : ∀ p, Disjoint (slab p '' {q ∈ slabDom | planarNorm q ≤ 1}) (chart '' Ω)
  tube_core : ∀ p, ∀ q ∈ slabDom, 1 < planarNorm q → tube p q ∉ G.core
  ball_family : IsChartFamily o ball univ
  ball_core : ∀ i, Disjoint (range (ball i)) (chart '' G.core)
  covered : ∀ y, y ∈ thinPart chart Ω slab ∨ ∃ i, y ∈ ball i '' {q | spaceNorm q ≤ 1}

namespace IsCellSystem

variable {o : Manifold.Orientation I M} {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M}
  {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}

/-- The thin part is open. -/
theorem isOpen_thinPart [CompleteSpace E'] (h : IsCellSystem o G tube Ω chart slab ball) :
    IsOpen (thinPart chart Ω slab) :=
  h.chart_isSpaceChart.inverse.1.union <| isOpen_iUnion fun p =>
    ((h.slab_family.isSpaceChart p).mono
      (isOpen_slabDom.inter (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const))
      (sep_subset _ _)).inverse.1

/-- The slabs do not meet the image of the core. -/
theorem slab_disjoint_core (h : IsCellSystem o G tube Ω chart slab ball) (p : P) :
    Disjoint (slab p '' slabDom) (chart '' G.core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨z, hz, hzq⟩
  by_cases hr : planarNorm q ≤ 1
  · exact Set.disjoint_left.1 (h.slab_inner p) (mem_image_of_mem _ ⟨hq, hr⟩)
      ⟨z, h.core_subset hz, hzq⟩
  · obtain ⟨ht, he⟩ := h.slab_annulus p q hq (not_le.1 hr)
    exact h.tube_core p q hq (not_le.1 hr)
      (h.chart_isSpaceChart.injOn ht (h.core_subset hz) (he.symm.trans hzq.symm) ▸ hz)

/-- A point of a slab outside the inner part is a point of the chart. -/
theorem slab_mem_chart (h : IsCellSystem o G tube Ω chart slab ball) (p : P) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ slabDom) (hr : 1 < planarNorm q) : slab p q ∈ chart '' Ω :=
  ⟨tube p q, (h.slab_annulus p q hq hr).1, (h.slab_annulus p q hq hr).2.symm⟩

/-- The push of the balls carries the complement of the centres into the thin part. -/
theorem mapsTo_ballPush (h : IsCellSystem o G tube Ω chart slab ball) :
    MapsTo (chartPush ball univ (ballPush 1)) (ballCentres ball)ᶜ (thinPart chart Ω slab) := by
  intro y hy
  have hout : ∀ {i q}, 1 < spaceNorm q → ball i q ∈ thinPart chart Ω slab := by
    intro i q hq
    refine (h.covered (ball i q)).resolve_right fun ⟨j, z, hz, hzq⟩ => ?_
    obtain rfl : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (h.ball_family.disjoint hne) (mem_image_of_mem _ (mem_univ z))
        (hzq ▸ mem_image_of_mem _ (mem_univ q))
    obtain rfl := (h.ball_family.isSpaceChart j).injOn (mem_univ z) (mem_univ q) hzq
    exact (not_le.2 hq) hz
  by_cases hex : ∃ i, y ∈ ball i '' univ
  · obtain ⟨i, q, -, rfl⟩ := hex
    rw [chartPush_apply h.ball_family _ i (mem_univ q)]
    exact hout (one_lt_spaceNorm_ballPush fun e =>
      hy (mem_iUnion.2 ⟨i, q, ⟨mem_univ q, e⟩, rfl⟩))
  · rw [chartPush_of_notMem fun i hi => hex ⟨i, hi⟩]
    exact (h.covered y).resolve_right fun ⟨i, z, _, hz⟩ => hex ⟨i, z, mem_univ z, hz⟩

/-- The push of the slabs carries the thin part off the axes into the chart. -/
theorem mapsTo_slabPush (h : IsCellSystem o G tube Ω chart slab ball) :
    MapsTo (chartPush slab slabDom (slabPush 1)) (thinPart chart Ω slab \ slabAxes slab)
      (chart '' Ω) := by
  rintro y ⟨hy, hya⟩
  by_cases hex : ∃ p, y ∈ slab p '' slabDom
  · obtain ⟨p, q, hq, rfl⟩ := hex
    rw [chartPush_apply h.slab_family _ p hq]
    have hq0 : 0 < planarNorm q := (planarNorm_nonneg q).lt_of_ne fun e =>
      hya (mem_iUnion.2 ⟨p, q, ⟨hq, e.symm⟩, rfl⟩)
    have hq' := (slabPush_mem (right_mem_Icc.2 zero_le_one) hq hq0.ne').1
    refine h.slab_mem_chart p hq' ?_
    by_cases hr : planarNorm q ≤ 1
    · refine one_lt_planarNorm_slabPush hq0.ne' ?_
      rcases hy with hy | hy
      · exact absurd hy (Set.disjoint_left.1 (h.slab_inner p) (mem_image_of_mem _ ⟨hq, hr⟩))
      · obtain ⟨p', q', ⟨hq1, hq2⟩, he⟩ := mem_iUnion.1 hy
        obtain rfl : p' = p := by
          by_contra hne
          exact Set.disjoint_left.1 (h.slab_family.disjoint hne) (mem_image_of_mem _ hq1)
            (he ▸ mem_image_of_mem _ hq)
        obtain rfl := (h.slab_family.isSpaceChart p').injOn hq1 hq he
        exact hq2.le
    · rw [planarNorm_slabPush (right_mem_Icc.2 zero_le_one) hq0.ne']
      exact lt_add_of_lt_of_nonneg (not_le.1 hr) (mul_nonneg
        (time_mul_heightCut_mem (right_mem_Icc.2 zero_le_one) _).1 (pushWeight_nonneg _))
  · rw [chartPush_of_notMem fun p hp => hex ⟨p, hp⟩]
    refine hy.resolve_right fun hy => ?_
    obtain ⟨p, q, hq, he⟩ := mem_iUnion.1 hy
    exact hex ⟨p, q, hq.1, he⟩

end IsCellSystem

end LatticeConjectures.Skein
