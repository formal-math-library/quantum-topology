/-
Decorated cobordisms over the disc as a region of the plane.
-/
import Canon.Khovanov.Mutation.Embedded
import Canon.Lemmas.Khovanov.MarkedRegion.Disc

/-!
# Decorated cobordisms over the disc

If the region is the closed unit disc, its curves and its decorated cobordisms are those in the disc
and in the solid cylinder.

## Main definitions and results

* `Supplements.MarkedRegion.IsDisc R P`: the region is the disc with the marked points `P`.
* `Supplements.MarkedRegion.IsDisc.isSmoothing_iff`: the curves.
* `Supplements.MarkedRegion.IsDisc.equiv`: the decorated cobordisms.
-/

open Set Filter Topology Metric BarNatan BarNatan.CylinderCobordism ComparisonTheorems

noncomputable section

namespace Supplements.MarkedRegion

variable {R : MarkedRegion} {P : Set ℂ} {O O' : R.Curve}

/-- The region `R` is the closed unit disc with the marked points `P`. -/
structure IsDisc (R : MarkedRegion) (P : Set ℂ) : Prop where
  carrier_eq : R.carrier = closedBall 0 1
  marked_eq : (R.marked : Set ℂ) = P

namespace IsDisc

variable (h : R.IsDisc P)
include h

/-- The boundary of the disc is the unit circle. -/
theorem frontier_eq : frontier R.carrier = sphere 0 1 := by
  rw [h.carrier_eq, frontier_closedBall _ one_ne_zero]

/-- The curves are the properly embedded curves in the disc. -/
theorem isSmoothing (O : R.Curve) : IsSmoothing P O.carrier := by
  have hO := O.isNeatAt
  rw [h.carrier_eq] at hO
  refine ⟨h.marked_eq ▸ R.marked.finite_toSet, O.isCompact, fun p hp => ?_,
    fun p hp => isNeatAt_closedBall_iff.1 (hO p hp), ?_⟩
  · obtain ⟨g, -, hg, -⟩ := hO p hp
    exact (hg.self_of_nhds.1 hp).1
  · rw [← h.frontier_eq, O.inter_frontier, h.marked_eq]

/-- The properly embedded curves in the disc are curves. -/
def curve {T : Set ℂ} (hT : IsSmoothing P T) : R.Curve :=
  ⟨T, hT.2.1, fun p hp => h.carrier_eq ▸ isNeatAt_closedBall_iff.2 (hT.2.2.2.1 p hp),
    by rw [h.frontier_eq, h.marked_eq, hT.2.2.2.2]⟩

/-- A decorated cobordism over the disc as one in the solid cylinder. -/
def toEmbedded (S : DecoratedCobordism O O') :
    WehrliEmbedded.DecoratedCobordism P O.carrier O'.carrier where
  surface := S.surface
  dots := S.dots
  isCobordism := by
    obtain ⟨ε, hε, hε1, hbot, htop⟩ := S.exists_levels
    have hO := h.isSmoothing O
    have hO' := h.isSmoothing O'
    have hS := S.isNeatAt
    rw [h.carrier_eq] at hS
    have hneat : IsNeatSurface S.surface := fun p hp => by
      rcases lt_or_ge p.2 ε with hp0 | hp0
      · refine EmbeddedCob3.exists_chart_of_isNeatCurve hO.2.2.2.1 (p := p)
          ((hbot _ _ hp0.le).1.1 hp).1 (a := p.2 - 1) (b := ε) ⟨by linarith, hp0⟩ fun q hq => ?_
        rw [(hbot q.1 q.2 hq.2.le).1, mem_Icc, and_iff_left (hq.2.le.trans hε1.le)]
      rcases lt_or_ge (1 - ε) p.2 with hp1 | hp1
      · refine EmbeddedCob3.exists_chart_of_isNeatCurve hO'.2.2.2.1 (p := p)
          ((htop _ _ hp1.le).1.1 hp).1 (a := 1 - ε) (b := p.2 + 1) ⟨hp1, by linarith⟩ fun q hq => ?_
        rw [(htop q.1 q.2 hq.1.le).1, mem_Icc, and_iff_right (by linarith [hq.1] : 0 ≤ q.2)]
      · have hp2 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨hε.trans_le hp0, hp1.trans_lt (by linarith)⟩
        exact (isNeatAt_closedBall_prod_iff hp2).1 (hS p hp hp2)
    refine ⟨hO, hO', S.isCompact, fun p hp => ?_, hneat, fun z => ?_, fun z => ?_, fun z t hz => ?_⟩
    · obtain ⟨U, g, -, hpU, -, -, hU⟩ := hneat p hp
      exact (hU.subset ⟨hp, hpU⟩).2.1
    · rw [(hbot z 0 hε.le).1, and_iff_left le_rfl]
    · rw [(htop z 1 (by linarith)).1, and_iff_left le_rfl]
    · have h1 := Set.ext_iff.1 S.inter_wall (z, t)
      rwa [h.frontier_eq, h.marked_eq, mem_inter_iff, and_iff_left ⟨mem_sphere_zero_iff_norm.2 hz,
        mem_univ t⟩, mem_prod] at h1
  isVertical := by
    obtain ⟨ε, hε, hε1, hbot, htop⟩ := S.exists_levels
    refine ⟨ε, hε, fun z t => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
    · rw [(hbot z t h1.le).1, (hbot z 0 hε.le).1, and_iff_left h0, and_iff_left le_rfl]
    · rw [(htop z t h0.le).1, (htop z 1 (by linarith)).1, and_iff_left h1, and_iff_left le_rfl]
  finite_dots := S.finite_dots
  dots_subset := by
    rw [solidCylinder, interior_prod_eq, interior_Icc, ← h.carrier_eq]
    exact S.dots_subset

/-- The decorated cobordisms in the solid cylinder are decorated cobordisms over the disc. -/
theorem isDecoratedCobordism (S : WehrliEmbedded.DecoratedCobordism P O.carrier O'.carrier) :
    IsDecoratedCobordism O O' S.surface S.dots := by
  refine ⟨S.isCobordism.2.2.1, fun p hp hp2 => ?_, ?_, ?_, S.finite_dots, ?_⟩
  · rw [h.carrier_eq]
    exact (isNeatAt_closedBall_prod_iff hp2).2 (S.isCobordism.2.2.2.2.1 p hp)
  · obtain ⟨ε, hε, hε1, hbot, htop, -⟩ := S.exists_levels
    have hmem : ∀ p ∈ S.surface, p.2 ∈ Icc (0 : ℝ) 1 := fun p hp => (S.surface_subset hp).2
    refine ⟨ε, hε, fun z t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · by_cases h0 : 0 ≤ t
      · rw [hbot z t h0 ht.le, and_iff_left h0]
      · exact iff_of_false (fun h' => h0 (hmem _ h').1) fun h' => h0 h'.2
    · by_cases h1 : t ≤ 1
      · rw [htop z t ht.le h1, and_iff_left h1]
      · exact iff_of_false (fun h' => h1 (hmem _ h').2) fun h' => h1 h'.2
  · ext ⟨z, t⟩
    rw [h.frontier_eq, h.marked_eq, mem_inter_iff, mem_prod, mem_prod, mem_sphere_zero_iff_norm,
      and_iff_left (mem_univ t)]
    constructor
    · rintro ⟨h1, h2⟩
      exact (S.isCobordism.2.2.2.2.2.2.2 z t h2).1 h1
    · intro h1
      have hz : ‖z‖ = 1 := by
        have h2 := S.isCobordism.1.2.2.2.2.superset h1.1
        exact mem_sphere_zero_iff_norm.1 h2.2
      exact ⟨(S.isCobordism.2.2.2.2.2.2.2 z t hz).2 h1, hz⟩
  · have h1 := S.dots_subset
    rwa [solidCylinder, interior_prod_eq, interior_Icc, ← h.carrier_eq] at h1

/-- A decorated cobordism in the solid cylinder as one over the disc. -/
def ofEmbedded (S : WehrliEmbedded.DecoratedCobordism P O.carrier O'.carrier) :
    DecoratedCobordism O O' :=
  ⟨(S.surface, S.dots), h.isDecoratedCobordism S⟩

end IsDisc

end Supplements.MarkedRegion

end
