/-
The legs of the star of a marking in two charts of its piece.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LegOrder
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LowerStar

/-!
# The legs of a star in two charts

Two charts of a piece which draw the edges of a marking below, and the same edge from the outer
circle, draw each edge from the same circle.

## Main result

* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_legs`
-/

open scoped Manifold ContDiff
open Metric Set Jordan Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P : Set S} {M : Marking X} {R : ℝ} {a : Finset ℂ} {φ φ' : ℂ → S} {A : Set S}
  {L : ℂ → Set ℂ} {p v w : ℂ} {s : Set ℂ}

/-- A connected set over a leg of a star meets the circles only in the end of the leg. -/
theorem IsLowerStar.eq_of_mem (hL : IsLowerStar R a L p) (h : IsRowDisc R a)
    (hC : IsCutSystem I C P) (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ)
    (hv : v ∈ vertices R a) (hs : s ⊆ holedDisc R a) (hsc : IsPreconnected s)
    (he : φ '' s = φ '' L v) (hw : w ∈ s) (hwo : w ∉ openHoledDisc R a) : w = v := by
  have hvD := vertices_subset_holedDisc h.mem h.half_lt
  have hvo := fun v hv => (vertex_bounds (p := v) h.mem h.half_lt hv).2.2
  have hfin : (vertices R a \ {v}).Finite := ((a.finite_toSet.image _).insert _).subset sdiff_subset
  have hcov : s ⊆ L v ∪ vertices R a \ {v} := fun z hz => by
    obtain ⟨y, hy, hyz⟩ := he.subset (mem_image_of_mem φ hz)
    by_cases hyv : y = v
    · have hzo : z ∉ openHoledDisc R a := fun hzo => hvo v hv (mem_open_of_apply_mem hφ (hvD hv)
        (hyv ▸ hyz ▸ mem_image_of_mem φ hzo))
      have hzv := hC.mem_vertices (by linarith [h.half_lt]) hφ (hs hz) hzo
        (hyz ▸ hyv ▸ hφ.2.2.2.2.2 hv)
      by_cases e : z = v
      · exact .inl (e ▸ (hL.isArc v hv).right_mem)
      · exact .inr ⟨hzv, e⟩
    · have hyo := (hL.subset v hv ⟨hy, hyv⟩).1
      exact .inl (hφ.2.1 hyo (mem_open_of_apply_mem hφ (hs hz) (hyz ▸ mem_image_of_mem φ hyo))
        hyz ▸ hy)
  have hpv := hL.isArc v hv
  have hpo := (hL.subset v hv ⟨hpv.left_mem, hpv.ne⟩).1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hsc _ _ hpv.isClosed hfin.isClosed hcov
    (eq_empty_of_forall_notMem fun z hz => hvo z hz.2.2.1 (hL.subset v hv ⟨hz.2.1, hz.2.2.2⟩).1)
    with h' | h'
  · exact by_contra fun hwv => hwo (hL.subset v hv ⟨h' hw, hwv⟩).1
  · obtain ⟨z, hz, hzp⟩ := he.superset (mem_image_of_mem φ hpv.left_mem)
    exact absurd (mem_open_of_apply_mem hφ (hs hz) (hzp ▸ mem_image_of_mem φ hpo)) (hvo z (h' hz).1)

/-- The leg to the outer circle is the edge drawn from there. -/
theorem IsLowerChart.image_eq_of_isRoot (h : IsLowerChart M R a φ) (hL : IsLowerStar R a L p)
    (hLe : seamsIn M.edges (φ '' openHoledDisc R a) = (fun v => φ '' L v) '' vertices R a)
    (hAM : A ∈ M.edges) (hA : IsRoot R a φ A) : φ '' L (-R * Complex.I) = A := by
  have hφ := h.isPieceChart
  obtain ⟨s, hs, hsc, hRs, rfl⟩ := hA
  have hAU : φ '' s ∈ seamsIn M.edges (φ '' openHoledDisc R a) := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hzr⟩ := M.edge_meets _ hAM
    refine ⟨hAM, φ z, mem_image_of_mem φ hz, mem_image_of_mem φ ?_⟩
    refine (mem_openHoledDisc_or_mem_circle (hs hz).1).resolve_right fun ⟨K, hK, hzK⟩ => ?_
    rcases (hφ.2.2.2.2.1 K hK).2 with hc | ⟨y, -, hy⟩
    · exact hzr (.inr ⟨_, hc, mem_image_of_mem φ hzK⟩)
    · exact hzr (.inl (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hzK)))
  obtain ⟨v, hv, hvA⟩ := hLe.subset hAU
  rw [← hvA, hL.eq_of_mem h.isRowDisc (isCutSystem M) hφ hv (fun z hz => (hs hz).1) hsc hvA.symm hRs
    (vertex_bounds h.isRowDisc.mem h.isRowDisc.half_lt (mem_insert _ _)).2.2]

/-- **The legs of a star in two charts.**  Two charts of a piece which draw the edges below, and the
same edge from the outer circle, differ by a map which carries each leg to the leg with the same
end. -/
theorem IsLowerChart.exists_legs (h : IsLowerChart M R a φ) (h' : IsLowerChart M R a φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R a) (hAM : A ∈ M.edges)
    (hA : IsRoot R a φ A) (hA' : IsRoot R a φ' A) :
    ∃ (ρ : ℂ → ℂ) (L L' : ℂ → Set ℂ) (p p' : ℂ), ContinuousOn ρ (holedDisc R a) ∧
      BijOn ρ (holedDisc R a) (holedDisc R a) ∧ BijOn ρ (openHoledDisc R a) (openHoledDisc R a) ∧
      EqOn (φ' ∘ ρ) φ (holedDisc R a) ∧
      (∀ z ∈ openHoledDisc R a, IsOrientationPreservingAt ρ z) ∧ IsLowerStar R a L p ∧
      IsLowerStar R a L' p' ∧
      seamsIn M.edges (φ '' openHoledDisc R a) = (fun v => φ '' L v) '' vertices R a ∧
      ∀ v ∈ vertices R a, ρ '' L v = L' v := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  have hR := h.isRowDisc
  have hφ := h.isPieceChart
  have hφ' := h'.isPieceChart
  have hC := isCutSystem M
  have hvD := vertices_subset_holedDisc hR.mem hR.half_lt
  have hvo := fun v hv => (vertex_bounds (p := v) hR.mem hR.half_lt hv).2.2
  obtain ⟨ρ, hc, hb, hbo, he⟩ := exists_chartChange hR hR hφ' hφ hU.symm
  obtain ⟨L, p, hL, hLe⟩ := h.exists_isLowerStar
  obtain ⟨L', p', hL', hLe'⟩ := h'.exists_isLowerStar
  have ho : ∀ z ∈ openHoledDisc R a, IsOrientationPreservingAt ρ z := fun z hz => by
    have hopen := BordismPresentation.isOpen_openHoledDisc R a
    refine (BordismPresentation.preservesOrientationAt_comp_iff
      (hφ'.2.2.2.1 _ (hbo.mapsTo hz)) hopen (hc.mono (BordismPresentation.openHoledDisc_subset R a))
      hbo.injOn hz).1 ((hφ.2.2.2.1 z hz).congr ?_)
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (he (BordismPresentation.openHoledDisc_subset R a hw)).symm
  have hvo' : ∀ v ∈ vertices R a, ρ v ∉ openHoledDisc R a := fun v hv hv' => by
    obtain ⟨z, hz, hzv⟩ := hbo.surjOn hv'
    exact hvo v hv (hb.injOn (BordismPresentation.openHoledDisc_subset R a hz) (hvD hv) hzv ▸ hz)
  -- the map carries legs to legs
  have hleg : ∀ v ∈ vertices R a, ρ v ∈ vertices R a ∧ ρ '' L v = L' (ρ v) := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := hLe'.subset (hU ▸ hLe.superset (mem_image_of_mem _ hv))
    have hLD := hL.subset_lowerHalf hR hv
    have hLD' := hL'.subset_lowerHalf hR hw
    have himg : φ' '' (ρ '' L v) = φ '' L v := by
      rw [← image_comp]
      exact (he.mono fun z hz => (hLD hz).1).image_eq
    have hinj : ∀ y ∈ holedDisc R a, ∀ z ∈ openHoledDisc R a, φ' y = φ' z → y = z :=
      fun y hy z hz e => hφ'.2.1 (mem_open_of_apply_mem hφ' hy (e ▸ mem_image_of_mem φ' hz)) hz e
    have hρw : ρ v = w := hL'.eq_of_mem hR hC hφ' hw (image_subset_iff.2 fun z hz =>
      hb.mapsTo (hLD hz).1) ((hL.isArc v hv).isConnected.isPreconnected.image ρ
        (hc.mono fun z hz => (hLD hz).1)) (himg.trans hwv.symm)
      (mem_image_of_mem ρ (hL.isArc v hv).right_mem) (hvo' v hv)
    subst hρw
    refine ⟨hw, Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · exact hxv ▸ (hL'.isArc _ hw).right_mem
      · obtain ⟨y, hy, hyx⟩ := hwv.superset (mem_image_of_mem φ hx)
        exact hinj y (hLD' hy).1 (ρ x) (hbo.mapsTo (hL.subset v hv ⟨hx, hxv⟩).1)
          (hyx.trans (he (hLD hx).1).symm) ▸ hy
    · by_cases hyv : y = ρ v
      · exact hyv ▸ mem_image_of_mem ρ (hL.isArc v hv).right_mem
      · obtain ⟨z, hz, hzy⟩ := himg.superset (hwv.subset (mem_image_of_mem φ' hy))
        obtain ⟨x, hx, rfl⟩ := hz
        exact hinj (ρ x) (hb.mapsTo (hLD hx).1) y (hL'.subset _ hw ⟨hy, hyv⟩).1 hzy ▸
          mem_image_of_mem ρ hx
  -- the leg of the root ends at the outer circle in both charts
  have hv₀ : -R * Complex.I ∈ vertices R a := mem_insert _ _
  have h₀ : ρ (-R * Complex.I) = -R * Complex.I := by
    refine hL'.eq_of_mem hR hC hφ' hv₀ (s := L' (ρ (-R * Complex.I)))
      (fun z hz => (hL'.subset_lowerHalf hR (hleg _ hv₀).1 hz).1)
      (hL'.isArc _ (hleg _ hv₀).1).isConnected.isPreconnected ?_
      (hL'.isArc _ (hleg _ hv₀).1).right_mem (hvo' _ hv₀)
    rw [h'.image_eq_of_isRoot hL' hLe' hAM hA', ← h.image_eq_of_isRoot hL hLe hAM hA,
      ← (hleg _ hv₀).2, ← image_comp]
    exact (he.mono fun z hz => (hL.subset_lowerHalf hR hv₀ hz).1).image_eq
  refine ⟨ρ, L, L', p, p', hc, hb, hbo, he, ho, hL, hL', hLe, fun v hv => ?_⟩
  have hpo := (hL.subset v hv ⟨(hL.isArc v hv).left_mem, (hL.isArc v hv).ne⟩).1
  rw [(hleg v hv).2, hL.eq_of_image hR hL' hb.injOn (ho p hpo) (fun v hv => (hleg v hv).1)
    (fun v hv => (hleg v hv).2) hv₀ h₀ hv]

/-- Two charts which draw the edges below, and the same edge from the outer circle, draw each edge
from the same circle. -/
theorem IsLowerChart.eq_of_image_eq (h : IsLowerChart M R a φ) (h' : IsLowerChart M R a φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R a) (hAM : A ∈ M.edges)
    (hA : IsRoot R a φ A) (hA' : IsRoot R a φ' A) {s' : Set ℂ} (hs : s ⊆ holedDisc R a)
    (hsc : IsPreconnected s) (hs' : s' ⊆ holedDisc R a) (hsc' : IsPreconnected s')
    (he : φ '' s = φ' '' s') (hsM : φ '' s ∈ seamsIn M.edges (φ '' openHoledDisc R a))
    (hv : v ∈ vertices R a) (hvs : v ∈ s) (hw : w ∈ vertices R a) (hws : w ∈ s') : v = w := by
  obtain ⟨ρ, L, L', p, p', -, -, -, hρ, -, hL, hL', hLe, hleg⟩ := h.exists_legs h' hU hAM hA hA'
  have hR := h.isRowDisc
  have hvo := fun v hv => (vertex_bounds (p := v) hR.mem hR.half_lt hv).2.2
  obtain ⟨u, hu, e⟩ := hLe.subset hsM
  have e' : φ' '' L' u = φ '' L u := by
    rw [← hleg u hu, ← image_comp]
    exact (hρ.mono fun z hz => (hL.subset_lowerHalf hR hu hz).1).image_eq
  exact (hL.eq_of_mem hR (isCutSystem M) h.isPieceChart hu hs hsc e.symm hvs (hvo v hv)).trans
    (hL'.eq_of_mem hR (isCutSystem M) h'.isPieceChart hu hs' hsc' (he.symm.trans (e.symm.trans
      e'.symm)) hws (hvo w hw)).symm

end FurtherTheorems.MaximalMarkings
