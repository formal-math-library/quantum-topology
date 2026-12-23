/-
Drawn cuts are removed by F-moves.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CircleRemoval
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Distinguished
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.SameChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Turn

/-!
# Drawn cuts and F-moves

A round cut may be drawn around the last holes of a row.  Then an F-move removes it, after a choice
of the distinguished edges.

## Main result

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_isFMove`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N N' : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S}

/-- Different arcs of a star are different edges. -/
theorem IsLowerStar.injOn_image {A : ℂ → Set ℂ} {p : ℂ} (hA : IsLowerStar R a A p)
    (h : IsRowDisc R a) {C : Set (Set S)} {V : Set S} (hφ : IsPieceChart X C V R a φ) :
    InjOn (fun v => φ '' A v) (vertices R a) := by
  intro v hv w hw e
  by_contra hne
  have hvA := hA.isArc v hv
  obtain ⟨z, hz, hzp⟩ := ((hvA.isConnected.isPreconnected.infinite_of_nontrivial
    ⟨p, hvA.left_mem, v, hvA.right_mem, hvA.ne⟩).sdiff (toFinite {p, v})).nonempty
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hzp
  have hzo := (hA.subset v hv ⟨hz, hzp.2⟩).1
  obtain ⟨y, hy, hyz⟩ := Eq.subset e (mem_image_of_mem φ hz)
  have hyo : y ∈ openHoledDisc R a := mem_open_of_apply_mem hφ
    (hA.subset_lowerHalf h hw hy).1 (hyz ▸ mem_image_of_mem φ hzo)
  exact hzp.1 ((hA.inter_eq v hv w hw hne).subset ⟨hz, hφ.2.1 hyo hzo hyz ▸ hy⟩)

/-- **The edge to the outer circle may be distinguished.** -/
theorem IsLowerChart.exists_isDrawnBelow (h : IsLowerChart M R a φ) :
    ∃ M' : Marking X, M'.curves = M.curves ∧ M'.points = M.points ∧ M'.edges = M.edges ∧
      IsDrawnBelow M' R a ∅ {s | -R * Complex.I ∈ s} φ := by
  obtain ⟨A, p, hA, he⟩ := h.exists_isLowerStar
  have hφ := h.isPieceChart
  have hv : -R * Complex.I ∈ vertices R a := mem_insert _ _
  obtain ⟨M', hc, hp, hMe, hMd, hM⟩ := exists_exchange M hφ.2.2.1 ((isPieceStar M
    hφ.2.2.1).exchange (he.symm.subset (mem_image_of_mem _ hv)))
  have hcut : ∀ c ∈ M'.curves, ¬ c ⊆ φ '' openHoledDisc R a := fun c hc' =>
    not_subset_piece (isCutSystem M) hφ.2.2.1 (hc ▸ hc')
  refine ⟨M', hc, hp, edges_eq_of_stars hc fun U hU => ?_,
    exists_isStandardGraph h.isRowDisc.half_lt h.isRowDisc.mem h.isRowDisc.pairwise, ?_,
    by simp, ?_, fun B hB => ?_⟩
  · by_cases hUO : U = φ '' openHoledDisc R a
    · rw [hUO, hMe]
    · exact (hM U (hc ▸ hU) hUO).1
  · rwa [sep_eq_self_iff_mem_true.2 hcut, hc, hp]
  · rw [image_empty, sep_eq_empty_iff_mem_false]
    exact hcut
  · obtain ⟨v, hv', rfl⟩ := (hMe.trans he).subset hB
    refine ⟨A v, hA.subset_lowerHalf h.isRowDisc hv', (hA.isArc v hv').isConnected.isPreconnected,
      rfl, fun hd => ?_, fun hd => ?_⟩
    · have := hA.injOn_image h.isRowDisc hφ hv' hv (hMd.subset ⟨hd, hB.2⟩)
      exact this ▸ (hA.isArc v hv').right_mem
    · have : -R * Complex.I = v := by_contra fun hne => (vertex_bounds h.isRowDisc.mem
        h.isRowDisc.half_lt hv).2.2 (hA.subset v hv' ⟨hd, hne⟩).1
      exact (hMd.symm.subset (by rw [this]; rfl)).1

/-- A cut of a marking is one of each marking with the same cuts, points and edges. -/
theorem IsDrawnCut.congr {M' : Marking X} (h : IsDrawnCut R a φ b r N M)
    (hc : M'.curves = M.curves) (hp : M'.points = M.points) (he : M'.edges = M.edges) :
    IsDrawnCut R a φ b r N M' := by
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨⟨h₁, hc ▸ hp ▸ h₂, he ▸ h₃⟩, h₄, hc ▸ h₅, hp ▸ h₆, he ▸ h₇, h₈⟩

variable [FiniteDimensional ℝ E]

/-- A cut around the last holes is removed by an F-move. -/
theorem IsDrawnCut.exists_isFMove_of_re_lt (h : IsDrawnCut R a φ b r N M)
    (hab : ∀ z ∈ a, z.re < b + r) :
    ∃ N₁ M₁ : Marking X, IsSame N N₁ ∧ IsFMove N₁ M₁ ∧ IsSame M₁ M := by
  obtain ⟨M', hc, hp, he, hM'⟩ := h.isLowerChart.exists_isDrawnBelow
  have h' := h.congr hc hp he
  obtain ⟨N', hN', hag, hNb⟩ := h'.isLowerChart.exists_isDrawnCut_isDrawnBelow h.isRoundCut
    (Or.inl rfl)
  exact ⟨N', M', h'.isSame_of_chart hN', Or.inl ⟨R, a, b, r, φ, hab, hag, hNb, hM'⟩,
    M', Setoid.refl M', hc, hp, he⟩

/-- **Drawn cuts are removed by F-moves**, up to isotopy and the choice of the distinguished
edges. -/
theorem IsDrawnCut.exists_isFMove (h : IsDrawnCut R a φ b r N M) :
    ∃ N₁ M₁ : Marking X, IsSame N N₁ ∧ IsFMove N₁ M₁ ∧ IsSame M₁ M := by
  by_cases hab : ∀ z ∈ a, z.re < b + r
  · exact h.exists_isFMove_of_re_lt hab
  push Not at hab
  obtain ⟨q, hq, hmin⟩ := (a.filter fun z => b + r ≤ z.re).exists_min_image Complex.re
    (hab.imp fun z hz => Finset.mem_filter.2 hz)
  obtain ⟨hqa, hqr⟩ := Finset.mem_filter.1 hq
  have hr := h.isRoundCut.pos
  have hre : ∀ z ∈ a, ‖z - b‖ = |z.re - b| := fun z hz => by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    exact Complex.ext (by simp) (by simp [(h.isRoundCut.hole z hz).1])
  have hcir : ∀ z ∈ a, ‖z - b‖ < r ∨ r < ‖z - b‖ := fun z hz => by
    have := h.isRoundCut.bounds.2 z.re (h.isRoundCut.mem_image_re.1 (Finset.mem_image_of_mem _ hz))
    rw [hre z hz]
    exact this.imp (fun h => by linarith) fun h => by linarith
  obtain ⟨R', a', b', r', ρ, hR', hb', hρ, -, hρc, hρp, hlast⟩ :=
    exists_isRowMap_turn h.isLowerChart.isRowDisc h.isRoundCut hqa
  refine (hρ.isDrawnCut hR' hb' hρc hρp h).exists_isFMove_of_re_lt fun z hz => ?_
  have key := hlast (by linarith) ((hcir q hqa).resolve_left fun hlt => ?_) (fun w hw => ?_) z hz
  · rcases key with h | h
    · have := (Complex.re_le_norm (z - b')).trans_lt h
      rw [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    · linarith [hb'.pos]
  · rw [hre q hqa] at hlt
    linarith [(abs_lt.1 hlt).2]
  · refine (hcir w hw).imp_right fun hlt => ?_
    rw [hre w hw, lt_abs] at hlt
    refine hlt.symm.imp (fun hlt => by linarith) fun hlt =>
      hmin w (Finset.mem_filter.2 ⟨hw, by linarith⟩)

end FurtherTheorems.MaximalMarkings
