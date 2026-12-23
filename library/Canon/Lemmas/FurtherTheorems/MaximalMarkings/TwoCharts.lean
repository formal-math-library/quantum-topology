/-
Markings which are drawn in the same way in two charts of a piece.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StraightStar

/-!
# Markings drawn in two charts

Two markings agree outside a piece, and each of them is drawn in a chart of this piece.  They are
isotopic if an isotopy of the piece carries the straight star of the first chart to a star below the
axis of the second one.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnBelow.equiv`: markings drawn in one chart.
* `FurtherTheorems.MaximalMarkings.IsDrawnBelow.equiv_of_image`: markings drawn in two charts.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {R R' : ℝ} {a a' : Finset ℂ} {φ φ' : ℂ → S} {v : ℂ}

omit [FiniteDimensional ℝ E] in
/-- Markings with the same cuts and points, the same edges outside a set and the same edges in it
are equal. -/
theorem eq_of_seamsIn {U : Set S} (hc : M.curves = N.curves) (hp : M.points = N.points)
    (ho : M.EdgesAgreeOff U N) (he : seamsIn M.edges U = seamsIn N.edges U)
    (hd : seamsIn M.distinguished U = seamsIn N.distinguished U) : M = N := by
  have key : ∀ F G : Set (Set S), F \ seamsIn F U = G \ seamsIn G U → seamsIn F U = seamsIn G U →
      F = G := fun F G h₁ h₂ => by
    rw [← sdiff_union_of_subset (s := F) (t := seamsIn F U) fun _ h => h.1, h₁, h₂,
      sdiff_union_of_subset fun _ h => h.1]
  exact Marking.ext hc hp (key _ _ ho.1 he) (key _ _ ho.2 hd)

/-- **Markings drawn in one chart** are isotopic if they agree outside the piece. -/
theorem IsDrawnBelow.equiv (h : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ)
    (h' : IsDrawnBelow N R a ∅ {s | -R * Complex.I ∈ s} φ) (hc : M.curves = N.curves)
    (hp : M.points = N.points) (ho : M.EdgesAgreeOff (φ '' openHoledDisc R a) N) : M ≈ N := by
  have := X.t2Space
  obtain ⟨G, D, hG⟩ := h.1
  obtain ⟨k, hk, -, hkc, hkp, hko, hke, hkd⟩ := h.exists_isotopy hG
  obtain ⟨l, hl, -, hlc, hlp, hlo, hle, hld⟩ := h'.exists_isotopy hG
  have e : image k M = image l N := eq_of_seamsIn (hkc.trans (hc.trans hlc.symm))
    (hkp.trans (hp.trans hlp.symm)) ⟨hko.1.trans (ho.1.trans hlo.1.symm),
      hko.2.trans (ho.2.trans hlo.2.symm)⟩ (hke.trans hle.symm) (hkd.trans hld.symm)
  exact Setoid.trans (equiv_image_of_isIsotopy hk)
    (e ▸ Setoid.symm (equiv_image_of_isIsotopy hl))

/-- **Markings drawn in two charts** of a piece are isotopic if they agree outside the piece and an
isotopy carries the straight star of the first chart to a star below the axis of the second one. -/
theorem IsDrawnBelow.equiv_of_image (h : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ)
    (h' : IsDrawnBelow N R' a' ∅ {s | -R' * Complex.I ∈ s} φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a')
    (ho : Marking.AgreeOutside (φ '' openHoledDisc R a) M N)
    {g : homeoGroup X.orientation (∅ : Set S)} (hg : IsIsotopy g)
    (hgo : ∀ x ∉ φ '' openHoledDisc R a, (g : S ≃ₜ S) x = x) (hv : ‖v‖ < R) (hv' : v.im < -1 / 2)
    (hs : ∀ w ∈ vertices R a, ∃ s ⊆ lowerHalf R' a', IsPreconnected s ∧
      φ' '' s = (g : S ≃ₜ S) '' (φ '' segment ℝ v w) ∧
        (-R' * Complex.I ∈ s ↔ w = -R * Complex.I)) : M ≈ N := by
  have := X.t2Space
  obtain ⟨_, _, hG⟩ := h.1
  have hφ := h.isPieceChart
  obtain ⟨k, hk, -, hkc, hkp, hko, hke, hkd⟩ := h.exists_isotopy
    (⟨hG.1, hG.2.1, v, hv, hv', rfl, rfl⟩ : IsStandardGraph R a _ _)
  have hUk : IsCutComponent I (image k M).curves (φ '' openHoledDisc R a) := hkc ▸ hφ.2.2.1
  obtain ⟨hgc, hgp⟩ := curves_image_of_piece g hUk hgo
  obtain ⟨hgoff, hge, hgd⟩ := edges_image_of_fixing (M := image k M) g hgo
  have hc' : (image g (image k M)).curves = N.curves := by
    rw [hgc, hkc, ← h.sep_curves, ho.2.2.1, hU, h'.sep_curves]
  have hp' : (image g (image k M)).points = N.points := by
    rw [hgp, hkp, ← h.points_sdiff, ho.2.2.2.1, hU, h'.points_sdiff]
  have hi := (g : S ≃ₜ S).injective.image_injective
  refine Setoid.trans (equiv_image_of_isIsotopy hk) (Setoid.trans (equiv_image_of_isIsotopy hg)
    (IsDrawnBelow.equiv ⟨h'.1, ?_, h'.2.2.1, ?_, fun A hA => ?_⟩ h' hc' hp' ?_))
  · rw [hc', hp']
    exact h'.2.1
  · rw [hc']
    exact h'.2.2.2.1
  · rw [← hU] at hA
    have hAU := hA.2
    rw [hge, hke, image_image] at hA
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hA
    obtain ⟨s, hsl, hsc, hse, hsw⟩ := hs w hw
    refine ⟨s, hsl, hsc, hse, ?_⟩
    rw [mem_ofPred_eq, hsw, ← (injOn_image_leg hG.1 hv hv' hφ).eq_iff hw (mem_insert _ _),
      ← hi.eq_iff, ← mem_singleton_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [hkd] using hgd.subset ⟨h, hAU⟩
    · exact (hgd.superset (by simpa [hkd] using h)).1
  · rw [← hU]
    exact ⟨hgoff.1.trans (hko.1.trans ho.2.2.2.2.1), hgoff.2.trans (hko.2.trans ho.2.2.2.2.2)⟩

end FurtherTheorems.MaximalMarkings
