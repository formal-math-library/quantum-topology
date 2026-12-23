import Canon.Export.Skein.ColouredLink
import Canon.Lemmas.Skein.ComponentCountUnion
import Canon.Lemmas.Skein.Cut.CollarClosedBand

/-!
# Band charts of a framed link

In the proofs on cut surfaces a band of a thickened surface is read in a chart on a strip, which may
not be injective.  For the components of a framed link these charts are the official
parametrisations.

## Main result

* `Published2.Links.BandChart.isBandParametrisation_iff`
-/

open Set Skein
open scoped Manifold ContDiff

namespace Published2.Links.BandChart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S × ℝ)} {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}

/-- **Charts of the components of a framed link.**  Smooth maps of period `1` parametrise the
components of a framed link in a thickened surface exactly when they are band charts of the link,
their strips cover it, and two points of the strips have the same image only if they lie in the same
strip and differ by a period. -/
theorem isBandParametrisation_iff
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (c i))
    (hper : ∀ i s t, c i (s + 1, t) = c i (s, t)) :
    Export.IsBandParametrisation L c ↔ (∀ i, IsBandChart (L : Set (S × ℝ)) (c i)) ∧
      (L : Set (S × ℝ)) ⊆ bandSet c ∧
      ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → c i (s, t) = c j (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k := by
  constructor
  · rintro ⟨h, hL⟩
    refine ⟨fun i => ?_, hL.subset, h.2.2.2.1⟩
    -- a framed link is a tangle without rectangles
    let a : Fin 0 → ℝ × ℝ → S × ℝ := Fin.elim0
    have ha : arcBandSet a = ∅ := iUnion_of_empty _
    have hs : bandSystemSet c a = L := by rw [bandSystemSet, ha, union_empty, hL]
    rw [← hs]
    refine IsTangleParam.isBandChart_closedBand (X := ∅) ⟨⟨h, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, by rw [ha]; exact disjoint_empty _⟩, fun j => j.elim0,
      fun j => j.elim0, fun p hp q hq hb => ?_⟩ i
    rw [hs] at hp
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (L.isInteriorPoint_of_mem hp) hb).elim
  · rintro ⟨h, hL, hinj⟩
    have hL' : (L : Set (S × ℝ)) = bandSet c := by
      refine hL.antisymm ?_
      rintro _ ⟨i, s, t, ht, rfl⟩
      exact (h i).image_subset ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    refine ⟨⟨hc, hper, fun i s t ht => ?_, hinj, fun i s t ht => ?_⟩, hL'⟩
    · have hp : ((s, t) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 := ⟨mem_univ _, abs_le.1 ht⟩
      have h1 := (h i).injective_mfderivWithin (s, t) hp
      rwa [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) _ hp))
        ((hc i).mdifferentiableAt (by simp))] at h1
    · exact L.isInteriorPoint_of_mem (show c i (s, t) ∈ (L : Set (S × ℝ)) from
        hL' ▸ ⟨i, s, t, ht, rfl⟩)

end Published2.Links.BandChart
