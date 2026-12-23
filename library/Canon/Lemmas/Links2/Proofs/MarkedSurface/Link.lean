import Canon.Export.Skein.MarkedSurfaceLink
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation

/-!
# Links of a marked surface

Both parts of the library describe a link of a marked surface as a stated tangle of the surface without its
marked points: all its states are `+`, and its ends lie over boundary components with marked points.
In the proofs such a tangle consists of framed curves, officially of bands. A tangle of framed
curves is a link exactly when bands along its curves form one.

## Main results

* `Published2.Links.MarkedSurface.isLink_iff_isMarkedSurfaceLink`
-/

noncomputable section

open Set Canon Canon.Skein Published2.Links.StatedTangle
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

/-- **The two notions of a link of a marked surface agree**: if the bands of `T` run along the
framed curves of `α`, then `α` is a link of the marked surface in the sense of the proofs exactly
when `T` is one officially. -/
theorem isLink_iff_isMarkedSurfaceLink {S : Canon.MarkedSurface} {α : StatedTangle S.punctured}
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (h : IsBandsOf α T) :
    S.IsLink α ↔ Export.IsMarkedSurfaceLink T := by
  obtain ⟨c, a, hT, hTa, -, ha⟩ := h
  have hmem (l : ℤˣ) (p : S.punctured × ℝ) : p ∈ T.1.2 l ↔
      ∃ q : α.End, α.state q = l ∧ ∃ s ∈ Icc (-1 : ℝ) 1, a q.1 (endTime q.2, s) = p := by
    rw [hTa]
    constructor
    · rintro ⟨j, s, hs, ⟨hl, hp⟩ | ⟨hl, hp⟩⟩
      exacts [⟨(j, false), hl, s, hs, hp⟩, ⟨(j, true), hl, s, hs, hp⟩]
    · rintro ⟨⟨j, b⟩, hl, s, hs, hp⟩
      cases b
      exacts [⟨j, s, hs, .inl ⟨hl, hp⟩⟩, ⟨j, s, hs, .inr ⟨hl, hp⟩⟩]
  have hend (q : α.End) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      (a q.1 (endTime q.2, s)).1 = (α.endPoint q).proj.1 :=
    ((hT.2.1 q.1 _ (endTime_mem_pair q.2) s hs).2).trans
      (congrArg Prod.fst (ha q.1 _ (Skein.MarkedBridge.endTime_mem_Icc q.2)).1).symm
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hplus : α.IsPlus ↔ Export.IsPlusStated T := by
    rw [Export.IsPlusStated, eq_empty_iff_forall_notMem]
    refine ⟨fun h p hp => ?_, fun h q => ?_⟩
    · obtain ⟨q, hq, -⟩ := (hmem _ _).1 hp
      exact absurd ((h q).symm.trans hq) (by decide)
    · exact (Int.units_eq_one_or _).resolve_right fun hq =>
        h _ ((hmem _ _).2 ⟨q, hq, 0, h0, rfl⟩)
  refine (and_congr_left' hplus).trans
    (and_congr_right fun h => ⟨fun hl p hp => ?_, fun hl q => ?_⟩)
  · obtain ⟨q, -, s, hs, rfl⟩ := (hmem _ _).1 hp
    obtain ⟨b, hb, hbq⟩ := hl q
    rw [hend q s hs]
    exact ⟨b, hbq, fun hb' => hb' hb⟩
  · obtain ⟨b, hbq, hb⟩ := hl _ ((hmem _ _).2 ⟨q, hplus.2 h q, 0, h0, rfl⟩)
    rw [hend q 0 h0] at hbq
    exact ⟨b, not_not.1 hb, hbq⟩

end Published2.Links.MarkedSurface
