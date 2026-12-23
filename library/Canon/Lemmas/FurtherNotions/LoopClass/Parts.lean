/-
The two parts of a generic closed curve at a double point meet transversally.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.Passages
import Canon.Lemmas.FurtherNotions.LoopClass.Resolution
import Canon.MarkedSurface.Skein

/-!
# The two parts of a generic closed curve

The two parts of a generic closed curve at a double point, with their corners rounded off, meet
only in double points of the curve, and there transversally.

* `FurtherNotions.LoopClass.IsCornerChart.transverse`
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S] {c : ℝ → S} {T s t η : ℝ} {e : OpenPartialHomeomorph S ℂ}

/-- **The two parts of a generic closed curve at a double point** meet transversally. -/
theorem IsCornerChart.transverse [T2Space S] {M : Set S} (h : IsGenericLoop c T)
    (he : IsCornerChart c T s t e η) (hM : ∀ u, c u ∉ M) :
    Transverse M (range fun u => bend e 1 1 (c (toIcoMod (he.isPart h).pos s u)))
      (range fun u => bend e (-1) (-1) (c (toIcoMod (he.isPart' h).pos t u))) := by
  have h1' : |(1 : ℝ)| = 1 := abs_one
  -- the common points are double points of the curve
  have key : ∀ x ∈ (range fun u => bend e 1 1 (c (toIcoMod (he.isPart h).pos s u))) ∩
      range (fun u => bend e (-1) (-1) (c (toIcoMod (he.isPart' h).pos t u))),
      x ∉ closedSquare e ∧ ∃ u ∈ Ioo s t, ∃ v ∈ Ioo t (s + T), c u = x ∧ c v = x := by
    intro x hx
    rw [mem_inter_iff, (he.isPart h).mem_range_iff he.square,
      (he.isPart' h).mem_range_iff he.square] at hx
    obtain ⟨⟨h1, h2⟩ | ⟨h1, u, hu, rfl⟩, ⟨h3, h4⟩ | ⟨h3, v, hv, hvu⟩⟩ := hx
    · exact (disjoint_left.1 (disjoint_side_neg 1 1 h1' h1') h2 h4).elim
    · exact absurd h1 h3
    · exact absurd h3 h1
    · refine ⟨h1, u, ⟨lt_of_le_of_ne hu.1 ?_, hu.2⟩, v, ⟨lt_of_le_of_ne hv.1 ?_, hv.2⟩, rfl, hvu⟩
      · rintro rfl
        exact h1 he.mem_closedSquare
      · rintro rfl
        exact h3 (hvu ▸ he.double ▸ he.mem_closedSquare)
  refine ⟨fun x hx _ => ?_, fun x hx hxM => ?_⟩
  · obtain ⟨hxQ, u, hu, v, hv, rfl, hvu⟩ := key x hx
    obtain ⟨δ, hδ, h2, h3, h4, h5⟩ :
        ∃ δ > 0, s ≤ u - δ ∧ u + δ ≤ t ∧ t ≤ v - δ ∧ v + δ ≤ s + T := by
      refine ⟨min (min (u - s) (t - u)) (min (v - t) (s + T - v)), lt_min
        (lt_min (by linarith [hu.1]) (by linarith [hu.2]))
        (lt_min (by linarith [hv.1]) (by linarith [hv.2])), ?_, ?_, ?_, ?_⟩ <;> grind
    obtain ⟨E, hE, hE0, hEQ, him, hre, hcr, hinj⟩ := h.exists_passageChart hvu.symm hδ (by linarith)
      (by linarith) ((isCompact_closedSquare he.square).isClosed.isOpen_compl.mem_nhds hxQ)
    refine ⟨E, hE, hE0, (image_inter_source_eq_iff E).2 fun y hy => ?_,
      (image_inter_source_eq_iff E).2 fun y hy => ?_⟩
    · rw [(he.isPart h).mem_range_iff he.square, mem_ofPred_eq, ← him y hy]
      have hyQ := hEQ hy
      constructor
      · rintro (h6 | ⟨-, a, ha, rfl⟩)
        · exact absurd h6.1 hyQ
        · refine ((hcr _ hy).1 ⟨a, rfl⟩).elim (fun h6 => ?_) (him _ hy).2
          obtain ⟨b, hb, hba⟩ := (hre _ hy).2 h6
          by_cases h7 : c a = c u
          · exact ⟨u, ⟨by linarith, by linarith⟩, h7.symm⟩
          · exact ((hinj a b hy h7 hba.symm).symm.false_of_lt (by linarith [ha.2, hb.1])
              (by linarith [ha.1, hb.2])).elim
      · rintro ⟨a, ha, rfl⟩
        exact Or.inr ⟨hyQ, a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩
    · rw [(he.isPart' h).mem_range_iff he.square, mem_ofPred_eq, ← hre y hy]
      have hyQ := hEQ hy
      constructor
      · rintro (h6 | ⟨-, a, ha, rfl⟩)
        · exact absurd h6.1 hyQ
        · refine ((hcr _ hy).1 ⟨a, rfl⟩).elim (hre _ hy).2 fun h6 => ?_
          obtain ⟨b, hb, hba⟩ := (him _ hy).2 h6
          by_cases h7 : c a = c u
          · exact ⟨v, ⟨by linarith, by linarith⟩, hvu.trans h7.symm⟩
          · exact ((hinj a b hy h7 hba.symm).false_of_lt (by linarith [ha.1, hb.2])
              (by linarith [ha.2, hb.1])).elim
      · rintro ⟨a, ha, rfl⟩
        exact Or.inr ⟨hyQ, a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩
  · obtain ⟨-, u, -, v, -, rfl, -⟩ := key x hx
    exact absurd hxM (hM u)

end FurtherNotions.LoopClass
