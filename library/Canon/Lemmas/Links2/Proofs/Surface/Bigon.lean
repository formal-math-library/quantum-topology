import Canon.Lemmas.Surface.MinimalCrossings
import Canon.Published2.Bigon

/-!
# Bigons between two circles

`Surface.HasBigon F c c'` says that two subsets of a space have a bigon inside the subset `F`: a map
of the plane that is continuous and injective on the closed unit disc.  The official notion
`Published2.Bigon.FormBigon` asks for an embedded disc.  In a Hausdorff space the two agree, with
`F` as the surface in which the official bigon is taken.

## Main results

* `Published2.Links.Bigon.hasBigon_iff`: the two notions agree.
-/

open Set Metric Topology

namespace Published2.Links.Bigon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **The two notions of a bigon agree**: two subsets of a Hausdorff space have a bigon in a subset
`F` exactly when their intersections with `F` form a bigon in the official sense on the subspace
`F`. -/
theorem hasBigon_iff (F c c' : Set X) : Surface.HasBigon F c c' ↔
    Published2.Bigon.FormBigon (Subtype.val ⁻¹' c : Set F) (Subtype.val ⁻¹' c') := by
  constructor
  · rintro ⟨d, hd, hi, hF, hc, hc', hn, hr⟩
    have hcont : Continuous fun z : closedBall (0 : ℂ) 1 => (⟨d z, hF z.2⟩ : F) :=
      (continuousOn_iff_continuous_domRestrict.1 hd).subtype_mk _
    refine ⟨_, (hcont.isClosedEmbedding fun z w h =>
      Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h))).isEmbedding, fun z => ?_⟩
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · have := hn z (mem_ball_zero_iff.2 h)
      rw [mem_union, not_or] at this
      exact ⟨iff_of_false this.1 fun e => h.ne e.1, iff_of_false this.2 fun e => h.ne e.1⟩
    · refine ⟨⟨fun hz => ⟨h, not_lt.1 fun hl => ?_⟩, fun e => hc z h e.2⟩,
        ⟨fun hz => ⟨h, not_lt.1 fun hl => ?_⟩, fun e => hc' z h e.2⟩⟩
      · exact hr z h hl.ne ⟨hz, hc' z h hl.le⟩
      · exact hr z h hl.ne' ⟨hc z h hl.le, hz⟩
  · classical
    rintro ⟨f, hf, hfc⟩
    have hx : X := f ⟨0, mem_closedBall_self zero_le_one⟩
    let d : ℂ → X := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else hx
    have hdf : ∀ {z} (hz : z ∈ closedBall (0 : ℂ) 1), d z = f ⟨z, hz⟩ := fun hz => dif_pos hz
    have hrim : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
      mem_closedBall_zero_iff.2 h.le
    refine ⟨d, continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz w hw h => ?_,
      fun z hz => hdf hz ▸ (f ⟨z, hz⟩).2, fun z h hi => ?_, fun z h hi => ?_, fun z h => ?_,
      fun z h hi => ?_⟩
    · exact (continuous_subtype_val.comp hf.continuous).congr fun z => (hdf z.2).symm
    · rw [hdf hz, hdf hw] at h
      exact congrArg Subtype.val (hf.injective (Subtype.ext h))
    · rw [hdf (hrim h)]
      exact (hfc _).1.2 ⟨h, hi⟩
    · rw [hdf (hrim h)]
      exact (hfc _).2.2 ⟨h, hi⟩
    · rw [hdf (ball_subset_closedBall h)]
      have h' := (mem_ball_zero_iff.1 h).ne
      exact fun e => e.elim (fun e => h' ((hfc _).1.1 e).1) fun e => h' ((hfc _).2.1 e).1
    · rw [hdf (hrim h)]
      exact fun e => hi (le_antisymm ((hfc _).2.1 e.2).2 ((hfc _).1.1 e.1).2)

end Published2.Links.Bigon
