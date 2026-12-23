import Canon.Other.Proofs.Lemmas.Topology.FlowTubeCut
import Canon.Published2.Flow.Flowout

/-!
# Flow tubes are increasing unions of flow boxes

A flow tube `Canon.IsFlowTube` of half-length `s` is swept by a flow in the times `t` with
`|t| < s` from its middle level, and comes with the function `v` that tells these times.  A flow box
`Published2.Flow.IsFlowBox` of half-length `r` is swept in the times with `|t| ≤ r`.  The first
conditions on a flow tube say that the sweeping map is a flow, so nothing is lost by starting from
a flow.

## Main result

* `Published2.Links.Flow.isFlowTube_iff`: a flow tube is exactly a set on which `v` is continuous
  with values between `-s` and `s` and in which, for every `r < s`, the points with `|v| ≤ r` form
  the flow box of half-length `r` with the middle level as its cross-section.
-/

namespace Published2.Links.Flow

open Set Topology Function Published2.Flow

variable {N : Type*} [TopologicalSpace N] {v : N → ℝ} {s : ℝ} {L T : Set N}

/-- **Flow tubes and flow boxes.** For a flow `φ` and `s > 0` the set `T` is the flow tube of
half-length `s` with the middle level `L` exactly if the time `v` at which a point is reached from
`L` is continuous on `T` with `|v| < s`, and for every `r` between `0` and `s` the part of `T` with
`|v| ≤ r` is the flow box of half-length `r` with the cross-section `L`. -/
theorem isFlowTube_iff (φ : _root_.Flow ℝ N) (hs : 0 < s) :
    Canon.IsFlowTube (fun t x => φ t x) v s L T ↔
      ContinuousOn v T ∧ (∀ x ∈ T, |v x| < s) ∧ (∀ y ∈ L, ∀ t, |t| < s → v (φ t y) = t) ∧
        ∀ r, 0 < r → r < s → IsFlowBox φ L r {x ∈ T | |v x| ≤ r} := by
  constructor
  · intro h
    have hval : ∀ y ∈ L, ∀ t, |t| < s → φ t y ∈ T ∧ v (φ t y) = t := by
      intro y hy t ht
      rw [h.level] at hy
      have := h.move y hy.1 t (by rwa [hy.2, zero_add])
      rwa [hy.2, zero_add] at this
    have hback : ∀ x ∈ T, φ (-v x) x ∈ L := by
      intro x hx
      have := h.move x hx (-v x) (by rwa [add_neg_cancel, abs_zero])
      rw [add_neg_cancel] at this
      exact h.level ▸ this
    refine ⟨h.continuousOn, h.abs_lt, fun y hy t ht => (hval y hy t ht).2, fun r hr hrs => ?_⟩
    have hI : ∀ t ∈ Icc (-r) r, |t| < s := fun t ht => (abs_le.2 ht).trans_lt hrs
    refine ⟨hr, ?_, ?_⟩
    · let F (k : ((univ : Set L) ×ˢ Icc (-r) r : Set (L × ℝ))) : {x ∈ T | |v x| ≤ r} :=
        ⟨flowout φ L k, (hval k.1.1 k.1.1.2 k.1.2 (hI _ k.2.2)).1, by
          rw [flowout, (hval k.1.1 k.1.1.2 k.1.2 (hI _ k.2.2)).2]
          exact abs_le.2 k.2.2⟩
      let G (x : {x ∈ T | |v x| ≤ r}) : ((univ : Set L) ×ˢ Icc (-r) r : Set (L × ℝ)) :=
        ⟨(⟨_, hback x x.2.1⟩, v x), trivial, abs_le.1 x.2.2⟩
      have hGF : LeftInverse G F := by
        rintro ⟨⟨y, t⟩, -, ht⟩
        have ht' := (hval y y.2 t (hI t ht)).2
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) ht')
        change φ (-v (φ t y)) (φ t y) = y
        rw [ht', ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
      have hv : Continuous fun x : {x ∈ T | |v x| ≤ r} => v x :=
        continuousOn_iff_continuous_domRestrict.1 (h.continuousOn.mono fun x hx => hx.1)
      refine IsEmbedding.subtypeVal.comp (hGF.isEmbedding ?_ ?_)
      · exact (((φ.continuous hv.neg continuous_subtype_val).subtype_mk _).prodMk hv).subtype_mk _
      · exact (φ.continuous (continuous_snd.comp continuous_subtype_val)
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
    · refine Subset.antisymm ?_ fun x hx => ⟨(⟨_, hback x hx.1⟩, v x), ⟨trivial, abs_le.1 hx.2⟩, ?_⟩
      · rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
        have h := hval y y.2 t (hI t ht)
        exact ⟨h.1, (congrArg _ h.2).trans_le (abs_le.2 ht)⟩
      · change φ (v x) (φ (-v x) x) = x
        rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]
  · rintro ⟨hv, habs, htime, hbox⟩
    have hmem : ∀ y ∈ L, ∀ t, |t| < s → φ t y ∈ T := fun y hy t ht => by
      obtain ⟨r, hr, hrs⟩ := exists_between (max_lt hs ht)
      exact ((hbox r ((le_max_left _ _).trans_lt hr) hrs).image_eq ▸
        ⟨(⟨y, hy⟩, t), ⟨trivial, abs_le.1 ((le_max_right _ _).trans_lt hr).le⟩, rfl⟩ :
          φ t y ∈ {x ∈ T | |v x| ≤ r}).1
    have hreach : ∀ x ∈ T, φ (-v x) x ∈ L := by
      intro x hx
      obtain ⟨r, hr, hrs⟩ := exists_between (max_lt hs (habs x hx))
      have hr0 := (le_max_left _ _).trans_lt hr
      have hxr : x ∈ {x ∈ T | |v x| ≤ r} := ⟨hx, ((le_max_right _ _).trans_lt hr).le⟩
      rw [← (hbox r hr0 hrs).image_eq] at hxr
      obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hxr
      change φ (-v (φ t y)) (φ t y) ∈ L
      rw [htime y y.2 t ((abs_le.2 ht).trans_lt hrs), ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
      exact y.2
    refine ⟨φ.continuous continuous_fst continuous_snd, φ.map_zero_apply, φ.map_add, hv, ?_, habs,
      fun x hx t ht => ?_⟩
    · ext x
      refine ⟨fun hx => ?_, fun ⟨hx, h0⟩ => ?_⟩
      · have h0 : |(0 : ℝ)| < s := by rwa [abs_zero]
        have h1 := hmem x hx 0 h0
        have h2 := htime x hx 0 h0
        rw [φ.map_zero_apply] at h1 h2
        exact ⟨h1, h2⟩
      · have := hreach x hx
        rwa [h0, neg_zero, φ.map_zero_apply] at this
    · have hy := hreach x hx
      have he : φ (v x + t) (φ (-v x) x) = φ t x := by
        rw [← φ.map_add, add_neg_cancel_comm]
      exact ⟨he ▸ hmem _ hy _ ht, he ▸ htime _ hy _ ht⟩

end Published2.Links.Flow
