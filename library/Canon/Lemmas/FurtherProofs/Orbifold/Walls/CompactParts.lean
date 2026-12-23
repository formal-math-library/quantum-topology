/-
Compact sets in the part between two walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage

/-!
# Compact sets between two walls

## Main results

* `FurtherProofs.Orbifold.Passage.time_nonpos`: points which are not on the ends.
* `FurtherProofs.Orbifold.Passage.exists_isCompact_subset`: a compact neighbourhood of a compact
  set and of the places near both walls.
-/

open scoped Manifold
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace Passage

variable {N N' : FloerSlice} {K : Wall F N.datum r} {K' : Wall F N'.datum r} {X : Passage K K'}

/-- The points of a part which lie far from both walls are not on the ends. -/
theorem time_nonpos (hr : 0 ≤ r) {x : X.part} (hK : r + 4 ≤ K.place x)
    (hK' : K'.place x ≤ -(r + 4)) : X.ends.time x ≤ 0 := by
  by_contra! h
  obtain ⟨k, p, hp, hx⟩ := X.ends.isEndSystem.exists_map_eq h
  have h1 := (X.isPiece.mem_target_iff k hr).1 (hx ▸ (X.ends.endAt k).map.map_source hp)
  rcases k with k | k
  · have h2 : -(r + 3) < -1 * K.place x := h1
    linarith
  · have h2 : -(r + 3) < 1 * K'.place x := h1
    linarith

/-- **A compact neighbourhood** of the points of `D` and the places near both walls. -/
theorem exists_isCompact_subset (X : Passage K K') (hr : 0 ≤ r) {D : Set M} (hD : IsCompact D)
    (hK : ∀ x ∈ D, r + 4 ≤ K.place x) (hK' : ∀ x ∈ D, K'.place x ≤ -(r + 4)) {U : Set X.part}
    (hU : IsOpen U) (hDU : ∀ x : X.part, (x : M) ∈ D → x ∈ U)
    (hKU : ∀ x : X.part, (x : M) ∈ K.core ∨ (x : M) ∈ K'.core → X.ends.time x ≤ 0 → x ∈ U)
    (htU : ∀ x, 0 < X.ends.time x → x ∈ U) :
    IsCompact {x : X.part | (x : M) ∈ D} ∧ ∃ C, IsCompact C ∧
      {x : X.part | (x : M) ∈ D ∨ ((x : M) ∈ K.core ∨ (x : M) ∈ K'.core) ∧ X.ends.time x ≤ 1} ⊆
        interior C ∧ (∀ x, X.ends.time x ∈ Icc (1 : ℝ) 4 → x ∈ C) ∧ C ⊆ U := by
  have := locallyCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part
  have ht := X.ends.isEndSystem.contMDiff.continuous
  have h1 : IsCompact {x : X.part | (x : M) ∈ D} := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' hD fun x hx => ⟨⟨x, ?_⟩, rfl⟩
    refine X.isPiece.mem_iff.2 ?_
    rintro (k | k)
    · show -1 * K.place x < r + 3
      linarith [hK x hx]
    · show 1 * K'.place x < r + 3
      linarith [hK' x hx]
  set A : Set X.part := {x : X.part | ((x : M) ∈ K.core ∨ (x : M) ∈ K'.core) ∧
    X.ends.time x ≤ 1} ∪ {x | X.ends.time x ∈ Icc (1 : ℝ) 4}
  have h2 : IsCompact A := by
    refine (X.ends.isEndSystem.isCompact_le 4).of_isClosed_subset (IsClosed.union ?_ ?_) ?_
    · exact (((K.isCompact_core.isClosed.union K'.isCompact_core.isClosed).preimage
        continuous_subtype_val).inter (isClosed_le ht continuous_const))
    · exact isClosed_Icc.preimage ht
    · rintro x (hx | hx)
      exacts [hx.2.trans (by norm_num), hx.2]
  obtain ⟨C, hC, h3, h4⟩ := exists_compact_between (h1.union h2) hU <| by
    rintro x (hx | hx)
    · exact hDU x hx
    · rcases le_or_gt (X.ends.time x) 0 with h3 | h3
      · refine hKU x ?_ h3
        rcases hx with hx | hx
        exacts [hx.1, absurd (h3.trans_lt one_pos) (not_lt.2 hx.1)]
      · exact htU x h3
  exact ⟨h1, C, hC, fun x hx => h3 (hx.imp_right .inl), fun x hx => interior_subset
    (h3 (.inr (.inr hx))), h4⟩

end Passage

end FurtherProofs.Orbifold
