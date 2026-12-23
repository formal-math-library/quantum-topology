/-
Smaller parts between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsPart

/-!
# Smaller parts between walls

If walls bound a part of a four-orbifold, then the smaller parts between other walls exist as well.

## Main result

* `FurtherProofs.Orbifold.WallPart.nonempty_of_place`
-/

open scoped Manifold Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

/-- **Smaller parts exist.**  Each wall of the given part is a wall of the smaller part or lies
behind one.  The bundle may be another one. -/
theorem WallPart.nonempty_of_place {κ κ' : Type} [Finite κ'] [Nonempty κ']
    {N : κ → SliceDatum (𝓡 3)} {N' : κ' → SliceDatum (𝓡 3)} [∀ k, Nonempty (N' k).Slice]
    {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ} (X : WallPart w ε)
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F' : QuaternionBundle T'}
    (w' : ∀ k, Wall F' (N' k) r) (hr : 0 ≤ r) {ε' : κ' → ℝ} (hε' : ∀ k, ε' k * ε' k = 1)
    (hw : Pairwise (onFun Disjoint fun k => (w' k).core))
    (hw' : ∀ k l x, k ≠ l → x ∈ (w' k).core → ε' l * (w' l).place x ≤ -(r + 4))
    (h : ∀ k, ∃ l, ∀ x, ε' l * (w' l).place x < r + 3 → ε k * (w k).place x ≤ -(r + 4) ∨
      ε k * (w k).place x = ε' l * (w' l).place x) : Nonempty (WallPart w' ε') := by
  have hX (x : M) (hx : ∀ l, ε' l * (w' l).place x < r + 3) : x ∈ X.part :=
    X.isPiece.mem_iff.2 fun k => by
      obtain ⟨l, hl⟩ := h k
      rcases hl x (hx l) with h1 | h1
      exacts [by linarith, h1.trans_lt (hx l)]
  refine WallPart.nonempty w' hr hε' hw hw' ?_ fun V hV ⟨x, hx, hx'⟩ => ?_
  · obtain ⟨t, ht, ht1⟩ := exists_endPlace_eq hr (p := 1) (by linarith) (by linarith)
    refine ((X.ends.isEndSystem.isCompact_le t).image continuous_subtype_val).of_isClosed_subset
      ?_ fun x hx => ?_
    · rw [ofPred_forall]
      exact isClosed_iInter fun k =>
        isClosed_le (continuous_const.mul (Wall.continuous_place _)) continuous_const
    · refine ⟨⟨x, hX x fun l => (hx l).trans_lt (by linarith)⟩, ?_, rfl⟩
      by_contra hc
      rw [mem_ofPred_eq, not_le] at hc
      obtain ⟨k, hk⟩ := mem_iUnion.1 (X.ends.isEndSystem.iUnion_target.ge (ht.trans hc))
      obtain ⟨t', ht', y, h1⟩ := X.isPiece.exists_map_eq k hr ((X.isPiece.mem_target_iff k hr).1 hk)
      have h2 := X.isPiece.place_map k hr ht' y
      have h3 : ε k * (ε k * t') = t' := by rw [← mul_assoc, X.ends.sign_mul_self, one_mul]
      have h4 := X.ends.time_map k (p := (ε k * t', y)) (h3.symm ▸ ht')
      rw [h1] at h2 h4
      rw [h4, h3] at hc
      have h5 := strictMonoOn_endPlace hr (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hc
      obtain ⟨l, hl⟩ := h k
      have h6 := hx l
      rcases hl x (by linarith) with h7 | h7 <;> linarith
  · by_contra! h2
    let V' : Set X.part := {y | (y : M) ∈ V ∧ ∀ k, ε' k * (w' k).place y < r + 3}
    have hV' : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) V' := fun y => by
      by_cases hy : ∀ k, ε' k * (w' k).place y < r + 3
      · let i := X.part.openPartialHomeomorphSubtypeCoe ⟨y⟩
        obtain ⟨e, he⟩ := F.toMetricBundle.isIdentification_onPart (j := i) (fun _ _ => rfl) y
          trivial
        have h3 : IsOpen {z : M | ∀ k, ε' k * (w' k).place z < r + 3} := by
          rw [ofPred_forall]
          exact isOpen_iInter_of_finite fun k =>
            isOpen_lt (continuous_const.mul (w' k).continuous_place) continuous_const
        refine ((hV y hy).preimage (j := i) he.toIsLift).congr ?_
        filter_upwards [(h3.preimage continuous_subtype_val).mem_nhds hy] with z hz
        exact ⟨fun h => ⟨h, hz⟩, And.left⟩
      · refine isClopenOnStratumAt ?_
        obtain ⟨k, hk⟩ := not_forall.1 hy
        have h3 : Continuous fun z : X.part => ε' k * (w' k).place z :=
          continuous_const.mul ((w' k).continuous_place.comp continuous_subtype_val)
        filter_upwards [h3.continuousAt.eventually_const_lt
          (show -(r + 3) < _ by linarith [not_lt.1 hk])] with z hz
        exact iff_of_false (fun h => (h2 z h.1 h.2 k).not_gt hz) fun h => hk (h.2 k)
    obtain ⟨y, hy, hy'⟩ := X.exists_time_pos V' hV' ⟨⟨x, hX x hx'⟩, hx, hx'⟩
    obtain ⟨k, p, hp, rfl⟩ := X.ends.isEndSystem.exists_map_eq hy'
    have h3 := (X.isPiece.mem_target_iff k hr).1 ((X.ends.endAt k).map.map_source hp)
    obtain ⟨l, hl⟩ := h k
    rcases hl _ (hy.2 l) with h4 | h4
    · exact (h4.trans (by linarith)).not_gt h3
    · exact (h2 _ hy.1 hy.2 l).not_gt (h4 ▸ h3)

end FurtherProofs.Orbifold
