/-
Capping paths and boundary arcs of discs on the link of a conormal torus and a fibre sphere.
-/
import Canon.KnotContact.LinkWord
import Canon.Lemmas.KnotContact.TorusCoordinates

/-!
# Boundary arcs

Capping paths of all chord ends exist; an arc of the boundary of a disc is connected and has both
its ends in its closure.

## Main statements

* `KnotContact.exists_isEndCoordinates`: capping paths exist.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- Capping paths of all chord ends exist. -/
theorem exists_isEndCoordinates (hN : IsSeifertNormal K N) (p : Space) :
    ∃ coord : LinkChord K p → Bool → ℝ × ℝ, IsEndCoordinates K N p coord := by
  classical
  refine ⟨fun c b => if h : c.endAt b ∈ unitConormal K then (exists_torusPoint hN h).choose else 0,
    hN, fun c b h => ?_⟩
  simp only [dif_pos h]
  exact (exists_torusPoint hN h).choose_spec

namespace LinkDisc

variable {p : Space} {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J) (j : Fin (D.arity + 1))

/-- An arc is connected. -/
theorem isPreconnected_arc : IsPreconnected (D.arc j) :=
  Set.OrdConnected.isPreconnected ⟨fun _ ha _ hb _ hc i =>
    ⟨fun hi => ((ha i).1 hi).trans_le hc.1, fun hi => hc.2.trans_lt ((hb i).2 hi)⟩⟩

/-- The beginning of an arc lies in it. -/
theorem arc_mem_arcBegin : D.arc j ∈ D.arcBegin j := by
  change ∀ᶠ s in D.arcBegin j, ∀ i : Fin D.arity, _
  refine eventually_all.2 fun i => ?_
  rw [arcBegin]
  split
  · rename_i hj
    set a := D.puncture ⟨(j : ℕ) - 1, by omega⟩
    by_cases hi : (i : ℕ) < j
    · filter_upwards [self_mem_nhdsWithin] with s (hs : a < s)
      exact ⟨fun _ => (D.puncture_strictMono.monotone (show i ≤ ⟨(j : ℕ) - 1, by omega⟩ from
        Nat.le_sub_one_of_lt hi)).trans_lt hs, fun h => absurd h (not_le.2 hi)⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (D.puncture_strictMono (show (⟨(j : ℕ) - 1, by omega⟩ : Fin D.arity) < i from by
          simp only [Fin.lt_def]; omega)))] with s hs
      exact ⟨fun h => absurd h hi, fun _ => hs⟩
  · rename_i hj
    filter_upwards [eventually_lt_atBot (D.puncture i)] with s hs
    exact ⟨fun h => absurd h (by omega), fun _ => hs⟩

/-- The end of an arc lies in it. -/
theorem arc_mem_arcEnd : D.arc j ∈ D.arcEnd j := by
  change ∀ᶠ s in D.arcEnd j, ∀ i : Fin D.arity, _
  refine eventually_all.2 fun i => ?_
  rw [arcEnd]
  split
  · rename_i hj
    set a := D.puncture ⟨j, hj⟩
    by_cases hi : (i : ℕ) < j
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
        (D.puncture_strictMono (show i < (⟨j, hj⟩ : Fin D.arity) from hi)))] with s hs
      exact ⟨fun _ => hs, fun h => absurd h (not_le.2 hi)⟩
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < a)
      exact ⟨fun h => absurd h hi, fun h => hs.trans_le
        (D.puncture_strictMono.monotone (show (⟨j, hj⟩ : Fin D.arity) ≤ i from h))⟩
  · rename_i hj
    filter_upwards [eventually_gt_atTop (D.puncture i)] with s hs
    exact ⟨fun _ => hs, fun h => absurd h (by omega)⟩

/-- An arc has a beginning. -/
theorem arcBegin_neBot : (D.arcBegin j).NeBot := by
  rw [arcBegin]
  split <;> infer_instance

/-- An arc has an end. -/
theorem arcEnd_neBot : (D.arcEnd j).NeBot := by
  rw [arcEnd]
  split <;> infer_instance

end LinkDisc

end KnotContact

end
