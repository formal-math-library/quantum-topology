/-
Lists of fibres of a map to the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces

/-!
# Lists of fibres

The number with several fibres of a map to the plane does not depend on the points, as long as they
lie in a convex part of the plane.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.eq_of_isPoint_of_convex`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The fibre over a point. -/
theorem IsPlaneMap.isPoint_place {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {c : X → ℂ}
    {V : Set X} {D : Set ℂ} {z : ℂ} (hc : IsPlaneMap c V D) (hz : z ∈ D) :
    (hc.place hz).IsPoint c V z :=
  ⟨hc.zeros_place hz, fun w => w - z, ContinuousLinearMap.id ℝ ℂ, sub_self z,
    (hasFDerivAt_id z).sub_const z, by simp, fun _ _ => .of_forall fun _ => rfl⟩

/-- **Fibres over the points of a convex set** may be replaced by others. -/
theorem IsInvariant.eq_of_isPoint_of_convex {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {c : X.toPiece → ℂ} {V : Set X.toPiece} {D S : Set ℂ}
    (hc : IsPlaneMap c V D) (hS : Convex ℝ S) (hS' : S.Infinite) (hSD : S ⊆ D)
    {m m' l : List (Place X.toPiece)} (h : m.length = m'.length)
    (hm : ∀ p ∈ m, ∃ z ∈ S, p.IsPoint c V z) (hm' : ∀ p ∈ m', ∃ z ∈ S, p.IsPoint c V z)
    (hl : IsSeparated (m ++ l)) (hl' : IsSeparated (m' ++ l))
    (hlS : ∀ p ∈ l, ∀ x ∈ p.zeros, x ∈ V → c x ∉ S) : n X (m ++ l) = n X (m' ++ l) := by
  classical
  choose! z hz hzp using hm
  choose! z' hz' hzp' using hm'
  let F : Finset ℂ := (m.map z).toFinset ∪ (m'.map z').toFinset
  have := (hS'.sdiff F.finite_toSet).to_subtype
  let e : ℕ ↪ ↥(S \ F) := Infinite.natEmbedding _
  let P : List (Place X.toPiece) := (List.range m.length).map fun i => hc.place (hSD (e i).2.1)
  have hP : ∀ p ∈ P, ∃ w ∈ S, w ∉ F ∧ p.IsPoint c V w := fun p hp => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨e i, (e i).2.1, (e i).2.2, hc.isPoint_place _⟩
  have hPl : IsSeparated (P ++ l) := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.nodup_range.imp fun hij =>
      (hc.isPoint_place _).disjoint (hc.isPoint_place _) fun h =>
        hij (e.injective (Subtype.ext h))), (List.pairwise_append.1 hl).2.1,
          fun p hp p' hp' => disjoint_left.2 fun x hx hx' => ?_⟩
    obtain ⟨w, hw, -, hw'⟩ := hP p hp
    rw [hw'.zeros_eq] at hx
    exact hlS p' hp' x hx' hx.1 (hx.2.symm ▸ hw)
  have key : ∀ {k : List (Place X.toPiece)} {y : Place X.toPiece → ℂ}, k.length = m.length →
      (∀ p ∈ k, y p ∈ S ∧ y p ∈ F ∧ p.IsPoint c V (y p)) → IsSeparated (k ++ l) →
      n X (k ++ l) = n X (P ++ l) := fun {k y} hk hy hkl => by
    refine hn.eq_of_forall₂_isPoint hX hc (List.forall₂_iff_zip.2 ⟨?_, fun {p p'} hp => ?_⟩) hkl hPl
      fun p hp p' hp' => ?_
    · simp [P, hk]
    · obtain ⟨w, hw, -, hw'⟩ := hP _ (List.of_mem_zip hp).2
      obtain ⟨h1, -, h2⟩ := hy _ (List.of_mem_zip hp).1
      exact ⟨_, _, (hS.segment_subset h1 hw).trans hSD, h2, hw'⟩
    · obtain ⟨w, hw, hwF, hw'⟩ := hP _ hp'
      obtain ⟨h1, h1', h2⟩ := hy _ hp
      exact h2.disjoint hw' fun h => hwF (h ▸ h1')
  rw [key rfl (fun p hp => ⟨hz p hp, ?_, hzp p hp⟩) hl,
    key h.symm (fun p hp => ⟨hz' p hp, ?_, hzp' p hp⟩) hl']
  · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hp))
  · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hp))

end FurtherProofs.PropertyP
