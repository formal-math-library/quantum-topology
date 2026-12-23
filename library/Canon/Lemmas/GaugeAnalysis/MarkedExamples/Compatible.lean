/-
Marking data: open regions, nowhere dense curves, and the direction of isomorphisms.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# Conditions forced on marking data

A lift exists over open sets only, and a marking set has no interior point near which the bundle
lifts.  Isomorphism of marked connections is an equivalence relation, and an isomorphism from one
to another is the same as one in the opposite direction, by the inverse rotations.

## Main results

* `GaugeAnalysis.MarkedExamples.isIso_symm_iff`, `GaugeAnalysis.MarkedExamples.equivalence_isIso`: the
  direction of an isomorphism is immaterial, and isomorphism is an equivalence relation.
* `GaugeAnalysis.MarkedExamples.isOpen_range`: a lift exists over open sets only.
* `GaugeAnalysis.MarkedExamples.not_isMarking_of_interior`: `w` is nowhere dense where it marks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb GaugeAnalysis.BifoldConnection

noncomputable section

namespace GaugeAnalysis.MarkedExamples

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {R : Set M}

variable {U w : Set M}

/-- An isomorphism from one marked connection to another is the same as one from the second to
the first, by the inverse rotations: the direction in which the frames are turned is immaterial. -/
theorem isIso_symm_iff {c c' : MarkedConnection A U w} {τ : FrameZeroForm A} :
    c.IsIso c' τ ↔ c'.IsIso c fun i x => star (τ i x) :=
  ⟨isIso_symm, fun h => by simpa using isIso_symm h⟩

/-- Isomorphism of marked connections is an equivalence relation. -/
theorem equivalence_isIso :
    Equivalence fun c c' : MarkedConnection A U w => ∃ τ, c.IsIso c' τ :=
  ⟨fun c => ⟨_, isIso_refl c⟩, fun ⟨_, h⟩ => ⟨_, isIso_symm h⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, isIso_trans h h'⟩⟩

/-- A lift exists over open sets only. -/
theorem isOpen_range (L : SpinLift P R) : IsOpen R := by
  have e : R = ⋃ p ∈ L.pieces, A.chart p.1 '' p.2 := by
    ext m
    simp only [mem_iUnion]
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
      exact ⟨p, hp, x, hx, rfl⟩
    · rintro ⟨p, hp, x, hx, rfl⟩
      exact ((L.isOpen_piece p hp).2 x hx).2
  rw [e]
  exact isOpen_biUnion fun p hp =>
    A.isOpen_image p.1 _ (L.isOpen_piece p hp).1 fun x hx => ((L.isOpen_piece p hp).2 x hx).1.1

/-- The set `w` marks nothing where it has interior points over which the bundle lifts. -/
theorem not_isMarking_of_interior {L : SpinLift P R} {N : Set M} (hN : IsOpen N) {m : M}
    (hm : m ∈ N) (hNw : N ⊆ (w ∩ U) \ S) (L' : SpinLift P N) : ¬ L.IsMarking U w := fun h =>
  (h.2 m (hNw hm)).2 N hN hm (fun _ hx => ⟨(hNw hx).1.2, (hNw hx).2⟩) L'
    ⟨fun _ _ _ _ => 1, fun _ _ _ _ _ _ _ _ _ ht => absurd (hNw ht.1).1.1 ht.2,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht => absurd (hNw ht.1).1.1 ht.2,
      fun _ _ _ _ _ _ _ => continuousOn_const⟩

end GaugeAnalysis.MarkedExamples

end
