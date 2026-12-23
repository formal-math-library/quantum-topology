/-
Coherent sides of the walls over a necklace and official consistent orientations.
-/
import Canon.Lemmas.Links2.Proofs.WallSpace.TwoSidedFamily
import Canon.Published2.WallSpace.Orientation
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Descent

/-!
# Coherent sides of the walls over a necklace

Over a necklace of circles in a surface the proofs choose a side of every wall of a simply connected
covering.  The choice is coherent if no two disjoint walls face away from each other.  Walls that
cross have points in all four corners, so the chosen half-spaces then meet in pairs, and this is the
official notion of a consistent orientation of the walls.

## Main result

* `Published2.Links.WallSpace.isCoherent_iff`
-/

open Canon NormalSurfaces.Conjugacy Set
open scoped Manifold

namespace Published2.Links.WallSpace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} {E : Type*} [TopologicalSpace E] {p : E → F} [T2Space F]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {hp : IsCoveringMap p}

variable (N hp) in
/-- Finitely many walls over a necklace separate two points. -/
theorem finite_sepWalls_necklace (u v : E) : (sepWalls (N.family hp) u v).Finite :=
  have : NeZero n := ⟨by have := N.four_le; omega⟩
  finite_sepWalls u v

/-- The centre of a tile lies in the halves of the walls on its sides. -/
private theorem mem_halfSet {q : Bool × Bool} {σ : F → E} (h : IsTile N p q σ)
    (W : (N.family hp).Wall) {c : Bool}
    (hc : (N.family hp).configuration.side W (σ (N.model q 0)) = c) :
    σ (N.model q 0) ∈ halfSet W c :=
  ⟨h.notMem_wall (quarter_subset q (model_zero_mem q)).1
    (quarter_subset q (model_zero_mem q)).2 W, hc⟩

/-- Two different walls with a common point have points in all four corners. -/
private theorem nonempty_of_crossing {U T : (N.family hp).Wall} (hUT : U ≠ T) {x : E}
    (hU : x ∈ U.1.2) (hT : x ∈ T.1.2) (c d : Bool) : (halfSet U c ∩ halfSet T d).Nonempty := by
  have hplane : N.plane U.1.1 ≠ N.plane T.1.1 := fun e =>
    disjoint_left.1 (N.disjoint_of_plane_eq _ _
      (fun e' => hUT (TwoSidedFamily.Wall.eq_of_mem e' hU hT)) e) (U.proj_mem hU) (T.proj_mem hT)
  have hzero : ∀ b, N.height b (p x) = 0 := fun b => by
    rcases eq_or_ne b (N.plane U.1.1) with rfl | hb
    · exact N.height_eq_zero (U.proj_mem hU)
    · rw [Bool.eq_not.2 hb, ← Bool.eq_not.2 hplane.symm]
      exact N.height_eq_zero (T.proj_mem hT)
  obtain ⟨q, hqU, hqT⟩ : ∃ q : Bool × Bool,
      quarterSign q (N.plane U.1.1) = c ∧ quarterSign q (N.plane T.1.1) = d := by
    rw [Bool.eq_not.2 hplane.symm]
    cases N.plane U.1.1
    exacts [⟨(c, d), rfl, rfl⟩, ⟨(d, c), rfl, rfl⟩]
  have hq : p x ∈ N.closedQuarter q := mem_closedQuarter_iff.2 fun b => by rw [hzero, mul_zero]
  obtain ⟨z, hz, hzx⟩ := (N.isDiscModel q).image_closedBall.superset hq
  obtain ⟨σ, hσ, hσe⟩ := exists_tile hp q hz hzx.symm
  rw [hzx] at hσe
  exact ⟨_, mem_halfSet hσ U ((hσ.side_wall hq (hσe.symm ▸ hU)).trans hqU),
    mem_halfSet hσ T ((hσ.side_wall hq (hσe.symm ▸ hT)).trans hqT)⟩

/-- A half of a wall meets both halves of every wall that lies in it. -/
private theorem nonempty_of_side_eq {U T : (N.family hp).Wall} (hUT : Disjoint U.1.2 T.1.2) {b : E}
    (hb : b ∈ T.1.2) (d : Bool) :
    (halfSet U ((N.family hp).configuration.side U b) ∩ halfSet T d).Nonempty := by
  obtain ⟨q, σ, x, hσ, hx, rfl, hd⟩ := exists_tile_beyond T hb d
  exact ⟨_, mem_halfSet hσ U (hσ.side_eq hx fun h => disjoint_left.1 hUT h hb).symm,
    mem_halfSet hσ T hd⟩

/-- **Coherent sides** of the walls over a necklace are the same as official consistent orientations
of the walls, for all necklaces and all simply connected coverings. -/
theorem isCoherent_iff {s : (N.family hp).Wall → Bool} :
    IsCoherent N hp s ↔ Published2.WallSpace.IsConsistent
      (ofFamily (N.family hp) (finite_sepWalls_necklace N hp))
      fun W => sideOf (finite_sepWalls_necklace N hp) W (s W) := by
  constructor
  · intro h U T
    suffices (halfSet U (s U) ∩ halfSet T (s T)).Nonempty from
      this.imp fun _ hx => ⟨mem_halfSpace_iff.2 hx.1.2, mem_halfSpace_iff.2 hx.2.2⟩
    obtain ⟨a, ha⟩ := exists_mem_wall U
    obtain ⟨b, hb⟩ := exists_mem_wall T
    rcases eq_or_ne U T with rfl | hUT
    · rw [inter_self]
      exact halfSet_nonempty U (s U)
    rcases disjoint_or_nonempty_inter U.1.2 T.1.2 with hd | ⟨x, hxU, hxT⟩
    · by_cases hs : s U = (N.family hp).configuration.side U b
      · rw [hs]
        exact nonempty_of_side_eq hd hb _
      · rw [h U T hd a ha b hb hs, inter_comm]
        exact nonempty_of_side_eq hd.symm ha _
    · exact nonempty_of_crossing hUT hxU hxT _ _
  · intro h U T hd a ha b hb hs
    obtain ⟨z, hzU, hzT⟩ := h U T
    rw [mem_halfSpace_iff] at hzU hzT
    exact hzT.symm.trans (isCoherent_side z U T hd a ha b hb fun e => hs (hzU.symm.trans e))

end Published2.Links.WallSpace
