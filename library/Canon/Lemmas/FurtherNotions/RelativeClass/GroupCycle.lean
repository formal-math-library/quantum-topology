/-
Bar chains bounded by the boundary loops of a surface come from a fundamental cycle.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.Goldman.Parabolic.FundamentalClass
import Canon.Lemmas.FurtherNotions.RelativeClass.BoundaryCycle
import Canon.Lemmas.Surface.StandardGenerators.Existence

/-!
# The relative fundamental class in the bar complex

Let a compact connected oriented surface have boundary. Its fundamental group is free, so two bar
chains with the same boundary differ by a boundary. Hence every bar chain whose boundary is the sum
of the boundary loops comes from a fundamental cycle of the surface bounded by the boundary
circles.

## Main results

* `FurtherNotions.sub_mem_boundaries₂`: bar chains with the same boundary.
* `FurtherNotions.exists_isFundamentalCycle_edgePair`: the fundamental cycle.
-/

open Set Function Module AlgebraicTopology CategoryTheory Simplicial Goldman Surface
open FundamentalGroup (Concat)
open scoped Manifold ContDiff

attribute [-simp] FundamentalGroup.Concat.one_eq_mk_refl

noncomputable section

namespace FurtherNotions

/-- **Bar chains with the same boundary** differ by a boundary, in the group of a surface with
boundary. -/
theorem sub_mem_boundaries₂ {π : Type} [Group π] {g r : ℕ} {a b : Fin g → π} {c : Fin r → π}
    (h : IsPresentedBySurfaceRelation a b c) (hr : 0 < r) {z z' : π × π →₀ ℤ}
    (hz : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z =
      (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z') :
    z - z' ∈ groupHomology.boundaries₂ (Rep.trivial ℤ π ℤ) :=
  sub_mem_boundaries₂_of_forall hz fun hf h1 => h.linearCombination_eq hr hf h1 hz

/-- The loop through a closed path runs along the chosen path of its base point. -/
theorem edgeLoop_pathSimplex {S : Type} [TopologicalSpace S] {x : S} (q : ∀ y, Path x y) {y : S}
    (l : Path y y) :
    edgeLoop q (Hurewicz.pathSimplex l) = Concat.mk ((q y).trans (l.trans (q y).symm)) :=
  congrArg MulOpposite.op
    (closedUp_congr q _ l fun t => Hurewicz.simplexPath_pathSimplex_apply l t)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {r : ℕ} {γ : Fin r → ℝ → S}

/-- The group of a compact connected oriented surface with boundary has a presentation with a
puncture. -/
theorem exists_isPresentedBySurfaceRelation (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) : ∃ (g r : ℕ) (a b : Fin g → Concat S x)
      (c : Fin r → Concat S x), IsPresentedBySurfaceRelation a b c ∧ 0 < r := by
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  obtain ⟨a, b, c, h, γ, -, -, hU, -⟩ :=
    CompactOriented.exists_presentedBySurfaceRelation_boundary ⟨o, hg⟩ x
  obtain ⟨i, -⟩ := mem_iUnion.1 (hU.ge hb.some_mem)
  exact ⟨g, _, a, b, c, h, i.pos⟩

/-- **Bar chains bounded by the boundary loops** come from a fundamental cycle that is bounded by
the boundary circles, along paths that give the loops. -/
theorem exists_isFundamentalCycle_edgePair (hγ : ∀ j, IsPositiveBoundaryCircle o (γ j))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hU : (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S) (p : ∀ j, Path x (γ j 0))
    (l : ∀ j, Path (γ j 0) (γ j 0)) (hl : ∀ j (t : unitInterval), l j t = γ j t)
    {z : Concat S x × Concat S x →₀ ℤ}
    (hz : (groupHomology.d₂₁ (Rep.trivial ℤ (Concat S x) ℤ)).hom z =
      ∑ j, Finsupp.single (Concat.mk ((p j).trans ((l j).trans (p j).symm))) 1)
    (h0 : r = 0 → IsFundamentalGroupCycle o x z) :
    ∃ (w : singularChain S 2) (q : ∀ y, Path x y), Manifold.IsFundamentalCycle o w ∧
      singularChainBoundary S 2 w = ∑ j, Finsupp.single (Hurewicz.pathSimplex (l j)) 1 ∧
      (∀ j, edgeLoop q (Hurewicz.pathSimplex (l j)) =
        Concat.mk ((p j).trans ((l j).trans (p j).symm))) ∧
      z - Finsupp.mapDomain (edgePair q) w ∈
        groupHomology.boundaries₂ (Rep.trivial ℤ (Concat S x) ℤ) := by
  classical
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : BoundarylessManifold (𝓡∂ 2) S :=
      ModelWithCorners.Boundaryless.of_boundary_eq_empty (by simpa using hU.symm)
    obtain ⟨w, q, hw, hzw⟩ := h0 rfl
    exact ⟨w, q, hw, by rw [hw.boundary_eq_zero, Finset.sum_of_isEmpty], fun j => j.elim0, hzw⟩
  obtain ⟨w, hw, hdw⟩ := exists_isFundamentalCycle_boundary_eq_sum hγ hd hU l hl
  obtain ⟨q, hq⟩ : ∃ q : ∀ y, Path x y, ∀ j, q (γ j 0) = p j := by
    refine ⟨fun y => if h : ∃ j, γ j 0 = y then (p h.choose).cast rfl h.choose_spec.symm else
      PathConnectedSpace.somePath x y, fun j => ?_⟩
    have h : ∃ i, γ i 0 = γ j 0 := ⟨j, rfl⟩
    have hi : h.choose = j := by
      by_contra hne
      exact (hd hne).ne_of_mem (mem_range_self 0) (mem_range_self 0) h.choose_spec
    refine (dif_pos h).trans (Path.ext (funext fun t => ?_))
    rw [Path.cast_coe, hi]
  have hloop : ∀ j, edgeLoop q (Hurewicz.pathSimplex (l j)) =
      Concat.mk ((p j).trans ((l j).trans (p j).symm)) := fun j => by
    rw [edgeLoop_pathSimplex, hq]
  refine ⟨w, q, hw, hdw, hloop, ?_⟩
  obtain ⟨_, _, _, _, _, h, hr'⟩ :=
    exists_isPresentedBySurfaceRelation o x ⟨_, (hγ ⟨0, hr⟩).2.2.2.1⟩
  refine sub_mem_boundaries₂ h hr' ?_
  rw [hz, d₂₁_trivial_apply, linearCombination_boundary_edgePair, hdw, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single, hloop]

end FurtherNotions
