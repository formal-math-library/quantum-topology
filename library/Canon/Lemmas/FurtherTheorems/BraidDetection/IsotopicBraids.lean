/-
A tangle isotopic to a braid is isotopic to a braid relative to the boundary.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.MovingEnds
import Canon.Lemmas.FurtherTheorems.BraidDetection.Deformation

/-!
# Tangles isotopic to braids

A smooth family from a braid to a tangle, in which the ends may move in any way, is a family of
upward arcs whose first member rises.  After the motion of the ends has been undone it extends to an
isotopy of the cylinder relative to the boundary, which carries the tangle to a braid with the same
ends.

## Main results

* `FurtherTheorems.BraidDetection.exists_braid_isotopicRelBoundary`: a tangle that is moved to a braid
  is isotopic to a braid relative to the boundary.
-/

open Set Filter Topology Metric Knot
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.BraidDetection

open FloerLinks.GrigsbyNi

variable {n : ℕ}

/-- The arcs of a family of upward arcs, extended smoothly beyond their ends. -/
theorem exists_isUpSystem (α : ArcFamily n) :
    ∃ a : ℝ → Fin n → ℝ → ℂ × ℝ, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 i p.2) ∧
      (∀ u, IsUpSystem (a u)) ∧ (∀ u i, EqOn (a u i) (α.arc u i) (Icc 0 1)) ∧
      ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (a u i) t = derivWithin (α.arc u i) (Icc 0 1) t := by
  have hm := α.isArcMotion
  choose g hg hgm using exists_extended_motion hm
  have hgs : ∀ u i, ContDiff ℝ ∞ fun t => g i (u, t) := fun u i =>
    (hg i).comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => g i (u, t)) t =
      derivWithin (α.arc u i) (Icc 0 1) t := fun u i t ht => by
    rw [← derivWithin_congr (hgm i u) (hgm i u ht)]
    exact ((hgs u i).differentiable (by simp) t).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht) |>.symm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun u i t => g i (u, t), hg, fun u => ⟨fun i => ⟨hgs u i, fun t ht => ?_,
    fun t ht t' ht' he => ?_, fun t ht => ?_, ?_, ?_, ?_⟩, fun i j t ht t' ht' he => ?_⟩,
    fun u i => hgm i u, hder⟩
  · rw [hder u i t ht]
    exact hm.derivWithin_ne_zero u i t ht
  · exact (hm.injective u i i t ht t' ht' ((hgm i u ht).symm.trans (he.trans (hgm i u ht')))).2
  · show g i (u, t) ∈ openCylinder
    rw [show g i (u, t) = _ from hgm i u (Ioo_subset_Icc_self ht)]
    exact hm.mem_openCylinder u i t ht
  · show ‖(g i (u, 0)).1‖ < 1 ∧ (g i (u, 0)).2 = 0
    rw [show g i (u, 0) = _ from hgm i u h0]
    exact ⟨mem_ball_zero_iff.1 (hm.zero_mem u i).1, α.height_zero u i⟩
  · show ‖(g i (u, 1)).1‖ < 1 ∧ (g i (u, 1)).2 = 1
    rw [show g i (u, 1) = _ from hgm i u h1]
    exact ⟨mem_ball_zero_iff.1 (hm.one_mem u i).1, α.height_one u i⟩
  · rintro t (rfl | rfl)
    · rw [hder u i 0 h0]
      exact hm.zero_transverse u i
    · rw [hder u i 1 h1]
      exact hm.one_transverse u i
  · exact (hm.injective u i j t ht t' ht' ((hgm i u ht).symm.trans (he.trans (hgm j u ht')))).1

/-- **A tangle that is moved to a braid, its ends moving in any way, is isotopic to a braid relative
to the boundary.** -/
theorem exists_braid_isotopicRelBoundary {T B : BalancedTangle n 0} (hB : B.IsBraid)
    (hT : Relation.EqvGen BalancedTangle.IsMovedTo T B) :
    ∃ B' : BalancedTangle n 0, B'.IsBraid ∧ T.IsotopicRelBoundary B' := by
  obtain ⟨α, hα1, hα0⟩ := ArcFamily.exists_of_isMovedTo hB (hT.symm _ _)
    (BalancedTangle.IsotopicRelBoundary.refl T)
  obtain ⟨a, ha, hup, haα, hder⟩ := exists_isUpSystem α
  obtain ⟨H, hH, hr⟩ := exists_isotopy_rising_of_motion a ha hup fun i t ht => by
    rw [hder 0 i t ht]
    exact hα0 i t ht
  obtain ⟨B', hB', hS⟩ := exists_braid_isotopicRelBoundary_of_rising (hup 1).tangle
    (fun i => ⟨((hup 1).arc i).zero.2, ((hup 1).arc i).one.2⟩) hH hr
  have hcar : (hup 1).tangle.carrier = T.carrier := by
    rw [← hα1, BalancedTangle.carrier_eq_iUnion]
    exact iUnion_congr fun i => image_congr (haα 1 i)
  rw [BalancedTangle.IsotopicRelBoundary, hcar] at hS
  exact ⟨B', hB', hS⟩

end FurtherTheorems.BraidDetection

end
