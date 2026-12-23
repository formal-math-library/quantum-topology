/-
Thinning a tube of a knot to an open embedding of the product of the circle and the plane.
-/
import Canon.Knot.Peripheral
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open tubes with a given core

The image of the solid torus of a tube is a neighbourhood of the core, so the points that it
sends into the interior of that image contain a product `S¹ × B` with a small disc `B`.  Squeezing
the plane onto `B` turns the tube into an open embedding of `S¹ × ℂ` with the same core.
-/

open Set Topology Metric

namespace Knot

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- A subset with a tube is the core `f (S¹ × {0})` of an open embedding `f` of `S¹ × ℂ`. -/
theorem IsTube.exists_isOpenEmbedding_core (h : IsTube K ν) :
    ∃ f : Circle × ℂ → M, IsOpenEmbedding f ∧ range (fun z => f (z, 0)) = K := by
  obtain ⟨he, hK, hnb⟩ := h
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hcore : range (fun z => ν (z, o)) = K := by
    rw [← hK]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, o), rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, congrArg ν (Prod.ext rfl (Subtype.ext hw.symm))⟩
  have hint : K ⊆ interior (range ν) := subset_interior_iff_mem_nhdsSet.2 hnb
  obtain ⟨a, b, -, hb, hua, hob, hab⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := o))
    (isOpen_interior.preimage he.continuous) <| by
      rintro ⟨z, w⟩ ⟨-, rfl⟩
      exact hint (hcore ▸ mem_range_self z)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.1 hb o (hob rfl)
  -- the plane squeezed onto a small disc inside the closed unit disc
  let r : ℝ := min ρ 1
  have hr : 0 < r := lt_min hρ one_pos
  let u := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hu : IsOpenEmbedding u :=
    u.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hlt : ∀ w, ‖u w‖ < r := fun w => mem_ball_zero_iff.1 <|
    OpenPartialHomeomorph.univBall_target (0 : ℂ) hr ▸
      u.map_source (OpenPartialHomeomorph.univBall_source (0 : ℂ) r ▸ mem_univ w)
  let v : ℂ → closedBall (0 : ℂ) 1 :=
    fun w => ⟨u w, mem_closedBall_zero_iff.2 ((hlt w).le.trans (min_le_right _ _))⟩
  have hv : IsOpenEmbedding v :=
    ⟨IsEmbedding.subtypeVal.of_comp_iff.1 hu.isEmbedding,
      by
        rw [← Subtype.val_injective.preimage_image (range v), ← range_comp]
        exact hu.isOpen_range.preimage continuous_subtype_val⟩
  let j : Circle × ℂ → Circle × closedBall (0 : ℂ) 1 := Prod.map id v
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap hv
  have hjint : ∀ p, ν (j p) ∈ interior (range ν) := fun p =>
    hab ⟨hua (mem_univ _), hρb <| by
      rw [mem_ball, Subtype.dist_eq, dist_zero_right]
      exact (hlt p.2).trans_le (min_le_left _ _)⟩
  refine ⟨ν ∘ j, ⟨he.comp hj.isEmbedding, ?_⟩, ?_⟩
  · obtain ⟨O, hO, hOe⟩ := he.isInducing.isOpen_iff.1 hj.isOpen_range
    convert hO.inter (isOpen_interior (s := range ν)) using 1
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨hOe.symm.subset (mem_range_self p), hjint p⟩
    · obtain ⟨q, rfl⟩ := interior_subset hy.2
      obtain ⟨p, rfl⟩ := hOe.subset hy.1
      exact ⟨p, rfl⟩
  · have h0 : v 0 = o := Subtype.ext (OpenPartialHomeomorph.univBall_apply_zero _ _)
    simpa [j, h0, Function.comp_def] using hcore

end Knot
