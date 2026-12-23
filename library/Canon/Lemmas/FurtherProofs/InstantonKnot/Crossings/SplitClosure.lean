/-
Closures of braids with a free last strand.
-/
import Canon.Knot.SplitLink
import Canon.Lemmas.Braid.ClosedBraid.LiftedStrand
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The closure of a braid with a free last strand is split

The free strand closes to the circle of radius 1 about the axis, and the other strands stay at
distance at least 2 from the axis.

## Main statement

* `InstantonKnot.isSplitLink_of_isClosure_inclSucc`: the closure is a split link.
-/

open scoped Manifold
open Braid Braid.ClosedBraid Knot

namespace FurtherProofs.InstantonKnot

/-- The closure of a braid with a free last strand is a split link. -/
theorem isSplitLink_of_isClosure_inclSucc {n m : ℕ} (α : BraidGroup (n + 1))
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure (BraidGroup.inclSucc (n + 1) α) L) : L.IsSplitLink := by
  obtain ⟨W, rfl⟩ := BraidGroup.mk_surjective _ α
  obtain ⟨w, rfl⟩ := Quot.exists_rep W
  obtain ⟨v, L₁, hv, h₁, hL₁⟩ := h
  obtain ⟨L₂, ⟨f, hf, hL₂⟩, h₁₂⟩ :=
    h₁.exists_isotopic_of_mk_eq (hv.trans (BraidGroup.mk_map_liftLetter w).symm)
  obtain ⟨c, hc, -⟩ := hf (Fin.last (n + 1))
  obtain ⟨d, hd, -⟩ := hf (Fin.castSucc 0)
  have hfc : f c = Fin.last (n + 1) := ((sameCycle_map_liftLetter_last w).1 hc.symm).symm
  have hnorm : ∀ p θ, ‖cyl p θ‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := fun p θ => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cyl_apply_zero, cyl_apply_one,
      cyl_apply_two]
    linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq θ
  refine ⟨L₂, 0, 3 / 2, {c}, hL₁.symm.trans h₁₂, Set.singleton_nonempty c, ⟨d, ?_⟩, ?_, ?_⟩
  · rintro rfl
    rw [hfc, sameCycle_map_liftLetter_last] at hd
    exact (Fin.castSucc_lt_last _).ne' hd
  · rintro _ rfl t
    rw [dist_zero_right, hL₂, hfc, strandPos_map_liftLetter_last]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hnorm]
    norm_num
  · intro e he t
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 fun hk : f e = Fin.last (n + 1) =>
      he ((hf (Fin.last (n + 1))).unique (hk ▸ .refl _ _) hc)
    rw [dist_zero_right, hL₂, ← hk, strandPos_map_liftLetter_castSucc]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hnorm]
    nlinarith [one_le_strandPos_fst w k
      (Function.minimalPeriod (strandPerm (w.map liftLetter)) k.castSucc * t)]

end FurtherProofs.InstantonKnot
