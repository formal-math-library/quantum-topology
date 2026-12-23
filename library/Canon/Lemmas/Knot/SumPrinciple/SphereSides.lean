/-
The two sides of a presented sphere of Euclidean three-space.
-/
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere
import Canon.Lemmas.Topology.PathAvoidBall
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The two sides of a presented sphere

The image of the unit sphere under a homeomorphism of `ℝ³` has two sides: the images of the open
unit ball and of the complement of the closed unit ball.  Each side is open and connected, and the
sphere is the frontier of both.  Consequently the two half-spaces of a chart in which the sphere
is the plane `x = 0` go to different sides.

## Main results

* `Knot.IsPresentedSphere.exists_sides`: the two sides of a presented sphere.
* `Knot.image_halfSpaces_subset_sides`: the two half-spaces of a chart go to different sides.
-/

open Set Metric

namespace Knot

section Sides

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The image of the unit sphere of a real normed space of dimension at least two under a
homeomorphism of the space has two sides, the images of the open unit ball and of the complement
of the closed unit ball: they are open, connected and disjoint, they cover the complement of the
image of the sphere, which is the frontier of both, and the first is bounded. -/
theorem exists_sides_of_homeomorph (hF : 1 < Module.rank ℝ F) [ProperSpace F] (H : F ≃ₜ F) :
    ∃ A B : Set F, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (H '' sphere 0 1)ᶜ ∧ closure A = A ∪ H '' sphere 0 1 ∧
      closure B = B ∪ H '' sphere 0 1 ∧ Bornology.IsBounded A := by
  refine ⟨H '' ball 0 1, H '' (closedBall 0 1)ᶜ, H.isOpenMap _ isOpen_ball,
    H.isOpenMap _ isClosed_closedBall.isOpen_compl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((convex_ball (0 : F) 1).isConnected ⟨0, by simp⟩).image _ H.continuous.continuousOn
  · exact (isPathConnected_compl_closedBall hF zero_le_one).isConnected.image _
      H.continuous.continuousOn
  · exact (disjoint_image_iff H.injective).2
      (disjoint_compl_right.mono_left ball_subset_closedBall)
  · rw [← image_union, ← image_compl_eq H.bijective]
    congr 1
    ext x
    simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
      mem_sphere_zero_iff_norm, not_le]
    constructor
    · rintro (h | h)
      · exact h.ne
      · exact h.ne'
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl h
      · exact Or.inr h
  · rw [← H.image_closure, closure_ball (0 : F) one_ne_zero, ← image_union]
    congr 1
    ext x
    simp only [mem_closedBall_zero_iff, mem_union, mem_ball_zero_iff, mem_sphere_zero_iff_norm]
    exact le_iff_lt_or_eq
  · rw [← H.image_closure, closure_compl, interior_closedBall (0 : F) one_ne_zero, ← image_union]
    congr 1
    ext x
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_union, mem_closedBall_zero_iff,
      not_le, mem_sphere_zero_iff_norm]
    rw [le_iff_lt_or_eq, eq_comm]
  · exact ((isCompact_closedBall (0 : F) 1).image H.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)

end Sides

section Chart

variable {S A B : Set (EuclideanSpace ℝ (Fin 3))}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Let the complement of `S` be the union of two disjoint open sets `A` and `B` whose closures
contain `S`, and let `τ` be a continuous open map of `ℝ³` under which `S` corresponds to the
plane `x = 0`.  Then the two open half-spaces go to different sides. -/
theorem image_halfSpaces_subset_sides (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hABS : A ∪ B = Sᶜ) (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) (hτ : Continuous τ)
    (hτo : IsOpenMap τ) (hτS : ∀ x, τ x ∈ S ↔ x 0 = 0) :
    (τ '' {x | x 0 < 0} ⊆ A ∧ τ '' {x | 0 < x 0} ⊆ B) ∨
      (τ '' {x | x 0 < 0} ⊆ B ∧ τ '' {x | 0 < x 0} ⊆ A) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hlin : IsLinearMap ℝ fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).toLinearMap.isLinear
  have hneg : IsPreconnected (τ '' {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0}) :=
    ((convex_halfSpace_lt hlin 0).isPreconnected).image _ hτ.continuousOn
  have hpos : IsPreconnected (τ '' {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0}) :=
    ((convex_halfSpace_gt hlin 0).isPreconnected).image _ hτ.continuousOn
  have hnegS : τ '' {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0} ⊆ A ∪ B := by
    rw [hABS]
    rintro _ ⟨x, hx, rfl⟩ h
    exact (ne_of_lt hx) ((hτS x).1 h)
  have hposS : τ '' {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0} ⊆ A ∪ B := by
    rw [hABS]
    rintro _ ⟨x, hx, rfl⟩ h
    exact (ne_of_gt hx) ((hτS x).1 h)
  -- the two half-spaces cannot go to the same side `U` when `S` lies in the closure of `V`
  have key : ∀ U V : Set (EuclideanSpace ℝ (Fin 3)), Disjoint U V → U ∪ V = Sᶜ →
      S ⊆ closure V → τ '' {x | x 0 < 0} ⊆ U → τ '' {x | 0 < x 0} ⊆ U → False := by
    intro U V hUV hUVS hSV h1 h2
    have h0 : τ 0 ∈ S := (hτS 0).2 (by simp)
    obtain ⟨q, hqr, hqV⟩ := mem_closure_iff.1 (hSV h0) (range τ) hτo.isOpen_range ⟨0, rfl⟩
    obtain ⟨y, rfl⟩ := hqr
    have hyS : τ y ∉ S := by
      have : τ y ∈ Sᶜ := hUVS ▸ Or.inr hqV
      exact this
    have hy0 : y 0 ≠ 0 := fun h => hyS ((hτS y).2 h)
    rcases lt_or_gt_of_ne hy0 with h | h
    · exact Set.disjoint_left.1 hUV (h1 ⟨y, h, rfl⟩) hqV
    · exact Set.disjoint_left.1 hUV (h2 ⟨y, h, rfl⟩) hqV
  rcases hneg.subset_or_subset hA hB hAB hnegS with h1 | h1 <;>
    rcases hpos.subset_or_subset hA hB hAB hposS with h2 | h2
  · exact (key A B hAB hABS hSB h1 h2).elim
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact (key B A hAB.symm (by rw [union_comm]; exact hABS) hSA h1 h2).elim

end Chart

namespace IsPresentedSphere

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- A presented sphere is the image of the unit sphere under a homeomorphism of `ℝ³`. -/
theorem exists_homeomorph (hS : IsPresentedSphere S) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), H '' sphere 0 1 = S := by
  obtain ⟨O, -, ⟨p₀, hp₀⟩, hO⟩ := hS
  obtain ⟨H, -, hH, -⟩ := hO p₀ hp₀
  exact ⟨H, hH⟩

/-- **The two sides of a presented sphere.**  The complement of a presented sphere `S` is the
union of two disjoint connected open sets, and `S` is the frontier of both; one of them is
bounded. -/
theorem exists_sides (hS : IsPresentedSphere S) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 3)), IsOpen A ∧ IsOpen B ∧ IsConnected A ∧
      IsConnected B ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧ closure A = A ∪ S ∧ closure B = B ∪ S ∧
      Bornology.IsBounded A := by
  obtain ⟨H, rfl⟩ := hS.exists_homeomorph
  have hF : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact exists_sides_of_homeomorph hF H

end IsPresentedSphere

end Knot
