/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.ClosedBox
import Canon.Lemmas.KTheory.Sections.ConvexCell
import Canon.Lemmas.KTheory.Sections.Pieces

/-!
# Restriction from a compact convex body to a point

Let a compact group fix the values of coordinates that embed the base, with a compact convex body
in their image.  A homeomorphism of the coordinate space takes the body to a closed box, so
restriction from the part over the body to each of its points is bijective.

## Main results

* `KTheory.CompactOperatorBundle.bijective_pullK_point_of_convex`: the bijection.
-/

open Function Set Topology Metric
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [LocallyCompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- A compact convex body is a closed box after a homeomorphism of the whole space. -/
theorem exists_homeomorph_image_eq_Icc [Fintype ι] {s : Set (ι → ℝ)} (hs : Convex ℝ s)
    (hsc : IsCompact s) (hsi : (interior s).Nonempty) :
    ∃ e : (ι → ℝ) ≃ₜ (ι → ℝ), e '' s = Icc (-1) 1 := by
  obtain ⟨e, -, he, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hsi hsc.isBounded
  refine ⟨e, ?_⟩
  rw [hsc.isClosed.closure_eq] at he
  rw [he]
  ext v
  simp [pi_norm_le_iff_of_nonneg, abs_le, Pi.le_def, forall_and]

variable [T2Space G] [Fintype ι] {c : X → ι → ℝ}

/-- **Restriction from a compact convex body to a point of it is bijective.** -/
theorem bijective_pullK_point_of_convex (hc : IsEmbedding c) {s : Set (ι → ℝ)} (hs : Convex ℝ s)
    (hsc : IsCompact s) (hsi : (interior s).Nonempty) (hsr : s ⊆ range c)
    (hG : ∀ (g : G) x, c (g • x) = c x) {A S : SubMulAction G X} (hA : (A : Set X) = c ⁻¹' s)
    {x : X} (hS : (S : Set X) = {x}) (h : MapsTo id (S : Set X) A)
    (hp : IsProperMap (h.restrict id (S : Set X) A)) (j : ℕ) :
    Bijective (τ.isBundleMap_id.pullK h hp j) := by
  classical
  obtain ⟨e, he⟩ := exists_homeomorph_image_eq_Icc hs hsc hsi
  have hG' : ∀ (g : G) y, (e ∘ c) (g • y) = (e ∘ c) y := fun g y => congrArg e (hG g y)
  have hr : Icc (-1 : ι → ℝ) 1 ⊆ range (e ∘ c) := by
    rw [← he, range_comp]
    exact image_mono hsr
  have hA' : A = boxSet hG' (-1) 1 := SetLike.coe_injective <| hA.trans <| by
    show c ⁻¹' s = e ∘ c ⁻¹' Icc (-1) 1
    rw [preimage_comp, ← he, preimage_image_eq _ e.injective]
  have hxA : x ∈ (A : Set X) := h (hS ▸ mem_singleton x)
  have hx : e (c x) ∈ Icc (-1 : ι → ℝ) 1 := by
    rw [hA] at hxA
    exact he ▸ mem_image_of_mem e hxA
  have hS' : S = boxSet hG' (e (c x)) (e (c x)) := SetLike.coe_injective <| hS.trans <| by
    show {x} = e ∘ c ⁻¹' Icc (e (c x)) (e (c x))
    rw [Icc_self, preimage_comp]
    ext y
    simp [hc.injective.eq_iff]
  have hbij := τ.isPointwise_boxRestriction hG' (e.isEmbedding.comp hc) hr le_rfl
    (neg_le_self zero_le_one) le_rfl j (e (c x)) hx.1 hx.2
  subst hA' hS'
  exact hbij

end KTheory.CompactOperatorBundle
