/-
Regions which can be pushed inwards.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.FurtherNotions.TransverseEnds.DentExit
import Canon.Lemmas.FurtherNotions.TransverseEnds.DentPush
import Canon.Lemmas.FurtherNotions.TransverseEnds.Strict

/-!
# Regions which can be pushed inwards

A manifold with corners can be pushed inwards near every compact set, a convex region of a vector
space everywhere, and a thickened surface with a dent near the side of the dent.

## Main results

* `FurtherNotions.TransverseEnds.isPushable_univ`: manifolds.
* `FurtherNotions.TransverseEnds.isPushable_of_convex`: convex regions.
* `FurtherNotions.TransverseEnds.isPushable_dent`: thickened surfaces with a dent.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {K : Set W}

/-- **A manifold can be pushed inwards** near every compact set. -/
theorem isPushable_univ [FiniteDimensional ℝ E] (hK : IsCompact K) : IsPushable I univ K :=
  ⟨(exists_isInwardPush hK).imp fun _ h => h.1, fun _ h ha => ha.velocity_ne h.2.2.1
    (fun _ _ _ => mem_univ _) fun _ _ _ _ => detectsBoundaryAt_univ _⟩

/-- **A convex region of a vector space can be pushed inwards.** -/
theorem isPushable_of_convex {N : Set E} (hN : Convex ℝ N) (hNi : (interior N).Nonempty) :
    IsPushable 𝓘(ℝ, E) N N :=
  ⟨⟨_, isInwardPush_of_convex hN hNi.some_mem⟩, fun _ h ha => ha.velocity_ne h.2.2.1
    (fun j q hq => (h.2.2.2.2.2.2.1 j q hq).1) fun j q hq _ =>
      detectsBoundaryAt_of_convex hN hNi (h.2.2.2.2.2.2.1 j q hq).1⟩

/-- **A thickened surface with a dent can be pushed inwards** near the side of the dent.  Below the
height `3/4` the region `N` is the complement of the open disc `D (unit disc)` times `[0, 1]`. -/
theorem isPushable_dent {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [T2Space F]
    [IsManifold J ∞ F] {D : EuclideanSpace ℝ (Fin 2) → F} (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N : Set (F × unitInterval)}
    (hN : ∀ x : F × unitInterval, (x.2 : ℝ) < 3 / 4 → (x ∈ N ↔ x ∈ Dent.outer D)) :
    IsPushable (J.prod (𝓡∂ 1)) N
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) ≤ 5 / 8}) := by
  refine ⟨⟨_, isInwardPush_dentPush hJ hD hN⟩, fun {k n m ξ b a} hK h ha => ha.velocity_ne h.2.2.1
    (fun j q hq => (h.2.2.2.2.2.2.1 j q hq).1) fun j q hq hq1 c hc hc0 hpos => ?_⟩
  have hmem : a j q ∈ (D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) ≤ 5 / 8} := by
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    obtain ⟨s, t⟩ := q
    rcases hq1 with h1 | h1 <;> simp only at h1 <;> subst h1
    · rw [(hi t hq.2).1]
      exact hK i _ ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
    · rw [(hi t hq.2).2]
      exact hK i' _ hq.2
  obtain ⟨⟨u, hu, hau⟩, ht⟩ := hmem
  have hq2 : a j q = (D u, (a j q).2) := Prod.ext hau.symm rfl
  rw [hq2] at hc0 hpos
  exact eventually_notMem_regionBoundary_dent hJ hD hN (by simpa using hu)
    (lt_of_le_of_lt ht (by norm_num))
      (hc 0 (left_mem_Icc.2 zero_le_one)).continuousWithinAt hc0 hpos

end FurtherNotions.TransverseEnds
