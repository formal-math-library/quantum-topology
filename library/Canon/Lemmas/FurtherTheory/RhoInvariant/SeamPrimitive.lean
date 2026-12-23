/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Seam
import Canon.Lemmas.FurtherTheory.RhoInvariant.Deformation

/-!
# Primitives of twisted cocycles on two pieces

Let a space be covered by two closed pieces with a collared common part.  A twisted cocycle which
is the coboundary of one cochain on the first piece and of another one on the second piece is a
coboundary if the two cochains agree on the common part.

## Main results

* `FurtherTheory.RhoInvariant.exists_coboundary_eq_of_seam`: the common primitive.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology
open TopManifold TopManifold.IsEquivariantL2Signature SingularSimplex TopologicalFour
open TopologicalFour.InfiniteRank FarTopology.Rho

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}

/-- **Excision.**  A cocycle that vanishes on the second piece of a collapse and is on the first
one the coboundary of a cochain that vanishes on the common part is a coboundary. -/
theorem exists_coboundary_eq_of_collapse (ha : IsGroupCocycle a) {A B : Set X} (c : Collapse A B)
    (hB : ∀ x ∈ B, ∀ t, c.H (t, x) ∈ B) {φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hφ : equivariantCoboundary a φ = 0) (hφB : φ ∈ vanishingCochains B (n + 1))
    {y : singularCochain X (MonoidAlgebra ℂ Γ) n}
    (hy : φ - equivariantCoboundary a y ∈ vanishingCochains A (n + 1))
    (h0 : y ∈ vanishingCochains (A ∩ B) n) : ∃ w, equivariantCoboundary a w = φ := by
  classical
  let Φ : singularCochain X (MonoidAlgebra ℂ Γ) n := fun σ =>
    if ∀ s, toMap σ s ∈ B then 0 else gaugePull a c.H y σ
  have hρA : ∀ {m : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌}, (∀ s, toMap σ s ∈ c.U) →
      ∀ s, toMap ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd c.H))).app (op ⦋m⦌) σ) s ∈ A :=
    fun hσ s => c.mapsU _ (hσ s)
  have hΦU : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌, (∀ s, toMap σ s ∈ c.U) →
      Φ σ = gaugePull a c.H y σ := fun σ hσ => by
    simp only [Φ]
    split_ifs with h
    · rw [gaugePull, pullCochain,
        mem_relativeCochains_iff_forall.1 h0 _ fun s => ⟨hρA hσ s, c.mapsB _ (h s)⟩, mul_zero]
    · rfl
  have hP := prismPull_mem_vanishingCochains (a := a) hB hφB
  obtain ⟨w, hw, -⟩ := exists_eq_coboundary_of_small c.iUnion_interior ha hφ
    (Φ - prismPull a c.H φ) fun σ hσ => by
      obtain ⟨V, hV, hσ⟩ := hσ
      rw [Set.range_subset_iff] at hσ
      rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply,
        Pi.sub_apply]
      rcases hV with rfl | hV
      · have h : equivariantCoboundary a Φ σ = equivariantCoboundary a (gaugePull a c.H y) σ := by
          simp only [equivariantCoboundary]
          have := fun i : Fin (n + 2) => hΦU ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
            (forall_toMap_map_mem _ hσ)
          simp only [this]
        have h1 := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 hy _ (hρA hσ))
        rw [h, equivariantCoboundary_gaugePull ha c.zero, equivariantCoboundary_prismPull ha c.zero
          hφ, Pi.sub_apply, gaugePull, gaugePull, pullCochain, pullCochain, ← h1, sub_sub_cancel]
      · obtain rfl : V = B := hV
        have hΦ := fun i : Fin (n + 2) =>
          show Φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 from
            if_pos (forall_toMap_map_mem _ hσ)
        have hp := fun i : Fin (n + 2) => mem_relativeCochains_iff_forall.1 hP
          ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) (forall_toMap_map_mem _ hσ)
        simp [equivariantCoboundary, hΦ, hp, mem_relativeCochains_iff_forall.1 hφB σ hσ]
  exact ⟨w, hw⟩

variable {M : Type} [TopologicalSpace M] [T2Space X] [CompactSpace M]

/-- **A common primitive.**  Primitives of a cocycle on the two pieces of a seam that agree on the
common part come from one primitive, up to a change near the common part. -/
theorem exists_coboundary_eq_of_seam (S : Seam X M) (ha : IsGroupCocycle a)
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)} (hφ : equivariantCoboundary a φ = 0)
    {u v : singularCochain X (MonoidAlgebra ℂ Γ) n}
    (hu : φ - equivariantCoboundary a u ∈ vanishingCochains S.A (n + 1))
    (hv : φ - equivariantCoboundary a v ∈ vanishingCochains S.B (n + 1))
    (huv : u - v ∈ vanishingCochains (S.A ∩ S.B) n) : ∃ w, equivariantCoboundary a w = φ := by
  have hδ : equivariantCoboundary a (u - v) = equivariantCoboundary a u -
      equivariantCoboundary a v := (twistedCoboundary a n).map_sub u v
  have h2 : ∀ s : ℝ, 2 ≤ |s| → Seam.stepA s = s := fun s hs => (le_abs.1 hs).elim
    (fun h => Seam.stepA_of_nonneg (by linarith)) fun h => Seam.stepA_of_le (by linarith)
  obtain ⟨w, hw⟩ := exists_coboundary_eq_of_collapse ha S.collapseA
    (fun x hx t => S.push_mem_B Seam.continuous_stepA h2 (fun _ => Seam.stepA_nonpos) t hx)
    (φ := φ - equivariantCoboundary a v) (y := u - v) (by
      rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply, hφ,
        twistedCoboundary_twistedCoboundary ha, sub_zero]) hv (by
      rw [hδ, sub_sub_sub_cancel_right]
      exact hu) huv
  refine ⟨w + v, ?_⟩
  rw [← twistedCoboundary_apply, map_add, twistedCoboundary_apply, twistedCoboundary_apply, hw,
    sub_add_cancel]

end FurtherTheory.RhoInvariant

end
