/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Lamination.Taut
import Canon.Lemmas.Surface.NormalCurve.PeripheralVertex
import Canon.Lemmas.Surface.NormalCurve.Unique
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# The loops around the holes

The holes of a triangulated surface are the ideal vertices of the triangulation. Around every vertex
there is one loop up to homotopy, and every simple closed curve that surrounds a hole is homotopic
to one of these loops. The loops meet every edge in two points altogether, one near each end of the
edge. The loops can be chosen disjoint from each other and from a given compact subset of the
surface.

## Main statements

* `FockGoncharov.exists_holeLoops`: the loops around the holes.
-/

open scoped Manifold ContDiff
open Set

namespace FockGoncharov

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E}

/-- A smooth simple closed curve has a parametrisation. -/
theorem exists_isCurveSystem_range_eq {C : Set S} (hC : Surface.IsSmoothSimpleClosedCurve C) :
    ∃ γ : ℝ → S, Surface.IsCurveSystem (fun _ : Fin 1 => γ) ∧ range γ = C := by
  obtain ⟨γ, hs, hp, hd, hi, hint, hr⟩ := hC
  exact ⟨γ, ⟨fun _ => hs, fun _ => hp, fun _ t h0 => one_ne_zero (α := ℝ) (hd t (by rw [h0]; rfl)),
    fun _ _ t t' h => ⟨Subsingleton.elim _ _, hi t t' h⟩, fun _ => hint⟩, hr⟩

/-- Isotopic simple closed curves are homotopic. -/
theorem _root_.Surface.SmoothIsotopic.unorientedHomotopic {γ γ' : ℝ → S}
    (h : Surface.SmoothIsotopic (range γ) (range γ'))
    (hγ : Surface.IsCurveSystem fun _ : Fin 1 => γ)
    (hγ' : Surface.IsCurveSystem fun _ : Fin 1 => γ') : UnorientedHomotopic γ γ' := by
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic_of_smoothIsotopic hγ'
    (by rwa [iUnion_const, iUnion_const])
  exact ⟨ε 0, hε 0, hH 0⟩

/-- A simple closed curve that is isotopic to a subset in normal position is homotopic to one curve
in normal position with the same edge numbers. -/
theorem exists_isNormalSystem_of_smoothIsotopic {γ : ℝ → S} {D : Set S} {k : E → ℤ}
    (hγ : Surface.IsCurveSystem fun _ : Fin 1 => γ) (hD : lam.IsNormalCurve D k)
    (h : Surface.SmoothIsotopic (range γ) D) :
    ∃ δ : ℝ → S, lam.IsNormalSystem (fun _ : Fin 1 => δ) ∧ UnorientedHomotopic γ δ ∧
      ∀ e, k e = (range δ ∩ lam.edgeSet e).ncard := by
  obtain ⟨n, η, hη, rfl, hk⟩ := hD
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic_of_smoothIsotopic hη.toIsCurveSystem
    (by rwa [iUnion_const])
  obtain rfl : 1 = n := by simpa using Fintype.card_congr σ
  have h0 (i : Fin 1) : η i = η (σ 0) := congrArg η (Subsingleton.elim _ _)
  have hU : ⋃ i, range (η i) = range (η (σ 0)) := by simp only [h0, iUnion_const]
  refine ⟨η (σ 0), hη.comp_injective (Function.injective_of_subsingleton fun _ : Fin 1 => σ 0),
    ⟨ε 0, hε 0, hH 0⟩, fun e => ?_⟩
  rw [hk, hU]

omit [T2Space S] in
/-- Two simple closed curves in normal position with the same edge numbers are homotopic. -/
theorem unorientedHomotopic_of_ncard_eq {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {γ γ' : ℝ → S} (hγ : lam.IsNormalSystem fun _ : Fin 1 => γ)
    (hγ' : lam.IsNormalSystem fun _ : Fin 1 => γ')
    (hk : ∀ e, (range γ ∩ lam.edgeSet e).ncard = (range γ' ∩ lam.edgeSet e).ncard) :
    UnorientedHomotopic γ γ' := by
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic h hγ'
    (by simpa only [iUnion_const] using hk)
  exact ⟨ε 0, hε 0, hH 0⟩

open Classical in
/-- **The loops around the holes.** Around every ideal vertex of the triangulation there is one loop
up to homotopy. The loops meet every edge in two points altogether, every simple closed curve that
surrounds a hole is homotopic to one of them, and they can be chosen disjoint from each other and
from a given compact subset of the surface. -/
theorem exists_holeLoops [BoundarylessManifold (𝓡∂ 2) S] [ConnectedSpace S] [Fintype lam.Vertex]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ ℓ : lam.Vertex → ℝ → S, (∀ e, ∑ v, edgeNumber lam (ℓ v) e = 2) ∧
      (∀ γ : ℝ → S, Surface.IsCurveSystem (fun _ : Fin 1 => γ) →
        Surface.IsPeripheralLoop (range γ) → ∃ v, UnorientedHomotopic γ (ℓ v)) ∧
      ∀ K : Set S, IsCompact K → ∃ c : lam.Vertex → ℝ → S,
        (∀ v, Surface.IsCurveSystem (fun _ : Fin 1 => c v) ∧
          Surface.IsPeripheralLoop (range (c v)) ∧ ¬ Surface.BoundsSmoothDisk (range (c v)) ∧
          Disjoint (range (c v)) K ∧ UnorientedHomotopic (c v) (ℓ v)) ∧
        Pairwise (Function.onFun Disjoint fun v => range (c v)) := by
  -- the loops off a compact subset, each with a homotopic curve in normal position
  have key (K : Set S) (hK : IsCompact K) : ∃ c δ : lam.Vertex → ℝ → S,
      (∀ v, Surface.IsCurveSystem (fun _ : Fin 1 => c v) ∧ Surface.IsPeripheralLoop (range (c v)) ∧
        Disjoint (range (c v)) K) ∧
      (∀ v, lam.IsNormalSystem (fun _ : Fin 1 => δ v) ∧ UnorientedHomotopic (c v) (δ v) ∧
        ∀ f j, (range (δ v) ∩ lam.edgeSet (lam.side f j)).ncard =
          (if lam.vertex f j = v then 1 else 0) + if lam.vertex f (j + 1) = v then 1 else 0) ∧
      Pairwise (Function.onFun Disjoint fun v => range (c v)) ∧
      ∀ γ : ℝ → S, Surface.IsCurveSystem (fun _ : Fin 1 => γ) →
        Surface.IsPeripheralLoop (range γ) → ∃ v, UnorientedHomotopic γ (c v) := by
    obtain ⟨C, hC, hd, hper⟩ := Surface.IdealTriangulation.exists_vertexLoops h hK
    choose c hc hcC using fun v => exists_isCurveSystem_range_eq (hC v).1
    obtain rfl : (fun v => range (c v)) = C := funext hcC
    choose D k hD hiso hk using fun v => (hC v).2.2.2
    choose δ hδ hcδ hkδ using fun v =>
      exists_isNormalSystem_of_smoothIsotopic (hc v) (hD v) (hiso v)
    refine ⟨c, δ, fun v => ⟨hc v, (hC v).2.1, (hC v).2.2.1⟩, fun v => ⟨hδ v, hcδ v, fun f j => ?_⟩,
      hd, fun γ hγ hp => ?_⟩
    · have := (hkδ v (lam.side f j)).symm.trans (hk v f j)
      exact_mod_cast this
    · obtain ⟨v, hv⟩ := hper _ (hγ.isSmoothSimpleClosedCurve 0) hp
      exact ⟨v, hv.unorientedHomotopic hγ (hc v)⟩
  obtain ⟨ℓ, δ, -, hδ, -, hper⟩ := key ∅ isCompact_empty
  refine ⟨ℓ, fun e => ?_, hper, fun K hK => ?_⟩
  · obtain ⟨f, j, rfl⟩ := lam.side_surjective e
    have hv (v : lam.Vertex) : edgeNumber lam (ℓ v) (lam.side f j) =
        (if lam.vertex f j = v then 1 else 0) + if lam.vertex f (j + 1) = v then 1 else 0 := by
      rw [edgeNumber_eq h (hδ v).1 (hδ v).2.1, (hδ v).2.2]
    simp only [hv, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · obtain ⟨c, δ', hc, hδ', hd, -⟩ := key K hK
    refine ⟨c, fun v => ⟨(hc v).1, (hc v).2.1, fun hb => ?_, (hc v).2.2, ?_⟩, hd⟩
    · -- a curve in normal position is not null-homotopic
      have := lam.finite_faces
      have := Fintype.ofFinite F
      obtain ⟨x, hx⟩ := hb.exists_loopHomotopic_const ((hc v).1.contMDiff 0).continuous
        ((hc v).1.periodic 0) fun t => mem_range_self t
      obtain ⟨ε, -, hε⟩ := (hδ' v).2.1.symm.trans hx.unorientedHomotopic
      exact (hδ' v).1.toIsCurveSystem.not_nullHomotopic o ⟨1, fun _ => range (δ' v), fun i =>
        ⟨(hδ' v).1.isSmoothSimpleClosedCurve i, (hδ' v).1.not_boundsSmoothDisk_range h i⟩,
        (hδ' v).1.pairwise_disjoint_range, rfl⟩ 0 x hε
    · refine (hδ' v).2.1.trans
        ((unorientedHomotopic_of_ncard_eq h (hδ' v).1 (hδ v).1 fun e => ?_).trans (hδ v).2.1.symm)
      obtain ⟨f, j, rfl⟩ := lam.side_surjective e
      rw [(hδ' v).2.2, (hδ v).2.2]

end FockGoncharov
