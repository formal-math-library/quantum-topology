import Canon.Lemmas.Links2.DiscSlabs.MeridianSystem
import Canon.Lemmas.Links2.Proofs.DiscSlabs.Body
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.DiscSlabs

/-!
# Slabs that cut a compact side into balls

`Canon.Chartwise.HasBallSlabs h` says that slabs cut the side `0 ≤ h` of a function into balls.  For
a compact side this means that the side has, as a 3-manifold with boundary, a complete system of
meridian discs, `Published2.DiscSlabs.IsComplete`: discs that are not essential can be left out.

## Main result

* `Published2.Links.ThreeManifold.hasBallSlabs_iff`
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.ThreeManifold

/-- A component of a set in a subspace is a component of the set in the space. -/
theorem image_val_connectedComponentIn {X : Type*} [TopologicalSpace X] {U : Set X} (V : Set U)
    {x : U} (hx : x ∈ V) :
    Subtype.val '' connectedComponentIn V x = connectedComponentIn (Subtype.val '' V) (x : X) := by
  refine (continuous_subtype_val.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
  have hC := connectedComponentIn_subset (Subtype.val '' V) (x : X)
  have hi : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' V) (x : X) : Set U)
      = connectedComponentIn (Subtype.val '' V) (x : X) :=
    image_preimage_eq_of_subset (hC.trans (image_subset_range _ _))
  rw [← hi]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
    (mem_connectedComponentIn (mem_image_of_mem _ hx))
    fun y hy => Subtype.val_injective.mem_set_image.1 (hC hy))
  rw [← IsInducing.subtypeVal.isPreconnected_image, hi]
  exact isPreconnected_connectedComponentIn

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- **A compact side of a function is cut into balls by slabs just when it has, as a 3-manifold with
boundary, a complete system of meridian discs.** -/
theorem hasBallSlabs_iff (hh : Canon.Chartwise.IsCompactSide h) :
    Canon.Chartwise.HasBallSlabs h ↔
      ∃ (m : ℕ) (e : Fin m → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → {x // 0 ≤ h x}),
        Published2.DiscSlabs.IsComplete e := by
  have key {m : ℕ} {e : Fin m → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → N}
      (he : ∀ i, range (e i) ⊆ {x | 0 ≤ h x}) :
      (∀ z ∈ Canon.slabComplement e {x | 0 ≤ h x},
          Nonempty (connectedComponentIn (Canon.slabComplement e {x | 0 ≤ h x}) z ≃ₜ
            closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) ↔
        ∀ x ∈ Published2.DiscSlabs.cut (DiscSlabs.slabs e he),
          Nonempty (connectedComponentIn (Published2.DiscSlabs.cut (DiscSlabs.slabs e he)) x ≃ₜ
            closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [← DiscSlabs.image_cut he, forall_mem_image]
    refine forall₂_congr fun x hx => ?_
    rw [← image_val_connectedComponentIn _ hx]
    exact ⟨fun ⟨φ⟩ => ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans φ⟩,
      fun ⟨φ⟩ => ⟨(IsEmbedding.subtypeVal.homeomorphImage _).symm.trans φ⟩⟩
  constructor
  · rintro ⟨m, e, he, hball⟩
    obtain ⟨hM, hc, -, hU, hs⟩ := DiscSlabs.slabsInBody_iff.1 he
    have := isCompact_iff_compactSpace.1 hc
    obtain ⟨s, hs'⟩ := Published2.DiscSlabs.exists_isComplete hM hs ((key hU).1 hball)
    exact ⟨_, _, hs'.comp_equiv (Finite.equivFin s).symm⟩
  · rintro ⟨m, e, hs, -, hball⟩
    obtain ⟨hM, hc, hF, -⟩ := DiscSlabs.slabsInBody_iff.1 hh.slabsInBody_elim0
    let e' (i : Fin m) (w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) : N :=
      e i (Manifold3.complexClosedBallHomeomorph.symm w.1, w.2)
    have hU (i : Fin m) : range (e' i) ⊆ {x | 0 ≤ h x} := range_subset_iff.2 fun w => (e i _).2
    have he : DiscSlabs.slabs e' hU = e :=
      funext₂ fun i p => Subtype.ext (by simp [DiscSlabs.slabs, e'])
    exact ⟨m, e', DiscSlabs.slabsInBody_iff.2 ⟨hM, hc, hF, hU, he ▸ hs⟩, (key hU).2 (he ▸ hball)⟩

end Published2.Links.ThreeManifold
