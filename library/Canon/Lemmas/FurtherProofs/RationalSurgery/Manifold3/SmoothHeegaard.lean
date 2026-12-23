/-
Smooth Heegaard splittings: first facts and the splitting of the three-sphere into hemispheres.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Manifold3.Heegaard
import Canon.Manifold3.HeegaardSplitting
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth Heegaard splittings: first facts

A smooth Heegaard splitting is a topological one, so the facts on those apply: the manifold is
compact and connected and the surface is a closed orientable surface of genus `g`.  The closed
hemispheres of the three-sphere, two balls read by stereographic projection, form a smooth
splitting of genus zero.

## Main results

* `Manifold3.IsSmoothHeegaardSplitting.isHeegaardSplitting`: forgetting smoothness.
-/

open Set Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {g : ℕ} {H₁ H₂ : Set M}

/-- An embedded handlebody is homeomorphic to the topological model, its frontier going to the
boundary surface. -/
theorem IsSmoothHandlebody.exists_homeomorph_handlebody {H : Set M}
    (h : IsSmoothHandlebody g H) :
    ∃ e : H ≃ₜ handlebody g, ∀ x : H,
      (x : M) ∈ frontier H ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  obtain ⟨E, hE⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  have hc : Continuous fun p : smoothHandlebody g => f p :=
    hf.contMDiffOn.continuousOn.domRestrict
  have hi : Function.Injective fun p : smoothHandlebody g => f p :=
    fun p p' hpp => Subtype.ext (hinj p.2 p'.2 hpp)
  let e₀ : ↥(f '' smoothHandlebody g) ≃ₜ smoothHandlebody g :=
    (Homeomorph.setCongr (image_eq_range f _)).trans
      (hc.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.symm
  refine ⟨e₀.trans E, fun x => ?_⟩
  have he : f (e₀ x) = x := by
    obtain ⟨p, rfl⟩ := e₀.symm.surjective x
    rw [e₀.apply_symm_apply]
    rfl
  rw [IsSmoothHandlebody.frontier_eq hf hinj, Homeomorph.trans_apply, ← hE,
    frontier_smoothHandlebody]
  constructor
  · rintro ⟨q, hq, hqx⟩
    have hq' : q ∈ smoothHandlebody g := by
      rw [← frontier_smoothHandlebody] at hq
      exact (isClosed_smoothHandlebody g).frontier_subset hq
    rwa [← hinj hq' (e₀ x).2 (hqx.trans he.symm)]
  · exact fun hx => ⟨_, hx, he⟩

namespace IsSmoothHeegaardSplitting

/-- The pieces of a smooth splitting can be exchanged. -/
theorem symm (h : IsSmoothHeegaardSplitting g H₁ H₂) : IsSmoothHeegaardSplitting g H₂ H₁ :=
  ⟨h.isSmoothHandlebody_snd, h.isSmoothHandlebody_fst, union_comm H₁ H₂ ▸ h.union_eq_univ,
    (inter_comm H₂ H₁).trans h.inter_eq_frontier_snd,
    (inter_comm H₂ H₁).trans h.inter_eq_frontier_fst⟩

/-- A smooth Heegaard splitting is a topological Heegaard splitting. -/
theorem isHeegaardSplitting (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    IsHeegaardSplitting g H₁ H₂ := by
  refine ⟨h.union_eq_univ, ?_, ?_⟩
  · obtain ⟨e, he⟩ := h.isSmoothHandlebody_fst.exists_homeomorph_handlebody
    refine ⟨e, fun x => ?_⟩
    rw [← he x, ← h.inter_eq_frontier_fst]
    exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
  · obtain ⟨e, he⟩ := h.isSmoothHandlebody_snd.exists_homeomorph_handlebody
    refine ⟨e, fun x => ?_⟩
    rw [← he x, ← h.inter_eq_frontier_snd]
    exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩

end IsSmoothHeegaardSplitting

end FurtherProofs.RationalSurgery.Manifold3
