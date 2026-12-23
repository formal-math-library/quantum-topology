/-
Diffeomorphisms of the disc of a neck, and the paths of quiet data.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NecksOver

/-!
# Diffeomorphisms of the disc keep the paths of quiet data

Data that are standard over a disc do not see what happens in it: when a diffeomorphism of the
surface is the identity off a closed set in the disc, the data have the same nearly symmetric paths
over a marked surface and over this surface with the marking changed by the diffeomorphism.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.IsQuiet.nearDiagonal_through`,
  `FurtherProofs.FloerNaturality.inner_metric_through`: the open set and the metric.
* `FurtherProofs.FloerNaturality.NeckPlace.IsQuiet.isPath_iff`: the paths are the same.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D}
  {φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hφ : IsOrientationPreservingOn φ univ)
  {C : Set D.Surface} (hCN : C ⊆ (N.coord.coord 0).source) (hid : ∀ x ∉ C, φ x = x)

include hCN hid in
/-- **Diffeomorphisms of the disc** keep the open set of quiet data. -/
theorem NeckPlace.IsQuiet.nearDiagonal_through (hA : N.IsQuiet A) (Z : MarkedSurface D.Surface) :
    (markedData (markedThrough ⟨D.Surface, φ, hφ⟩ Z) A).nearDiagonal =
      (markedData Z A).nearDiagonal := by
  have hmem : ∀ x ∈ (N.coord.coord 0).source, φ x ∈ (N.coord.coord 0).source := fun x hx => by
    by_cases h : φ x ∈ C
    · exact hCN h
    · exact (φ.injective (hid _ h)).symm ▸ hx
  have hV : ∀ x : SymmetricProductSpace D.Surface D.d,
      symmetricHomeomorph φ x ∈ A.nearDiagonal ↔ x ∈ A.nearDiagonal := fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    have he : symmetricHomeomorph φ (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk (φ ∘ p) := symmetricMap_mk φ p
    rw [he]
    by_cases h : ∃ k, p k ∈ (N.coord.coord 0).source
    · obtain ⟨k, hk⟩ := h
      exact iff_of_true (hA _ ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, hmem _ hk⟩)
        (hA _ ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, hk⟩)
    · exact iff_of_eq (congrArg (fun q => SymmetricProductSpace.mk q ∈ A.nearDiagonal)
        (funext fun k => hid _ fun hk => h ⟨k, hCN hk⟩))
  have h1 : symmetricHomeomorph φ '' A.nearDiagonal = A.nearDiagonal := by
    conv_lhs => rw [← show symmetricHomeomorph φ ⁻¹' A.nearDiagonal = A.nearDiagonal from ext hV]
    exact (symmetricHomeomorph φ).image_preimage A.nearDiagonal
  refine (nearDiagonal_markedData _ A).trans (Eq.trans ?_ (nearDiagonal_markedData Z A).symm)
  refine (image_congr fun x _ => map_through ⟨D.Surface, φ, hφ⟩ Z x).trans ?_
  exact (image_image _ _ _).symm.trans (congrArg _ h1)

include hid in
/-- They keep the metric outside the set that they move. -/
theorem inner_metric_through (hC : IsClosed C) {Z : MarkedSurface D.Surface} {x : D.Surface}
    (hx : x ∉ C) {y : Z.Carrier} (hy : y = Z.map x) (v w : ℂ) :
    (markedData (markedThrough ⟨D.Surface, φ, hφ⟩ Z) A).metric.inner y v w =
      (markedData Z A).metric.inner y v w := by
  subst hy
  have he : (markedThrough ⟨D.Surface, φ, hφ⟩ Z).map =ᶠ[𝓝 x] Z.map :=
    Filter.mem_of_superset (hC.isOpen_compl.mem_nhds hx) fun z hz => congrArg Z.map (hid z hz)
  obtain ⟨v, rfl⟩ : ∃ u : ℂ, v = Complex.I * u := ⟨-(Complex.I * v), by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]⟩
  obtain ⟨v, rfl⟩ := (Z.map.mfderivToContinuousLinearEquiv (by simp) x).surjective v
  obtain ⟨w, rfl⟩ := (Z.map.mfderivToContinuousLinearEquiv (by simp) x).surjective w
  have h1 := metric_markedData (markedThrough ⟨D.Surface, φ, hφ⟩ Z) A x v w
  rw [he.mfderiv_eq, he.eq_of_nhds] at h1
  exact h1.trans (metric_markedData Z A x v w).symm

/-- **Diffeomorphisms of the disc** keep the paths of quiet data. -/
theorem NeckPlace.IsQuiet.isPath_iff (hA : N.IsQuiet A)
    {φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hφ : IsOrientationPreservingOn φ univ)
    {C : Set D.Surface} (hC : IsClosed C) (hCN : C ⊆ (N.coord.coord 0).source)
    (hid : ∀ x ∉ C, φ x = x) {Z : MarkedSurface D.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)} :
    (markedData (markedThrough ⟨D.Surface, φ, hφ⟩ Z) A).IsPath J ↔ (markedData Z A).IsPath J := by
  refine and_congr_right fun _ => ?_
  rw [hA.nearDiagonal_through hφ hCN hid]
  refine and_congr_right fun _ => forall₃_congr fun s _ p => forall_congr' fun hp => ?_
  have hpx : ∀ k, Z.map.symm (p k) ∉ (N.coord.coord 0).source := fun k hk => hp <| by
    rw [nearDiagonal_markedData]
    refine ⟨SymmetricProductSpace.mk fun i => Z.map.symm (p i),
      hA _ ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, hk⟩, ?_⟩
    exact (symmetricMap_mk Z.map _).trans
      (congrArg _ (funext fun i => Z.map.apply_symm_apply (p i)))
  refine forall₄_congr fun v w _ _ => ?_
  rw [Finset.sum_congr rfl fun k _ => inner_metric_through hφ hid hC (fun h => hpx k (hCN h))
    (Z.map.apply_symm_apply _).symm _ (w k)]

end FurtherProofs.FloerNaturality
