/-
Bands which respect the directions of the framed points: framings and images.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Renumbering
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Relative.TransverseMap

/-!
# Bands which respect the directions of the framed points

Bands which respect the directions of their framed points can be moved by diffeomorphisms.

## Main results

* `Skein.IsRelFramingOf.directed`: a framing by a relative framed link is one by directed bands.
* `Skein.Directed.IsRelLink.map_diffeomorph`: images under diffeomorphisms.
* `Skein.IsDirectedRelLink.map_diffeomorph`: the same for relative framed links which respect the
  directions, so for transverse bands.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}

/-- A framing by transverse bands is a framing by directed bands. -/
theorem IsRelFramingOf.directed {K : Set W} (h : IsRelFramingOf I N ξ L K) :
    Directed.IsRelFramingOf I N ξ L K := by
  obtain ⟨-, n, m, b, a, hp, hL, hK⟩ := h
  exact ⟨⟨n, m, b, a, hp, hL⟩, n, m, b, a, hp, hL, hK⟩

/-- A diffeomorphism carries directed bands to directed bands. -/
theorem IsRelLinkParam.map_diffeomorph [T2Space W'] [IsManifold I' ∞ W'] {ξ' : Fin k → ℝ → W'}
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a)
    (Φ : W ≃ₘ⟮I, I'⟯ W') (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (ξ i t) = ξ' i t) :
    IsRelLinkParam I' univ ξ' (fun i p => Φ (b i p)) fun j p => Φ (a j p) := by
  have hbd : ∀ x, Φ x ∈ regionBoundary I' (univ : Set W') ↔ x ∈ regionBoundary I (univ : Set W) :=
    fun x => by
      rw [regionBoundary_univ_eq_boundary, regionBoundary_univ_eq_boundary,
        ← Φ.preimage_boundary (by simp), mem_preimage]
  exact h.comp_left Φ.contMDiff Φ.injective.injOn
    (fun x _ => ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun x _ hx => ⟨mem_univ _, fun h => hx ((hbd x).1 h)⟩)
    (fun x _ hx => ⟨mem_univ _, (hbd x).2 hx⟩) fun i t ht _ _ => hξ i t ht

/-- A diffeomorphism carries a union of directed bands to such a union. -/
theorem Directed.IsRelLink.map_diffeomorph [T2Space W'] [IsManifold I' ∞ W'] {ξ' : Fin k → ℝ → W'}
    (h : Directed.IsRelLink I univ ξ L) (Φ : W ≃ₘ⟮I, I'⟯ W')
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (ξ i t) = ξ' i t) :
    Directed.IsRelLink I' univ ξ' (Φ '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact ⟨n, m, _, _, hp.map_diffeomorph Φ hξ, by rw [image_union, ← bandSet_comp, ← arcSet_map]⟩

/-- A diffeomorphism carries a relative framed link which respects the directions to one. -/
theorem IsDirectedRelLink.map_diffeomorph [T2Space W'] [IsManifold I' ∞ W'] {ξ' : Fin k → ℝ → W'}
    (h : IsDirectedRelLink I univ ξ L) (Φ : W ≃ₘ⟮I, I'⟯ W')
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (ξ i t) = ξ' i t) :
    IsDirectedRelLink I' univ ξ' (Φ '' L) := by
  obtain ⟨⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, rfl⟩, h'⟩ := h
  refine ⟨⟨n, m, _, _, ⟨⟨δ, hδ, hp.map_diffeomorph Φ fun i t ht => hξ i _ (abs_le.1 ?_)⟩,
    ht.comp_left hp.2.2.1 Φ.contMDiff Φ.symm.contMDiff Φ.symm_apply_apply fun j q _ _ =>
      .of_forall fun y hy => ?_⟩, by rw [image_union, ← bandSet_comp, ← arcSet_map]⟩,
    Directed.IsRelLink.map_diffeomorph h' Φ hξ⟩
  · rw [abs_mul, hδ, one_mul]
    exact abs_le.2 ht
  · rw [regionBoundary_univ_eq_boundary] at hy ⊢
    rwa [← Φ.preimage_boundary (by simp), mem_preimage, Φ.apply_symm_apply]

end Skein
