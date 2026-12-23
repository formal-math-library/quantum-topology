/-
A retraction onto a surface that crosses the unit sphere.
-/
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lemmas.FloerLinks.Ball.Witnesses.CompositeUniqueStraighten

/-!
# Retractions onto surfaces that cross the unit sphere

A surface of four-space that is transverse to the unit sphere has near its trace on the sphere a
smooth retraction that sends the sphere to the trace.  For a cone over the trace it keeps the norm,
and the surface is such a cone after straightening.

## Main results

* `FoamCat.exists_retraction_of_transverse`: the retraction.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Manifold

noncomputable section

namespace FoamCat

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **A retraction that keeps the sphere.**  Near its trace on the unit sphere a surface that is
transverse to the sphere is the image of a smooth retraction that sends the sphere to the trace. -/
theorem exists_retraction_of_transverse {S : OrientedSurface (𝓡 4) E4} {n : ℕ} {c : Fin n → ℝ → E4}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hper : ∀ i, Periodic (c i) (2 * Real.pi))
    (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hcinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hL : S.carrier ∩ sphere 0 1 = ⋃ i, range (c i)) (hSb : Disjoint S.boundary (sphere 0 1))
    (htr : ∀ x ∈ ⋃ i, range (c i), ∃ p ∈ S.frames, p.1.proj = x ∧ ⟪x, (p.1.2 : E4)⟫ ≠ 0) :
    ∃ (W : Set E4) (P : E4 → E4), IsOpen W ∧ (⋃ i, range (c i)) ⊆ W ∧ ContDiffOn ℝ ∞ P W ∧
      (∀ x ∈ W, P x ∈ S.carrier) ∧ (∀ x ∈ S.carrier ∩ W, P x = x) ∧
      ∀ x ∈ sphere (0 : E4) 1 ∩ W, P x ∈ ⋃ i, range (c i) := by
  obtain ⟨T, _, _, _, _, _, oT, ι, hι, hinj, hd, h1, h2, h3⟩ := S.exists_parametrization'
  have hLS : range ι ∩ sphere 0 1 = ⋃ i, range (c i) := h1 ▸ hL
  have hint : ∀ s, ‖ι s‖ = 1 → (𝓡∂ 2).IsInteriorPoint s := fun s hs =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint s).resolve_right fun hb =>
      disjoint_left.1 hSb (h2 ▸ mem_image_of_mem ι hb) (mem_sphere_zero_iff_norm.2 hs)
  have htr' : ∀ s, ‖ι s‖ = 1 → ∃ v, ⟪ι s, (mfderiv (𝓡∂ 2) (𝓡 4) ι s v : E4)⟫ ≠ 0 := fun s hs => by
    obtain ⟨p, hp, hpx, hpv⟩ := htr (ι s)
      (hLS.subset ⟨mem_range_self s, mem_sphere_zero_iff_norm.2 hs⟩)
    rw [h3] at hp
    obtain ⟨s', b, -, rfl⟩ := hp
    obtain rfl : s' = s := hinj hpx
    exact ⟨b 0, hpv⟩
  obtain ⟨R, hR, hRf, -, a, ha, hcone⟩ := FloerLinks.LinkedBall.exists_surface_straightening hι
    hinj hd hc hper hne hcinj hLS hint htr' isOpen_univ (subset_univ _)
  obtain ⟨R', hR', hRinv⟩ := hR.exists_inverse
  obtain ⟨U, r, hU, hLU, hr, hrL, hrf⟩ :=
    FloerLinks.LinkedBall.exists_retraction_onto_curves hc hper hne hcinj
  set L := ⋃ i, range (c i)
  have hL1 : ∀ p ∈ L, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hL.ge hp).2
  -- the retraction onto the cone
  let hat : E4 → E4 := fun x => ‖x‖⁻¹ • x
  have hhat : ContDiffOn ℝ ∞ hat {0}ᶜ := fun x hx =>
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id).contDiffWithinAt
  let W₀ : Set E4 := ({0}ᶜ ∩ hat ⁻¹' U) ∩ {x | |‖x‖ - 1| < a}
  have hW₀ : IsOpen W₀ := (hhat.continuousOn.isOpen_inter_preimage isOpen_compl_singleton hU).inter
    (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const)
  let P₀ : E4 → E4 := fun x => ‖x‖ • r (hat x)
  have hP₀ : ContDiffOn ℝ ∞ P₀ W₀ := ContDiffOn.smul
    (fun x hx => (contDiffAt_norm ℝ hx.1.1).contDiffWithinAt)
    (hr.comp (hhat.mono fun x hx => hx.1.1) fun x hx => hx.1.2)
  have hhat1 : ∀ {x : E4}, ‖x‖ = 1 → hat x = x := fun {x} hx => by simp [hat, hx]
  have hLW₀ : L ⊆ W₀ := fun x hx => by
    have h := hL1 x hx
    refine ⟨⟨fun h0 => ?_, ?_⟩, ?_⟩
    · rw [h0, norm_zero] at h
      exact zero_ne_one h
    · rw [mem_preimage, hhat1 h]
      exact hLU hx
    · simpa [h] using ha.1
  have hP₀n : ∀ x ∈ W₀, ‖P₀ x‖ = ‖x‖ := fun x hx => by
    simp [P₀, norm_smul, hL1 _ (hrL _ hx.1.2)]
  refine ⟨R 1 ⁻¹' W₀, fun x => R' 1 (P₀ (R 1 x)), hW₀.preimage (hR.contDiff 1).continuous,
    fun x hx => ?_, (hR'.contDiff 1).comp_contDiffOn
      (hP₀.comp (hR.contDiff 1).contDiffOn fun x hx => hx), fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [mem_preimage, hRf 1 x (mem_sphere_zero_iff_norm.2 (hL1 x hx))]
    exact hLW₀ hx
  · have hn := hP₀n _ hx
    have h0 : ‖R 1 x‖ ≠ 0 := norm_ne_zero_iff.2 hx.1.1
    obtain ⟨y, hy, hye⟩ := (hcone (P₀ (R 1 x)) (hn ▸ hx.2)).2 (by
      rw [hn, show P₀ (R 1 x) = ‖R 1 x‖ • r (hat (R 1 x)) from rfl, inv_smul_smul₀ h0]
      exact hrL _ hx.1.2)
    show R' 1 (P₀ (R 1 x)) ∈ S.carrier
    rw [← hye, (hRinv 1 y).1, h1]
    exact hy
  · have h0 : ‖R 1 x‖ ≠ 0 := norm_ne_zero_iff.2 hx.2.1.1
    have hL' := (hcone (R 1 x) hx.2.2).1 (mem_image_of_mem _ (h1 ▸ hx.1))
    show R' 1 (‖R 1 x‖ • r (‖R 1 x‖⁻¹ • R 1 x)) = x
    rw [hrf _ hL', smul_inv_smul₀ h0, (hRinv 1 x).1]
  · have hx1 := mem_sphere_zero_iff_norm.1 hx.1
    have hxW : x ∈ W₀ := hRf 1 x hx.1 ▸ hx.2
    have hrx : r x ∈ L := hrL x (hhat1 hx1 ▸ hxW.1.2)
    show R' 1 (P₀ (R 1 x)) ∈ L
    rw [hRf 1 x hx.1, show P₀ x = r x by simp [P₀, hx1, hhat1 hx1]]
    rwa [← hRf 1 (r x) (mem_sphere_zero_iff_norm.2 (hL1 _ hrx)), (hRinv 1 _).1]

end FoamCat

end
