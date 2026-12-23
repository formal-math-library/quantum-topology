import Canon.Lemmas.Links2.Proofs.BranchedCover.LinkCurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of links over the unit interval

The proofs on branched covers move a link of `ℂ × ℝ`, given by closed curves of period `1`, along a
smooth family that consists of links at the times from `0` to `1`. Two links are joined by such a
family if and only if they are isotopic.

## Main results

* `Published2.Links.BranchedCover.isotopicB_iff`: isotopic links are the ones joined by a family of
  links over the unit interval.
-/

open scoped ContDiff Manifold

namespace Published2.Links.BranchedCover

/-- A map on the plane `ℝ × ℝ` is smooth as a map on a product of manifolds if and only if it is
smooth. -/
private theorem contMDiff_prod_iff {f : ℝ × ℝ → ℂ × ℝ} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]

/-- **Two parametrized links of `ℂ × ℝ` are isotopic if and only if a smooth family of links over
the unit interval joins them**: a family in the sense of the proofs on branched covers, whose closed
curves have period `1`. -/
theorem isotopicB_iff {n : ℕ} {L L' : Knot.Link 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) n} :
    L.IsotopicB L' ↔ ∃ H : Fin n → ℝ → ℝ → ℂ × ℝ, BranchedCover.IsLinkFamily H ∧
      (∀ i t, H i 0 t = L i (2 * Real.pi * t)) ∧ ∀ i t, H i 1 t = L' i (2 * Real.pi * t) := by
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    refine ⟨fun i u t => F u i (2 * Real.pi * t), ⟨fun i => ?_, fun u _ =>
      (isLinkCurves_iff (Equiv.refl _) _).2 ⟨F u, fun _ _ => rfl⟩⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    exact (contMDiff_prod_iff.1 (hF i)).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  · rintro ⟨H, ⟨hH, hc⟩, h0, h1⟩
    have hθ (u : ℝ) : Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    choose F hF using fun u => (isLinkCurves_iff (Equiv.refl _) _).1 (hc _ (hθ u))
    have hF' (u : ℝ) (i : Fin n) (t : ℝ) :
        F u i t = H i (Real.smoothTransition u) ((2 * Real.pi)⁻¹ * t) := by
      have h := hF u i ((2 * Real.pi)⁻¹ * t)
      rwa [mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at h
    refine ⟨F, fun i => ?_, ?_, ?_⟩
    · simp only [hF']
      exact contMDiff_prod_iff.2 <| (hH i).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
          (contDiff_const.mul contDiff_snd))
    · ext1 i t
      rw [hF', Real.smoothTransition.zero, h0, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
    · ext1 i t
      rw [hF', Real.smoothTransition.one, h1, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

end Published2.Links.BranchedCover
