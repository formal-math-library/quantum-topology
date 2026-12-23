/-
Fields are twisted along the knots against which they run.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.SolidTorus
import Canon.Lemmas.FurtherTheory.ChargeChern.TwistCoordinates

/-!
# The existence of twists

A relative vector field that runs against a knot on a solid torus about it can be twisted there,
on a manifold with or without boundary.

## Main result

* `FurtherTheory.ChargeChern.exists_isTwist`
-/

open scoped Manifold ContDiff
open Set SmoothEulerStructure Manifold3.ZeroSurgery

noncomputable section

namespace FurtherTheory.ChargeChern

open IsEulerChernClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {V : ℝ × ℂ → M} {u : ∀ x : M, TangentSpace I x}

/-- **A field that runs against a knot is twisted along it.** -/
theorem exists_isTwist (hV : IsSolidTorus I V) (hu : IsRelativeVectorField I u)
    (h : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → u (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (-1, 0)) :
    ∃ v : ∀ x : M, TangentSpace I x, IsRelativeVectorField I v ∧ IsTwist V u v := by
  have hc : Continuous fun p : ℝ × ℝ × ℂ => twistCoords p.2.2 := by
    unfold twistCoords
    have := Real.continuous_sinc
    fun_prop
  obtain ⟨F, hF, hFV, hFo⟩ := hV.exists_replace hu.1 hc (fun _ _ _ => rfl) fun s p hp => by
    rw [twistCoords_of_norm_eq_one hp, h p hp.le]
  have hout : ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → F 0 x = u x := hFo 0
  refine ⟨F 0, ⟨hF.comp (continuous_const.prodMk continuous_id), fun x => ?_, fun x hx => ?_⟩, hV,
    fun θ w hw => ⟨h (θ, w) hw, ?_⟩, hout⟩
  · by_cases hx : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V p = x
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hFV 0 p hp]
      intro h0
      exact twistCoords_ne_zero p.2
        (hV.mfderiv_injective p (h0.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p)).symm))
    · rw [hout x fun p hp e => hx ⟨p, hp, e⟩]
      exact hu.2.1 x
  · rw [hout x fun p _ e => hV.notMem_boundary p (e ▸ hx)]
    exact hu.2.2 x hx
  · rw [← twistCoords_eq]
    exact hFV 0 (θ, w) hw

end FurtherTheory.ChargeChern
