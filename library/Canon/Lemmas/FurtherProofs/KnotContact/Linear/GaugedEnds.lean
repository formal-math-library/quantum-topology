/-
Ends of linearised equations of maps whose images under a diffeomorphism tend to cylinders.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Naturality

/-!
# Gauged ends under diffeomorphisms

At the ends of a disc of a cobordism the target is that of a symplectisation, carried back by a
diffeomorphism.  By naturality the linearised equation of the disc and its changes of frame converge
there as those of the image do.

## Main results

* `KnotContact.FramedTarget.exists_gauge_end`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

variable {T T₁ S S₁ : FramedTarget} {L : Phase → Phase} {Ω : Set Phase}

/-- **Gauged ends.**  The targets `T`, `T₁` are carried by `L` to the invariant targets `S`, `S₁` on
the set `Ω`, which contains the end of the map `u`, and there the image of `u` tends to a
cylinder. -/
theorem exists_gauge_end (hT₁ : T₁.IsComplex) (hS : S.IsComplex) (hS₁ : S₁.IsComplex)
    (h : S.acs = S₁.acs) (hi : S.IsInvariant) (hi₁ : S₁.IsInvariant) (hL : ContDiff ℝ ∞ L)
    (hΩ : IsOpen Ω) (h0 : ∀ y ∈ Ω, y.2 ≠ 0 ∧ (L y).2 ≠ 0)
    (hJ : ∀ y ∈ Ω, (S₁.acs (L y)).comp (fderiv ℝ L y) = (fderiv ℝ L y).comp (T₁.acs y))
    (hF : ∀ y ∈ Ω, S.frame (L y) = (fderiv ℝ L y).comp (T.frame y))
    (hF₁ : ∀ y ∈ Ω, S₁.frame (L y) = (fderiv ℝ L y).comp (T₁.frame y)) {u U : ℂ → Phase}
    {κ x σ R : ℝ} (hU : IsCylinderMap U κ)
    (hUS : ∀ w, fderiv ℝ U w 1 + S₁.acs (U w) (fderiv ℝ U w Complex.I) = 0) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (hua : IsAsymptoticToCylinder (fun z => L (u z)) x σ U) {Φ : ℂ → Vec →L[ℂ] Vec}
    (hz : ∀ w ∈ endStrip, R ≤ σ * w.re → let z := x + Complex.exp w
      u z ∈ Ω ∧ fderivWithin ℝ u upperHalf z 1 + T₁.acs (u z) (fderivWithin ℝ u upperHalf z
        Complex.I) = 0 ∧ ∀ ζ, T₁.frame (u z) ζ = T.frame (u z) (Φ z ζ)) :
    (∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
      (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
        IsExpDecaying σ fun w => Φ (x + Complex.exp w) - G w.im) ∧
      IsExpDecaying σ fun w => (starRingEnd ℂ) (Complex.exp w) •
        T₁.potential u (x + Complex.exp w) - S₁.endTerm U w.im := by
  have hv := hL.comp_contDiffOn hu
  refine ⟨exists_gauge_limit hS hS₁ h hi hi₁ hU hσ hv hua (N := R) fun w hw hR => ?_,
    (isExpDecaying_potential hS₁ hi₁ hU hUS hσ hv hua).congr (R := R) fun w hw hR => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hz w hw hR.le
    refine ⟨(h0 _ h1).2, fun ζ => ?_⟩
    rw [hF _ h1, hF₁ _ h1, ContinuousLinearMap.comp_apply, h3]
    rfl
  · obtain ⟨h1, h2, h3⟩ := hz w hw hR.le
    have h4 := hΩ.mem_nhds h1
    have h5 : x + Complex.exp w ∈ upperHalf := by simpa [upperHalf] using mapsTo_exp_upperHalf hw
    have h6 := differentiableWithinAt_of_comp_exp hw
      ((contDiffWithinAt_of_end hu hw hR).differentiableWithinAt (by simp))
    rw [potential_eq, potential_eq, termOn_comp hT₁ hS₁ (uniqueDiffOn_upperHalf _ h5) h6
      (h0 _ h1).1 (h0 _ h1).2 hL.contDiffAt (mem_of_superset h4 hJ) (mem_of_superset h4 hF₁) h2]

end KnotContact.FramedTarget

end
