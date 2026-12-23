import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.Links2.Proofs.PuncturedStrip.Domain
import Canon.Published2.PuncturedStrip.ContinuousRepresentative

/-!
# Values of Sobolev sections on the strip with boundary punctures

## Main results

* `continuousRepresentative_apply_eq`: the values of the sections of the proofs.
-/

open FloerAnalysis FloerAnalysis.Punctured HeegaardFloer MeasureTheory Set
open scoped ENNReal

namespace Published2.Links.PuncturedStrip

open Published2.PuncturedStrip (domain HasStripLikeEnds sections continuousRepresentative)

/-- The bounded continuous map of the proofs for a section of class `W^{1,p}`, `p > 2`, on the strip
with boundary punctures is the official continuous representative of the same section. -/
theorem continuousRepresentative_apply_eq {C : Finset ℝ} {hC : IsSpaced C} {ρ : ℝ × ℝ → ℝ}
    {hρ : HasStripLikeEnds C ∅ ρ} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ∞)
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    {ξ : PuncturedSections d hC p} {ζ : sections hρ 0 F₀ F₁ p}
    (h : ∀ᵐ x ∂volume.restrict strip, (ζ.1 x).1 = (ξ.1 x).1) (x : domain C ∅) :
    continuousRepresentative hp ζ x =
      sectionEval hp hp' ξ ⟨x, (puncturedStrip_eq_domain C).symm ▸ x.2⟩ := by
  have hc : ContinuousOn (rep ξ) (domain C ∅) := puncturedStrip_eq_domain C ▸ continuousOn_rep ξ
  refine congrFun (Published2.PuncturedStrip.Morrey.eq_of_ae_eq (map_continuous _)
    hc.domRestrict ?_) x
  have h₁ : ∀ᵐ x ∂volume.restrict strip, (ξ.1 x).1 = rep ξ x :=
    (restrict_strip_absolutelyContinuous C).ae_le (rep_ae_eq ξ)
  filter_upwards [(Published2.PuncturedStrip.Morrey.exists_representative hp ζ).choose_spec,
    (ae_restrict_iff' (measurableSet_Icc.prod .univ)).1 h,
    (ae_restrict_iff' (measurableSet_Icc.prod .univ)).1 h₁] with x k₁ k₂ k₃ hx
  exact (k₁ hx).trans ((k₂ hx.1).trans (k₃ hx.1))

end Published2.Links.PuncturedStrip
