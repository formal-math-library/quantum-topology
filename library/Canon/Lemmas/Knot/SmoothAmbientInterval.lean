/-
Smooth ambient isotopies over the unit interval.
-/
import Canon.Knot.SmoothAmbient
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth ambient isotopies over the unit interval

A smooth ambient isotopy is a family of diffeomorphisms indexed by the real line.  A family over the
unit interval, smooth up to the ends, relates the same maps, since a smooth function that maps the
line to the interval and keeps both ends turns it into one over the line.

## Main results

* `Knot.smoothAmbientIsotopic_iff_unitInterval`
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth ambient isotopy over the unit interval**: two maps into a smooth manifold are smoothly
ambient isotopic exactly when diffeomorphisms `ψ t` for `t` in `[0, 1]`, depending smoothly on `t`,
begin at the identity and end with one that takes the first map to the second. -/
theorem smoothAmbientIsotopic_iff_unitInterval {f g : X → M} :
    SmoothAmbientIsotopic I f g ↔ IsManifold I ∞ M ∧ T2Space M ∧
      ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2)
          (Set.Icc 0 1 ×ˢ Set.univ) ∧
        ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 ∘ f = g := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨ψ, h, h₀, h₁⟩ =>
    ⟨ψ, h.contMDiffOn, h₀, h₁⟩, fun ⟨ψ, h, h₀, h₁⟩ => ?_⟩
  refine ⟨fun t => ψ (Real.smoothTransition t), ?_, by simpa using h₀, by simpa using h₁⟩
  have hρ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff.contMDiff
  exact h.comp_contMDiff ((hρ.comp contMDiff_fst).prodMk contMDiff_snd) fun p =>
    ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩

end Knot
