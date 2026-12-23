/-
Isomorphic spin-c structures for one of two metrics.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics

/-!
# One spin-c structure for two metrics

If a spin-c structure for another metric is isomorphic to a given one, then this stays true for
isomorphic structures.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.trans_agreesAlong`,
  `FurtherProofs.MonopoleKnot.SpincBundle.AgreesAlong.trans_isIso`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T T₁ : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' T₀ : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {S : SpincBundle T} {S₀ : SpincBundle T₀} {S₁ : SpincBundle T₁}
  {j : OpenPartialHomeomorph M' M}

/-- The structure for the other metric may be changed. -/
theorem IsIso.trans_agreesAlong {f : M' → ℂ} (h : S₀.IsIso S' (.refl M') f)
    (h' : S'.AgreesAlong S j) : S₀.AgreesAlong S j := by
  obtain ⟨G, A, g, hG, hg⟩ := h'
  exact ⟨G, A, _, hG, by simpa using h.trans hg⟩

/-- The given structure may be changed. -/
theorem AgreesAlong.trans_isIso {f : M → ℂ} (h : S'.AgreesAlong S j)
    (h' : S.IsIso S₁ (.refl M) f) : S'.AgreesAlong S₁ j := by
  obtain ⟨G, A, g, hG, hg⟩ := h
  have h1 := MetricFrame.isIdentification_refl_iff.1 h'.toIsIdentification
  obtain ⟨G₁, hG₁⟩ := MetricFrame.exists_stretch_eq h1.symm G
  have h2 := isIso_stretch_regauge_iff (S' := S) (S := S₁) (A := A) (g := f) isOpen_univ h1 hG₁.symm
  rw [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h2
  exact ⟨G₁, A, _, fun x => hG₁ ▸ hG x, by simpa using hg.trans (h2.2 h')⟩

end FurtherProofs.MonopoleKnot.SpincBundle
