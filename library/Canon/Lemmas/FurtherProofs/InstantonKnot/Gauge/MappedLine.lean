/-
Bundles of isomorphic lines.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line

/-!
# Bundles of isomorphic lines

The bundle of a field of complex lines is also that of each isomorphic one.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.of_mapsLine`.
-/

open scoped Manifold ContDiff ComplexConjugate Matrix
open Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {n m m' : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {P : M → Matrix (Fin m) (Fin m) ℂ}
  {P' : M → Matrix (Fin m') (Fin m') ℂ} {R : M → Matrix (Fin m') (Fin m) ℂ}

/-- **Isomorphic lines have the same bundle.** -/
theorem QuaternionBundle.IsOfLine.of_mapsLine (h : F.IsOfLine P) (h' : IsLineField I P')
    (hR : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => R x a b) (hR' : ∀ x, MapsLine (R x) (P x) (P' x)) :
    F.IsOfLine P' := by
  obtain ⟨T', F', -, hF'⟩ := h'.exists_isOfLine T
  obtain ⟨W, hW, hF⟩ := h.exists_isCovered_of_mapsLine hF' (j := .refl M) (R := fun x => (R x)ᴴ)
    contMDiffOn_id (fun a b => (Complex.conjCLE.contDiff.comp_contMDiff (hR b a)).contMDiffOn)
    fun x _ => by
      obtain ⟨s, s', hs, hs', h1⟩ := hR' x
      exact ⟨s', s, hs', hs, fun a b => by simp [h1, mul_comm]⟩
  exact hF'.of_isCovered hW rfl contMDiff_id hF

end FurtherProofs.InstantonKnot
