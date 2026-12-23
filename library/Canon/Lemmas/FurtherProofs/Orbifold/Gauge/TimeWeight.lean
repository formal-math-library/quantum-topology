/-
Products of sections over a cylinder over an orbifold with functions of the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeWeight
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize

/-!
# Functions of the time as weights over orbifolds

Over a cylinder the derivatives of the product of a section with a function of the time are bounded
by those of the section, if the derivatives of the function are bounded.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_orderSize_smul_le`
-/

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- **The derivatives of the product** of a section with a function of the time. -/
theorem MetricFrame.exists_orderSize_smul_le (T : MetricFrame I X n) (m : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ k, ∃ C, ∀ t, |iteratedDeriv k φ t| ≤ C) :
    ∃ C : ℝ≥0, ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] (F : MetricBundle T.cylinder V) (f : ℝ × X → V), F.IsSmooth f →
        ∀ p, F.orderSize m (fun q => φ q.1 • f q) p ≤ C * F.orderSize m f p := by
  obtain ⟨C, hC⟩ := T.cover.exists_orderSize_smul_le m hφ hφ'
  refine ⟨C, fun V _ _ _ F f hf p => ?_⟩
  have h : F.IsSmooth fun q => φ q.1 • f q :=
    hf.smul (hφ.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I) (N := Cover I X)))
  rw [h.orderSize_eq, hf.orderSize_eq]
  exact hC V F.cover _ hf _

end FurtherProofs.Orbifold
