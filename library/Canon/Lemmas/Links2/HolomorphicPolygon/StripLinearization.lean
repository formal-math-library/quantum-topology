import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedLinearization
import Canon.Published2.HolomorphicPolygon.Regular

/-!
# The linearised equation of a polygon in the coordinates of a strip

A holomorphic map of the strip to the disk carries the linearisation of the equation for polygons
on the disk to that of the equation on the strip, up to the conjugate of its derivative: the
derivative of the structure anticommutes with the structure.

## Main results

* `Published2.Links.HolomorphicPolygon.fderiv_extChartAt_comp`: a derivative in the chart at the
  point is the intrinsic one.
* `Published2.Links.HolomorphicPolygon.linearization_comp`: the linearised equation on the strip.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

open FloerAnalysis HeegaardFloer Metric Set
open FarFloer.ContactIndependence (scaleBy)

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The field `ξ` along `u`, read in the chart at `x`. -/
def readField (u : ℂ → X) (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) (x : X) (z : ℂ) :
    Fin d → ℂ :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x) (u z) (ξ z)

/-- The derivative in the chart at its own point is the intrinsic one. -/
theorem fderiv_extChartAt_comp {u : ℂ → X} {z : ℂ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z) (w : ℂ) :
    fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) ∘ u) z w =
      (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z w) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hc : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)) (u z) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hid : ∀ w : Fin d → ℂ, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)) (u z) w = w := fun w => by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _),
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source _ _)]
    exact (tangentBundleCore 𝓘(ℝ, Fin d → ℂ) X).coordChange_self _ _ (mem_chart_source _ _) w
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hc hu]
  exact hid _

/-- **The linearised equation in the coordinates of a strip.** -/
theorem linearization_comp {J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p} {u : ℂ → X}
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {S : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {c : ℂ}
    {L : ℝ × ℝ →L[ℝ] ℂ} (hS : HasFDerivAt S L p) (h1 : L (1, 0) = c) (h2 : L (0, 1) = Complex.I * c)
    (hsq : ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q), J (S p) q (J (S p) q w) = -w)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u (S p))
    (heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u (S p) Complex.I =
      J (S p) (u (S p)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u (S p) (1 : ℂ)))
    (hξ : DifferentiableAt ℝ (readField u ξ (u (S p))) (S p)) :
    fderiv ℝ (fun q => readField u ξ (u (S p)) (S q)) p (1, 0) +
        (show Fin d → ℂ from J (S p) (u (S p))
          (fderiv ℝ (fun q => readField u ξ (u (S p)) (S q)) p (0, 1))) +
        fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J (u (S p)) (S p, e))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (u (S p)) (u (S p))) (ξ (S p))
          (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (u (S p)) (u (S q))) p (0, 1)) =
      scaleBy (conj c) (J (S p) (u (S p))) (linearization J u ξ (S p)) := by
  set z := S p
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)
  set ν := readField u ξ (u z)
  set A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := J z (u z)
  set D := fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J (u z) (z, e)) (φ (u z)) (ξ z)
  have hA : ∀ w, A (A w) = -w := hsq (u z)
  have hanti : ∀ w, D (A w) = -A (D w) :=
    FloerTheory.RectangleSigns.fderiv_familyInChart_anticomm hsq (u z) (ξ z)
  have hφu : DifferentiableAt ℝ (φ ∘ u) z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (mem_chart_source _ (u z))).comp z hu)
  have hν' : fderiv ℝ (fun q => ν (S q)) p = (fderiv ℝ ν z).comp L :=
    (hξ.hasFDerivAt.comp p hS).fderiv
  have hφ' : fderiv ℝ (fun q => φ (u (S q))) p = (fderiv ℝ (φ ∘ u) z).comp L :=
    (hφu.hasFDerivAt.comp p hS).fderiv
  have hcr : fderiv ℝ (φ ∘ u) z Complex.I = A (fderiv ℝ (φ ∘ u) z 1) := by
    rw [fderiv_extChartAt_comp hu, fderiv_extChartAt_comp hu]
    exact heq
  have e : ∀ (D : ℂ →L[ℝ] (Fin d → ℂ)) (c : ℂ),
      D c = c.re • D 1 + c.im • D Complex.I := fun D c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hlin : linearization J u ξ z =
      fderiv ℝ ν z 1 + A (fderiv ℝ ν z Complex.I) + D (fderiv ℝ (φ ∘ u) z Complex.I) := rfl
  rw [hlin, hν', hφ', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h1, h2, e _ c, e _ (Complex.I * c),
    e (fderiv ℝ (φ ∘ u) z) (Complex.I * c), hcr]
  change _ + A _ + D _ = _
  simp only [scaleBy, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, zero_mul, one_mul, zero_sub, zero_add, map_add, map_smul, map_neg, hanti, hA,
    add_apply, smul_apply, ContinuousLinearMap.id_apply]
  module

end Published2.Links.HolomorphicPolygon

end
