/-
Sections of imaginary units on a part of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Part
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap

/-!
# Sections of imaginary units on parts

A section of imaginary units over a four-manifold restricts to one over each of its parts.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsEmbedded.isUnitSection`: the restriction.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- A section of imaginary units is one for each bundle with the same sections. -/
theorem QuaternionBundle.IsUnitSection.comp {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {s : M → ℍ[ℝ]}
    (hs : F.IsUnitSection s) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' n} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph M' M} (h : F'.AgreesAlong F.toMetricBundle j)
    (hj : j.source = univ) : F'.IsUnitSection (s ∘ j) := by
  obtain ⟨B, b, h1⟩ :=
    QuaternionBundle.exists_isBundleMap h.isPositive (fun _ _ _ => rfl) h.isCovered
  exact ⟨MetricBundle.isSmooth_iff.2 fun x => h1.isSmoothAt_comp (hj ▸ mem_univ x)
    (hs.isSmooth.isSmoothAt _), fun x => hs.norm_eq_one (j x), fun x => hs.re_eq_zero (j x)⟩

/-- **Sections of imaginary units** on a part of a four-manifold. -/
theorem Bordism.IsEmbedded.isUnitSection {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {ι κ : Type}
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {U : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M} {a : OpenPartialHomeomorph X.Space M}
    (h : X.IsEmbedded F U e e' a) {s : M → ℍ[ℝ]} (hs : F.IsUnitSection s) :
    X.bundle.IsUnitSection (s ∘ a) :=
  hs.comp h.agreesAlong h.source_eq

end FurtherProofs.InstantonKnot
