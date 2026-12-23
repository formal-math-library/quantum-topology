/-
Smooth families of sections and maps between the fibres.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderFibreMap

/-!
# Smooth families of sections and maps between the fibres

Smooth maps between the fibres of two bundles carry smooth families of sections to smooth families.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.isSmoothFamily`: **the families**.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Smooth families** are carried to smooth families. -/
theorem MetricBundle.IsFibreMap.isSmoothFamily {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
    {j : OpenPartialHomeomorph X' X} {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {F : MetricBundle T V} {F' : MetricBundle T' V'} {P : X' → V →L[ℝ] V'}
    (h : F'.IsFibreMap F j P) (hj : j.source = univ) {d : ℕ} {f : (Fin d → ℝ) → X → V}
    (hf : F.IsSmoothFamily univ f) : F'.IsSmoothFamily univ fun c x => P x (f c (j x)) := by
  induction d generalizing E H X E' H' X' n with
  | zero =>
    have h1 : F'.IsSmooth fun x => P x (f 0 (j x)) := MetricBundle.isSmooth_iff.2 fun x =>
      h.isSmoothAt (hj ▸ mem_univ x) ((hf.isSmooth (mem_univ 0)).isSmoothAt _)
    exact h1.isSmoothFamily.congr fun c _ _ => by rw [Subsingleton.elim c 0]
  | succ d ih =>
    refine MetricBundle.isSmoothFamily_succ_iff.2 (ih h.cylinder ?_
      (MetricBundle.isSmoothFamily_succ_iff.1 hf))
    simp [hj]

end FurtherProofs.Orbifold
