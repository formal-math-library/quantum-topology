/-
The growth of covariant derivatives along the line of a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize

/-!
# Covariant derivatives along the line of a cylinder over an orbifold

The change of the covariant derivatives of a section, up to an order, between two times is bounded
by the integral of those of its derivative in the direction of the line.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.orderSize_sub_cylinder_le`: the change.
* `FurtherProofs.Orbifold.MetricBundle.orderSize_cylinder_le`: the growth of the norm.
-/

open scoped Manifold ContDiff
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {f : ℝ × X → V}

/-- Translated sections are smooth. -/
theorem IsSmooth.comp_add (hf : F.cylinder.IsSmooth f) (c : ℝ) :
    F.cylinder.IsSmooth fun p => f (p.1 + c, p.2) :=
  InstantonKnot.MetricBundle.IsSmooth.comp_add (F := F.cover) hf c

variable [FiniteDimensional ℝ V] [I.Boundaryless]

/-- The derivatives of translated sections. -/
theorem orderSize_comp_add (hf : F.cylinder.IsSmooth f) (m : ℕ) (c : ℝ) (p : ℝ × X) :
    F.cylinder.orderSize m (fun p => f (p.1 + c, p.2)) p =
      F.cylinder.orderSize m f (p.1 + c, p.2) := by
  rw [(hf.comp_add c).orderSize_eq, hf.orderSize_eq]
  exact InstantonKnot.MetricBundle.orderSize_comp_add (F := F.cover) hf m c _

/-- The size of the derivative along the line, on the manifold over the cylinder. -/
private theorem orderSize_deriv_eq (hf : F.cylinder.IsSmooth f) (m : ℕ) (p : ℝ × X) :
    F.cylinder.orderSize m (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) p =
      F.cover.cylinder.orderSize m (fun q : ℝ × Cover I X =>
        _root_.deriv (fun r => f (r, proj q.2)) q.1) (p.1, lift p.2) := by
  have h : F.cylinder.IsSmooth fun p => _root_.deriv (fun r => f (r, p.2)) p.1 := by
    refine (congrArg F.cover.cylinder.IsSmooth (funext fun q => ?_)).mp
      (InstantonKnot.MetricBundle.IsSmooth.cylinder_deriv_zero (F := F.cover) hf)
    exact InstantonKnot.MetricBundle.cylinder_deriv_zero (F := F.cover)
      (InstantonKnot.MetricBundle.IsSmooth.isDiffAt hf q)
  exact h.orderSize_eq m p

/-- **The change along the line** of the covariant derivatives of a section of a cylinder. -/
theorem orderSize_sub_cylinder_le (F : MetricBundle T V) (m : ℕ) {f : ℝ × X → V}
    (hf : F.cylinder.IsSmooth f) (c t : ℝ) (x : X) :
    F.cylinder.orderSize m (fun p => f (p.1 + c, p.2) - f p) (t, x) ≤
      ∫⁻ r in uIoc t (t + c),
        F.cylinder.orderSize m (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (r, x) := by
  simp only [orderSize_deriv_eq hf]
  rw [((hf.comp_add c).sub hf).orderSize_eq]
  exact F.cover.orderSize_sub_cylinder_le m hf c t (lift x)

/-- **Growth along the line** of the covariant derivatives of a section of a cylinder. -/
theorem orderSize_cylinder_le (F : MetricBundle T V) (m : ℕ) {f : ℝ × X → V}
    (hf : F.cylinder.IsSmooth f) (s t : ℝ) (x : X) :
    F.cylinder.orderSize m f (t, x) ≤ F.cylinder.orderSize m f (s, x) +
      ∫⁻ r in uIoc s t,
        F.cylinder.orderSize m (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (r, x) := by
  simp only [orderSize_deriv_eq hf, hf.orderSize_eq]
  exact F.cover.orderSize_cylinder_le m hf s t (lift x)

end FurtherProofs.Orbifold.MetricBundle
