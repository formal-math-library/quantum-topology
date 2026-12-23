/-
The bundle of quaternion algebras of a line bundle with given sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle

/-!
# Line bundles with sections

Sections of a line bundle without common zeros map its fibres to lines in `ℂ^m`.  The bundle of
quaternion algebras of the line bundle is that of these lines.

## Main definition

* `FurtherProofs.InstantonKnot.lineOf f`: the field of lines of the sections `f`.

## Main result

* `FurtherProofs.InstantonKnot.LineBundle.isOfLine`: the bundle is that of the lines.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m : ℕ} {T : MetricFrame I M n}

/-- The projections onto the lines which contain the conjugates of the vectors `f · x`. -/
def lineOf {M : Type*} {m : ℕ} (f : Fin m → M → ℂ) (x : M) : Matrix (Fin m) (Fin m) ℂ :=
  .of fun a b => conj (f a x) * f b x

omit [TopologicalSpace M] in
/-- The lines contain the conjugates of the vectors. -/
theorem projectsOnto_lineOf {f : Fin m → M → ℂ} {x : M} (h : ∑ a, ‖f a x‖ ^ 2 = 1) :
    ProjectsOnto (lineOf f x) fun a => conj (f a x) where
  sum_eq := by
    rw [← Complex.ofReal_one, ← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.conj_conj, Complex.conj_mul', Complex.ofReal_pow]
  apply_eq a b := by rw [Complex.conj_conj]; rfl

namespace LineBundle

variable {L : LineBundle T}

/-- Sections of the line bundle as sections of the bundle of quaternion algebras. -/
theorem isSmooth_timesJ {f : M → ℂ} (hf : L.toMetricBundle.IsSmooth f) :
    L.toQuaternionBundle.IsSmooth fun x => timesJ (f x) := fun k =>
  timesJ.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hf k)

/-- **The bundle of quaternion algebras of a line bundle** is that of the lines which are given by
sections without common zeros. -/
theorem isOfLine {f : Fin m → M → ℂ} (hf : ∀ a, L.toMetricBundle.IsSmooth (f a))
    (h : ∀ x, ∑ a, ‖f a x‖ ^ 2 = 1) : L.toQuaternionBundle.IsOfLine (lineOf f) := by
  refine ⟨fun _ => .refl ℝ ℍ[ℝ], fun x a => conj (f a x), fun _ _ _ => rfl,
    fun x => projectsOnto_lineOf (h x), fun k => ?_, fun a => ?_⟩
  · exact (contMDiffOn_const (c := ofPair Complex.I 0)).congr fun x _ =>
      (lineTurn_ofPair _ _ _).trans (by rw [mul_zero])
  · simp only [Complex.conj_conj]
    exact isSmooth_timesJ (hf a)

end LineBundle

end FurtherProofs.InstantonKnot
