/-
Smooth maps to SU(n) and gauge transformations of the trivial SU(n)-bundle.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Other.Proofs.Manifold.GaugeTransformation
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Gauge transformations of the trivial `SU(n)`-bundle

`Canon.IsGaugeTransformation` says that a map `g` from a manifold to the complex matrices has smooth
entries and values in `SU(n)`.  These maps are the gauge transformations `Gauge.GaugeTransformation`
for the group `SU(n)`, on every manifold
(`Published2.Links.Gauge.isGaugeTransformation_iff`).  They act on connections in the same way
(`Published2.Links.Gauge.carries_iff_gaugeTransform_eq`), so that gauge equivalence is the same
relation (`Published2.Links.Gauge.isGaugeEquivalent_iff`).
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The entry of a matrix, as a continuous real-linear map. -/
def entry (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

/-- **Gauge transformations of the trivial `SU(n)`-bundle.**  A map to the complex matrices has
smooth entries and values in `SU(n)` exactly when it is a gauge transformation for `SU(n)`. -/
theorem isGaugeTransformation_iff (g : M → Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsGaugeTransformation I g ↔
      ∃ γ : Gauge.GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin n) ℂ), γ.toFun = g := by
  constructor
  · intro h
    have hu : ∀ x, g x * star (g x) = 1 := fun x ↦
      Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (h.mem x)).1
    have hu' : ∀ x, star (g x) * g x = 1 := fun x ↦
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (h.mem x)).1
    refine ⟨⟨g, ?_, h.mem, fun x ↦ ⟨⟨g x, star (g x), hu x, hu' x⟩, rfl⟩, fun x ↦ ?_⟩, rfl⟩
    · have h1 : g = fun x ↦ ∑ i, ∑ j,
          LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℝ i j) (g x i j) :=
        funext fun x ↦ Matrix.matrix_eq_sum_single (g x)
      rw [h1]
      exact contMDiff_finsetSum fun i _ ↦ contMDiff_finsetSum fun j _ ↦
        (ContinuousLinearMap.contMDiff _).comp (h.smooth i j)
    · rw [Ring.inverse_unit (⟨g x, star (g x), hu x, hu' x⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ)]
      exact (star (⟨g x, h.mem x⟩ : Matrix.specialUnitaryGroup (Fin n) ℂ)).2
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.mem', fun i j ↦ (entry i j).contMDiff.comp γ.smooth'⟩

omit [IsManifold I ∞ M] in
/-- The differential of a smooth map to the matrices, taken entry by entry. -/
theorem matrixDifferential_apply {g : M → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ g) (x : M) (v : TangentSpace I x) :
    Canon.matrixDifferential I g x v = NormedSpace.fromTangentSpace (g x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v) := by
  refine Matrix.ext fun i j ↦ ?_
  have h := ((entry i j).hasMFDerivAt.comp x
    (hg.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
  exact congrArg (fun L : E →L[ℝ] ℂ ↦ L v) h

/-- **The action on connections.**  A gauge transformation of the trivial `SU(n)`-bundle carries a
connection to another one exactly when the second is `g⁻¹ A g + g⁻¹ dg` as a form of matrices. -/
theorem carries_iff_gaugeTransform_eq
    (γ : Gauge.GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin n) ℂ))
    {A A' : Gauge.Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    {B B' : Canon.MatrixOneForm I M n} (hB : ∀ x v, B x v = A x ![v])
    (hB' : ∀ x v, B' x v = A' x ![v]) :
    γ.Carries A A' ↔ Canon.gaugeTransform γ.toFun B = B' := by
  have h : ∀ x v, Canon.gaugeTransform γ.toFun B x v = Ring.inverse (γ x) * A x ![v] * γ x +
      Ring.inverse (γ x) * NormedSpace.fromTangentSpace (γ x)
        (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) γ x v) := fun x v ↦ by
    have hu := Matrix.mem_specialUnitaryGroup_iff.1 (γ.mem' x)
    rw [Ring.inverse_unit (⟨γ x, star (γ x), Matrix.mem_unitaryGroup_iff.1 hu.1,
      Matrix.mem_unitaryGroup_iff'.1 hu.1⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      ← matrixDifferential_apply γ.smooth', ← hB, mul_assoc, ← mul_add]
    rfl
  constructor
  · exact fun hc ↦ funext fun x ↦ LinearMap.ext fun v ↦
      (h x v).trans ((hc x v).symm.trans (hB' x v).symm)
  · rintro rfl x v
    exact (hB' x v).symm.trans (h x v)

/-- Gauge equivalence of connections on the trivial `SU(n)`-bundle is the same relation for
connections and for their forms of matrices. -/
theorem isGaugeEquivalent_iff
    {A A' : Gauge.Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    {B B' : Canon.MatrixOneForm I M n} (hB : ∀ x v, B x v = A x ![v])
    (hB' : ∀ x v, B' x v = A' x ![v]) :
    Canon.IsGaugeEquivalent B B' ↔ Gauge.GaugeEquivalent A A' := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨γ, rfl⟩ := (isGaugeTransformation_iff g).1 hg
    exact ⟨γ, (carries_iff_gaugeTransform_eq γ hB hB').2 h⟩
  · rintro ⟨γ, h⟩
    exact ⟨γ.toFun, (isGaugeTransformation_iff _).2 ⟨γ, rfl⟩,
      (carries_iff_gaugeTransform_eq γ hB hB').1 h⟩

end Published2.Links.Gauge
