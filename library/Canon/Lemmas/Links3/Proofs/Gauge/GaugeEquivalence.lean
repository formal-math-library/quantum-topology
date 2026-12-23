/-
Gauge equivalence of `SU(n)`-connections in its two versions.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Links3.Proofs.Gauge.MatrixOneForm
import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation

/-!
# Gauge equivalence

Two connections on the trivial `SU(n)`-bundle are gauge equivalent in the published sense
(`Gauge.GaugeEquivalent`) exactly when their forms are so in the sense of the proofs
(`Canon.IsGaugeEquivalent`).  Both say that `A' = g⁻¹ A g + g⁻¹ dg` for a smooth map `g` to `SU(n)`;
the published version takes derivatives of matrix-valued maps and the inverse in the algebra of
matrices, the other one takes derivatives entry by entry and the conjugate transpose.

## Main results

* `isGaugeTransformation_iff`: the gauge transformations are the same maps.
* `carries_iff`: they act on connections in the same way.
* `isGaugeEquivalent_iff`: gauge equivalence is the same relation.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.SUConnection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The inverse of a special unitary matrix in the algebra of matrices is its conjugate
transpose. -/
theorem inverse_eq_conjTranspose {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ specialUnitaryGroup (Fin n) ℂ) : Ring.inverse X = Xᴴ :=
  Ring.inverse_unit (⟨X, Xᴴ, mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hX).1,
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hX).1⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ)

variable [IsManifold I ∞ M]

/-- The gauge transformations of the trivial `SU(n)`-bundle are the same maps in both versions. -/
theorem isGaugeTransformation_iff (g : M → Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsGaugeTransformation I g ↔
      ∃ u : Gauge.GaugeTransformation I M (specialUnitaryGroup (Fin n) ℂ), ⇑u = g := by
  constructor
  · intro hg
    refine ⟨⟨g, contMDiff_matrix_iff.2 hg.smooth, hg.mem, fun x => ?_, fun x => ?_⟩, rfl⟩
    · exact ⟨⟨g x, (g x)ᴴ, hg.mul_conjTranspose x, hg.conjTranspose_mul x⟩, rfl⟩
    · rw [inverse_eq_conjTranspose (hg.mem x)]
      exact hg.conjTranspose.mem x
  · rintro ⟨u, rfl⟩
    exact ⟨u.mem', contMDiff_matrix_iff.1 u.smooth'⟩

/-- A gauge transformation carries one connection to another in one version exactly when it does in
the other. -/
theorem carries_iff (u : Gauge.GaugeTransformation I M (specialUnitaryGroup (Fin n) ℂ))
    (A B : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ)) :
    u.Carries A B ↔ Canon.gaugeTransform u (toMatrixOneForm A.toFun) = toMatrixOneForm B.toFun := by
  have key : ∀ (x : M) (v : TangentSpace I x),
      Canon.gaugeTransform u (toMatrixOneForm A.toFun) x v =
        Ring.inverse (u x) * A x ![v] * u x + Ring.inverse (u x) *
          NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) u x v) :=
    fun x v => by
      rw [Canon.gaugeTransform_apply, toMatrixOneForm_apply, inverse_eq_conjTranspose (u.mem' x),
        matrixDifferential_apply_eq (u.smooth'.mdifferentiable (by simp) x), mul_add, mul_assoc]
  constructor
  · intro h
    funext x
    ext1 v
    rw [key, ← h x v, toMatrixOneForm_apply]
  · intro h x v
    rw [← key, h, toMatrixOneForm_apply]

/-- **Two connections on the trivial `SU(n)`-bundle are gauge equivalent in the published sense
exactly when their forms are in the sense of the proofs.** -/
theorem isGaugeEquivalent_iff (A B : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ)) :
    Canon.IsGaugeEquivalent (toMatrixOneForm A.toFun) (toMatrixOneForm B.toFun) ↔
      Gauge.GaugeEquivalent A B := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨u, rfl⟩ := (isGaugeTransformation_iff g).1 hg
    exact ⟨u, (carries_iff u A B).2 h⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, (isGaugeTransformation_iff _).2 ⟨u, rfl⟩, (carries_iff u A B).1 hu⟩

end Published3.Links.SUConnection
