/-
Every SU(2) connection has a class of spectral flow.
-/
import Canon.Lemmas.Gauge.TwistedSignature.SpecialUnitary
import Canon.Lemmas.SpectralFlow.DirectSumLeft

/-!
# Existence of the spectral flow of an SU(2) connection

The segment from zero to the quaternion coefficient of a connection has a flow, as soon as the
twisted operators have regular realisations.  It is the flow of the operators of the connection
with a constant scalar operator added, and that summand can be left out.

## Main results

* `Gauge.exists_isSpectralFlow`: the class of spectral flow exists.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- **Existence of the spectral flow.** Given a regular realisation of the twisted operators with
quaternion values, every `SU(2)` connection has a class of spectral flow. -/
theorem exists_isSpectralFlow (R : RegularRealisation ℍ[ℝ] g o S)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ i : ZMod 8, IsSpectralFlow g o A i := by
  obtain ⟨n, hn⟩ := R.exists_segmentFlow (zero_mem _)
    (pairForm_mem_skewCoefficients quaternionForm_mem_imaginaryForms
      (quaternionForm_mem_imaginaryForms (A := A)))
  obtain ⟨m, hm⟩ := hn.directSum_oddSignatureOperator.exists_left_of_directSum_const
  exact ⟨_, m, hm, rfl⟩

end Gauge
