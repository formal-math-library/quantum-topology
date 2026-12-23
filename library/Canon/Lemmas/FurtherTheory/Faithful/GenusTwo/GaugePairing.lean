/-
The pairing of Atiyah and Bott in terms of changes of gauge.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Pairing
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm

/-!
# The pairing of Atiyah and Bott and changes of gauge

Two tangent vectors at a representation of the surface group are given by smooth matrix functions on
the half-plane that change by their cocycles.  The pairing of the vectors is, up to a constant, the
integral over the surface of the trace of `∂p ∂̄p' - ∂p' ∂̄p`; the functions need not be
skew-Hermitian.

## Main results

* `FurtherTheory.Faithful.integral_trace_dz_dzbar`: the pairing as an integral.
-/

open Complex FlatConnection LowDimensionalTopology.TwistedHodge MeasureTheory QuantumRep.SUn Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ} {ρ : IrreducibleRep g n d}

/-- The trace of the product of two skew-Hermitian matrices is real. -/
theorem im_trace_mul_eq_zero {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X)
    (hY : star Y = -Y) : (X * Y).trace.im = 0 := by
  refine conj_eq_iff_im.1 ?_
  rw [← star_def, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, hX, hY,
    neg_mul_neg, Matrix.trace_mul_comm]

variable (n) in
/-- The imaginary part of the trace of a product is a continuous pairing. -/
theorem exists_imTracePairing : ∃ B : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ]
    EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℝ,
      ∀ x y, B x y = (toVec.symm x * toVec.symm y).trace.im := by
  refine ⟨(vecTracePairing n).comp (((-I) • ContinuousLinearMap.id ℂ _).restrictScalars ℝ),
    fun x y => ?_⟩
  change vecTracePairing n (-I • x) y = _
  rw [vecTracePairing_apply, map_smul, smul_mul_assoc, Matrix.trace_smul]
  simp

/-- The trace of `∂p ∂̄p' - ∂p' ∂̄p` in terms of the real differentials. -/
theorem trace_dz_mul_dzbar_sub (p p' : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (dz p z * dzbar p' z - dz p' z * dzbar p z).trace = I / 2 *
      ((fderiv ℝ p z 1 * fderiv ℝ p' z I).trace - (fderiv ℝ p z I * fderiv ℝ p' z 1).trace) := by
  have h1 := Matrix.trace_mul_comm (fderiv ℝ p' z 1) (fderiv ℝ p z 1)
  have h2 := Matrix.trace_mul_comm (fderiv ℝ p' z I) (fderiv ℝ p z I)
  have h3 := Matrix.trace_mul_comm (fderiv ℝ p' z 1) (fderiv ℝ p z I)
  have h4 := Matrix.trace_mul_comm (fderiv ℝ p' z I) (fderiv ℝ p z 1)
  simp only [dz, dzbar, ← smul_sub, Matrix.trace_smul, sub_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, Matrix.trace_sub, Matrix.trace_add, smul_eq_mul, h1, h2, h3, h4]
  ring

/-- The density of two matrix functions, read as vectors. -/
theorem crossDensity_toVec {B : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ]
      EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℝ} {f : ℂ → ℝ}
    (hB : ∀ x y, B (toVec x) (toVec y) = f (x * y).trace) {p p' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {z : ℂ} (hp : DifferentiableAt ℝ p z) (hp' : DifferentiableAt ℝ p' z) :
    crossDensity B (fun z => toVec (p z)) (fun z => toVec (p' z)) z =
      f (fderiv ℝ p z 1 * fderiv ℝ p' z I).trace - f (fderiv ℝ p z I * fderiv ℝ p' z 1).trace := by
  have e : ∀ {p : ℂ → Matrix (Fin n) (Fin n) ℂ}, DifferentiableAt ℝ p z → ∀ v,
      fderiv ℝ (fun z => toVec (p z)) z v = toVec (fderiv ℝ p z v) := fun hp v =>
    DFunLike.congr_fun (((LinearMap.toContinuousLinearMap toVec.toLinearMap).restrictScalars
      ℝ).hasFDerivAt.comp z hp.hasFDerivAt).fderiv v
  rw [crossDensity, e hp, e hp, e hp', e hp', hB, hB]

/-- **The pairing of two tangent vectors** is the integral over the surface of the trace of
`∂p ∂̄p' - ∂p' ∂̄p`, for any matrix functions that change by their cocycles. -/
theorem integral_trace_dz_dzbar (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hpc : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) {c c' : ρ.tangentCocycles} {p p' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hp : IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) p)
    (hp' : IsAffineSection h ρ (fun x => c'.1 (FreeGroup.of x)) p') :
    (π : ℂ)⁻¹ * ∫ z, χ z • (dz p z * dzbar p' z - dz p' z * dzbar p z).trace =
      4 * π * I * atiyahBottPairing c c' := by
  have hL : ∀ (c : ρ.tangentCocycles) (p : ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) p →
      ContDiffOn ℝ 2 (fun z => toVec (p z)) upperHalfPlaneSet ∧
      ∀ x, ∀ z ∈ upperHalfPlaneSet, toVec (p (moebius (ι (PresentedGroup.of x)) z)) =
        toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (toVec (p z)) :=
    fun c p hp =>
      ⟨(((LinearMap.toContinuousLinearMap toVec.toLinearMap).restrictScalars
        ℝ).contDiff.comp_contDiffOn hp.contDiffOn).of_le ENat.LEInfty.out, fun x z hz => by
        rw [hι, hp.apply_moebius x z hz, map_add]
        exact congrArg (_ + ·) (adjointRep_mk ρ (FreeGroup.of x) (p z)).symm⟩
  obtain ⟨hPd, hP⟩ := hL c p hp
  obtain ⟨hQd, hQ⟩ := hL c' p' hp'
  obtain ⟨B, hB⟩ := exists_imTracePairing n
  have h1 := atiyahBottPairing_eq_integral_crossDensity hg hh hι hpc hχ hPd hQd hP hQ
  have h2 := sum_cocycle_eq_integral hg hh hι hpc hχ hPd hQd hP hQ (B := B) fun γ x y => by
    rw [hB, hB, trace_adjointRep]
  rw [Finset.sum_eq_zero fun l _ => by
    simp only [hB, LinearEquiv.symm_apply_apply]
    rw [im_trace_mul_eq_zero (c.2.1 _).1 (c'.2.1 _).1, im_trace_mul_eq_zero (c.2.1 _).1
      (c'.2.1 _).1, sub_zero]] at h2
  have hc := continuousOn_dz isOpen_upperHalfPlaneSet (hp.contDiffOn.of_le ENat.LEInfty.out)
  have hc' := continuousOn_dz isOpen_upperHalfPlaneSet (hp'.contDiffOn.of_le ENat.LEInfty.out)
  have hi : Integrable fun z => χ z • (dz p z * dzbar p' z - dz p' z * dzbar p z).trace :=
    integrable_cutoff hχ ((LinearMap.continuous_of_finiteDimensional
      (Matrix.traceLinearMap (Fin n) ℂ ℂ)).comp_continuousOn
        ((hc.1.mul hc'.2).sub (hc'.1.mul hc.2)))
  have hw : ∀ z, (χ z • (dz p z * dzbar p' z - dz p' z * dzbar p z).trace).re =
      -(1 / 2) * (χ z * crossDensity B (fun z => toVec (p z)) (fun z => toVec (p' z)) z) ∧
      (χ z • (dz p z * dzbar p' z - dz p' z * dzbar p z).trace).im = 1 / 2 *
        (χ z * crossDensity (vecTracePairing n) (fun z => toVec (p z)) (fun z => toVec (p' z)) z) :=
    fun z => by
      by_cases hz : χ z = 0
      · simp [hz]
      have hzU := hχ.tsupport_subset (subset_tsupport _ hz)
      rw [crossDensity_toVec (f := im) (fun x y => hB _ _) (hp.differentiableAt hzU)
        (hp'.differentiableAt hzU), crossDensity_toVec (f := re) (fun x y => rfl)
        (hp.differentiableAt hzU) (hp'.differentiableAt hzU), trace_dz_mul_dzbar_sub]
      generalize (fderiv ℝ p z 1 * fderiv ℝ p' z I).trace = a
      generalize (fderiv ℝ p z I * fderiv ℝ p' z 1).trace = b
      constructor <;> simp <;> ring
  rw [← integral_re_add_im hi]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, fun z => (hw z).1, fun z => (hw z).2,
    integral_const_mul]
  generalize (∫ z, χ z * crossDensity B _ _ z) = a at h2 ⊢
  generalize (∫ z, χ z * crossDensity (vecTracePairing n) _ _ z) = b at h1 ⊢
  obtain rfl : a = 0 := by linarith
  obtain rfl : b = 8 * π ^ 2 * atiyahBottPairing c c' := by linarith
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [RCLike.I_to_complex, RCLike.ofReal_eq_complex_ofReal]
  push_cast
  field_simp
  ring

end FurtherTheory.Faithful
