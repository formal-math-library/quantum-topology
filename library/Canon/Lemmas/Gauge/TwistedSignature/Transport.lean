/-
Segments of coefficients under a change of the coefficients.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Realisation
import Canon.Lemmas.SpectralFlow.Quaternionic

/-!
# Changes of coefficients along segments

A smooth field of invertible maps of the values that turns the two ends of a segment of
coefficients into those of another turns every point of the segment, and so preserves the flow.
Two anticommuting constant complex structures that commute with both ends force the flow to be a
multiple of four.

## Main results

* `Gauge.IsSegmentFlow.compForm`: invariance under a change of the coefficients.
* `Gauge.IsSegmentFlow.four_dvd`: segments of quaternionic coefficients.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

/-- The map `L` turns the coefficient `Φ` into `Φ'`: `Φ' L + dL = L Φ`. -/
def Turns (L : M → W →L[ℝ] W')
    (Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
    (Φ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W' →L[ℝ] W')) : Prop :=
  ∀ (x : M) (v : TangentSpace I x) (w : W), Φ' x ![v] (L x w) +
    (show W →L[ℝ] W' from mfderiv I 𝓘(ℝ, W →L[ℝ] W') L x v) w = L x (Φ x ![v] w)

omit [IsManifold I ∞ M] in
/-- What turns the ends of a segment turns the segment. -/
theorem Turns.segment {L : M → W →L[ℝ] W'}
    {Φ Ψ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    {Φ' Ψ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W' →L[ℝ] W')}
    (hΦ : Turns L Φ Φ') (hΨ : Turns L Ψ Ψ') (t : ℝ) :
    Turns L (Φ + t • (Ψ - Φ)) (Φ' + t • (Ψ' - Φ')) := fun x v w => by
  have h1 := hΦ x v w
  have h2 := hΨ x v w
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, _root_.add_apply,
    _root_.smul_apply, _root_.sub_apply, map_add, map_smul, map_sub, ← h1, ← h2]
  module

variable [FiniteDimensional ℝ E]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}

/-- What turns `Φ` into `Φ'`, with a smooth left inverse, carries eigenvectors of the operator of
`Φ` to eigenvectors of the operator of `Φ'`. -/
theorem Turns.map_eigenspace_le {L : M → W →L[ℝ] W'} {P : M → W' →L[ℝ] W}
    (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] W') ∞ L) (hP : ContMDiff I 𝓘(ℝ, W' →L[ℝ] W) ∞ P)
    (hPL : ∀ x w, P x (L x w) = w)
    {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    {Φ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W' →L[ℝ] W')} (hΦ : Turns L Φ Φ') (μ : ℝ) :
    (SpectralFlow.eigenspace (twistedSignature Φ g o) μ).map
        ((compForm (I := I) L 1).prodMap (compForm (I := I) L 3)) ≤
      SpectralFlow.eigenspace (twistedSignature Φ' g o) μ := by
  rw [← eigenspace_twistedSignature_inf_range hL hP hPL hΦ]
  exact inf_le_left

/-- **Change of coefficients.** A smooth field of invertible maps that turns the ends of one
segment into those of another gives both the same spectral flows. -/
theorem IsSegmentFlow.compForm {L : M → W →L[ℝ] W'} {P : M → W' →L[ℝ] W}
    (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] W') ∞ L) (hP : ContMDiff I 𝓘(ℝ, W' →L[ℝ] W) ∞ P)
    (hPL : ∀ x w, P x (L x w) = w) (hLP : ∀ x w, L x (P x w) = w)
    {Φ Ψ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    {Φ' Ψ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W' →L[ℝ] W')}
    (hΦ : Turns L Φ Φ') (hΨ : Turns L Ψ Ψ') {n : ℤ} (h : IsSegmentFlow g o Φ Ψ n) :
    IsSegmentFlow g o Φ' Ψ' n := by
  let e : ∀ k, ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) ≃ₗ[ℝ]
      ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W') := fun k =>
    LinearEquiv.ofLinearMap (Gauge.compForm L k) (Gauge.compForm P k)
      (LinearMap.ext (compForm_compForm hLP)) (LinearMap.ext (compForm_compForm hPL))
  refine SpectralFlow.IsSpectralFlow.of_eigenspace_eq_map ((e 1).prodCongr (e 3))
    (fun t μ => ?_) h
  have h' := eigenspace_twistedSignature_inf_range (g := g) (o := o) hL hP hPL
    (hΦ.segment hΨ t) μ
  rw [inf_eq_left.mpr] at h'
  · exact h'
  · intro q _
    exact ⟨((e 1).prodCongr (e 3)).symm q, ((e 1).prodCongr (e 3)).apply_symm_apply q⟩

/-- **Quaternionic coefficients.** If two anticommuting constant complex structures commute with
the coefficients at both ends of a segment, four divides its flow. -/
theorem IsSegmentFlow.four_dvd (J K : W →L[ℝ] W) (hJ : ∀ w, J (J w) = -w)
    (hK : ∀ w, K (K w) = -w) (hJK : ∀ w, K (J w) = -J (K w))
    {Φ Ψ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦJ : ∀ x v w, Φ x v (J w) = J (Φ x v w)) (hΨJ : ∀ x v w, Ψ x v (J w) = J (Ψ x v w))
    (hΦK : ∀ x v w, Φ x v (K w) = K (Φ x v w)) (hΨK : ∀ x v w, Ψ x v (K w) = K (Ψ x v w))
    {n : ℤ} (h : IsSegmentFlow g o Φ Ψ n) : (4 : ℤ) ∣ n := by
  have hturn : ∀ (T : W →L[ℝ] W) (Θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)),
      (∀ x v w, Θ x v (T w) = T (Θ x v w)) → Turns (fun _ : M => T) Θ Θ := fun T Θ hT x v w => by
    rw [mfderiv_const]
    exact (add_zero _).trans (hT x ![v] w)
  have hmap : ∀ T : W →L[ℝ] W, (∀ w, T (T w) = -w) →
      Turns (fun _ : M => T) Φ Φ → Turns (fun _ : M => T) Ψ Ψ → ∀ (t : ℝ) μ,
        (SpectralFlow.eigenspace (twistedSignature (Φ + t • (Ψ - Φ)) g o) μ).map
            ((Gauge.compForm (I := I) (fun _ : M => T) 1).prodMap
              (Gauge.compForm (I := I) (fun _ : M => T) 3)) ≤
          SpectralFlow.eigenspace (twistedSignature (Φ + t • (Ψ - Φ)) g o) μ :=
    fun T hT h1 h2 t μ => (h1.segment h2 t).map_eigenspace_le (P := fun _ => -T) contMDiff_const
      contMDiff_const (fun _ w => by simp [hT]) μ
  refine SpectralFlow.IsSpectralFlow.four_dvd_of_map_le _ _ ?_ ?_ ?_
    (hmap J hJ (hturn J Φ hΦJ) (hturn J Ψ hΨJ)) (hmap K hK (hturn K Φ hΦK) (hturn K Ψ hΨK)) h
  all_goals
    refine LinearMap.ext fun q => Prod.ext ?_ ?_ <;> funext x <;> ext v
  exacts [hJ _, hJ _, hK _, hK _, hJK _, hJK _]

end Gauge

end
