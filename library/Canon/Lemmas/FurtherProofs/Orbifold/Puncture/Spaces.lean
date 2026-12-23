/-
Square integrable forms on four-orbifolds with and without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Volume

/-!
# Square integrable forms without finitely many points

The metrics on a four-orbifold and on the orbifold without finitely many points are conformal.  The
square integrable values of the deformation operator correspond.  Square integrable one-forms
without the points are square integrable with them, as the factor between the lengths is bounded.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.value`: the values which correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_formLp`: one-forms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_valueLp`: values.
-/

open scoped Quaternion NNReal
open MeasureTheory
open FurtherProofs.PropertyP (FormSpace valueTurn)
open FurtherProofs.InstantonKnot (ImaginaryForm formMap toForm imaginaryPart imaginaryEquiv)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

/-- A field of linear maps along a map as an operator, if it is bounded by the square root of the
density of the measures. -/
private theorem exists_lpMap_of_map {X X' V W : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure X} {ν : Measure X'} {j : X' → X} (hj : Measure.QuasiMeasurePreserving j ν μ)
    {ρ : X' → ℝ} (hρ : Measurable ρ) (hρ0 : ∀ y, 0 < ρ y)
    (hμ : (ν.withDensity fun y => ENNReal.ofReal (ρ y ^ 2)).map j = μ) {B : X' → V →L[ℝ] W}
    (hB : AEStronglyMeasurable B ν) {C : ℝ≥0} (hC : ∀ y, ‖B y‖ ≤ C * ρ y) :
    ∃ e : Lp V 2 μ →L[ℝ] Lp W 2 ν, ∀ f, e f =ᵐ[ν] fun y => B y (f (j y)) := by
  have hle (f : Lp V 2 μ) : eLpNorm (fun y => B y (f (j y))) 2 ν ≤ C * eLpNorm f 2 μ := by
    have hf : Measurable fun x => ‖f x‖ₑ ^ (2 : ℝ) := (Lp.stronglyMeasurable f).enorm.pow_const 2
    have h1 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ y, ‖ρ y • f (j y)‖ₑ ^ (2 : ℝ) ∂ν := by
      nth_rw 1 [← hμ]
      refine (lintegral_map hf hj.measurable).trans ((lintegral_withDensity_eq_lintegral_mul ν
        (hρ.pow_const 2).ennreal_ofReal (hf.comp hj.measurable)).trans
          (lintegral_congr fun y => ?_))
      rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two ‖ρ y‖ₑ,
        Real.enorm_of_nonneg (hρ0 y).le, ← ENNReal.ofReal_pow (hρ0 y).le]
      rfl
    have h2 : eLpNorm f 2 μ = eLpNorm (fun y => ρ y • f (j y)) 2 ν := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofNat, h1]
    rw [h2, ← ENNReal.ofReal_coe_nnreal]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun y => ?_) 2
    refine ((B y).le_of_opNorm_le (hC y) _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (hρ0 y).le, mul_assoc]
  have hmem (f : Lp V 2 μ) : MemLp (fun y => B y (f (j y))) 2 ν :=
    ⟨isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hB.prodMk ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hj)),
      (hle f).trans_lt (by finiteness [Lp.eLpNorm_lt_top f])⟩
  have hnorm (f : Lp V 2 μ) : ‖(hmem f).toLp‖ ≤ C * ‖f‖ := by
    have h1 := ENNReal.toReal_mono (by finiteness [Lp.eLpNorm_lt_top f]) (hle f)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_toLp _ (hmem f), ← Lp.norm_def] at h1
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp
      map_add' := fun f g => Lp.ext ?_
      map_smul' := fun r f => Lp.ext ?_ } C hnorm, fun f => (hmem f).coeFn_toLp⟩
  · filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
      Lp.coeFn_add (hmem f).toLp (hmem g).toLp, hj.ae (Lp.coeFn_add f g)] with y h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add]
  · filter_upwards [(hmem (r • f)).coeFn_toLp, (hmem f).coeFn_toLp,
      Lp.coeFn_smul r (hmem f).toLp, hj.ae (Lp.coeFn_smul r f)] with y h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul]

section Turn

variable {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
  {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ a b, U (a * b) = U a * U b)

include hA in
private theorem isUnit_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1
  (IsUnit.of_mul_eq_one _ ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 hA))

/-- Rotations and automorphisms act on one-forms with imaginary values by isometries. -/
private def turnForm : ImaginaryForm 4 ≃ₗᵢ[ℝ] ImaginaryForm 4 where
  toLinearEquiv := (imaginaryEquiv (isUnit_det hA) hU).toLinearEquiv
  norm_map' a := by
    refine (toForm.norm_map _).symm.trans (Eq.trans ?_ (toForm.norm_map a))
    refine (congrArg norm (InstantonKnot.toForm_imaginaryEquiv (isUnit_det hA) hU a)).trans ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [InstantonKnot.formMap_apply_eq, LinearIsometryEquiv.norm_map]
    exact PropertyP.sum_norm_sum_smul_sq hA _

private theorem toForm_turnForm (a : ImaginaryForm 4) :
    toForm (turnForm hA hU a) = formMap A (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) :=
  InstantonKnot.toForm_imaginaryEquiv (isUnit_det hA) hU a

end Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

/-- The values without the points. -/
def value (y : M') : FormSpace →L[ℝ] FormSpace :=
  p.factor y ^ 2 • formMap (valueTurn ((p.factor y)⁻¹ • p.matrix y)) (p.turn y).symm

private theorem symm_mul (y : M') (a b : ℍ[ℝ]) :
    (p.turn y).symm (a * b) = (p.turn y).symm a * (p.turn y).symm b :=
  (p.turn y).injective (by simp [p.isBundleMap.map_mul])

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
  [BorelSpace M'] [I.Boundaryless] [T2Space M] [Finite ι]

omit [T2Space M] in
private theorem absolutelyContinuous_stretch (G : T.Stretch) : T.volume ≪ (T.stretch G).volume := by
  rw [MetricFrame.Stretch.volume_stretch]
  exact withDensity_absolutelyContinuous'
    G.continuous_det.measurable.inv.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y => by simpa using G.det_pos y)

/-- The changes of one-forms and of values are measurable. -/
private theorem aestronglyMeasurable_formMap :
    AEStronglyMeasurable (fun y => (formMap ((p.factor y)⁻¹ • p.matrix y)
      ((p.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))) T'.volume ∧
    AEStronglyMeasurable (fun y => (formMap (valueTurn ((p.factor y)⁻¹ • p.matrix y))
      ((p.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))) T'.volume := by
  obtain ⟨G, hG⟩ := p.exists_stretch
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : T.Stretch, ∀ y, G₁.toFun y = 1 := ⟨1, fun _ => rfl⟩
  have h1 := p.isBundleMap.stretch G G₁ (R := fun y => (p.factor y)⁻¹ • p.matrix y) fun y _ => by
    rw [hG, hG₁, mul_one, Matrix.smul_mul, one_mul]
  have h2 : (T'.stretch G).volume ≪ T'.volume := by
    rw [MetricFrame.Stretch.volume_stretch]
    exact withDensity_absolutelyContinuous _ _
  have h3 := p.quasiMeasurePreserving.mono h2 (absolutelyContinuous_stretch G₁)
  exact ⟨(h1.isFibreMap_forms.aestronglyMeasurable p.source_eq h3).mono_ac
    (absolutelyContinuous_stretch G), ((h1.isFibreMap_values fun y _ =>
      p.smul_matrix_mem y).aestronglyMeasurable p.source_eq h3).mono_ac
        (absolutelyContinuous_stretch G)⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [Finite ι] [I.Boundaryless] in
private theorem aestronglyMeasurable_turnForm {A : M' → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ y, A y ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (h : AEStronglyMeasurable (fun y => formMap (A y) ((p.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
      T'.volume) : AEStronglyMeasurable (fun y =>
        (turnForm (hA y) (p.symm_mul y) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) T'.volume := by
  have h1 : Continuous fun L : FormSpace →L[ℝ] FormSpace =>
      imaginaryPart ∘L L ∘L (toForm (n := 4)).toContinuousLinearMap :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact h1.comp_aestronglyMeasurable h

section

variable {B : M' → ImaginaryForm 4 ≃ₗᵢ[ℝ] ImaginaryForm 4}
  (hB : AEStronglyMeasurable (fun y => (B y : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) T'.volume)
include hB

/-- Square integrable fields without the points are square integrable with the points, if the
factor `r` between them is not too small. -/
private theorem exists_lpMap {r : M' → ℝ} (hr : Measurable r) (hr0 : ∀ y, 0 < r y) {C : ℝ≥0}
    (hC : ∀ y, p.factor y ^ 2 ≤ C * r y) :
    ∃ e : Lp (ImaginaryForm 4) 2 T'.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ∀ f, ∀ᵐ y ∂T'.volume, f y = r y • B y (e f (j y)) := by
  have h1 : AEStronglyMeasurable
      (fun y => ((B y).symm : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) T'.volume :=
    (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hB).congr
      (ae_of_all _ fun y => (B y).adjoint_eq_symm)
  have h2 (x : M) : ‖(r (j.symm x))⁻¹ •
      ((B (j.symm x)).symm : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)‖ ≤
        C * (p.factor (j.symm x) ^ 2)⁻¹ := by
    have h3 := hr0 (j.symm x)
    have h4 := p.factor_pos (j.symm x)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h3.le]
    refine (mul_le_of_le_one_right (inv_pos.2 h3).le
      (B (j.symm x)).symm.toLinearIsometry.norm_toContinuousLinearMap_le).trans ?_
    rw [inv_le_iff_one_le_mul₀ h3, mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact hC _
  obtain ⟨e, he⟩ := exists_lpMap_of_map p.quasiMeasurePreserving_symm
    ((p.continuous_factor.measurable.comp p.measurable_symm).pow_const 2).inv
      (fun _ => inv_pos.2 (pow_pos (p.factor_pos _) 2)) p.map_symm_withDensity
        ((hr.comp p.measurable_symm).inv.aestronglyMeasurable.smul
          (h1.comp_quasiMeasurePreserving p.quasiMeasurePreserving_symm)) h2
  refine ⟨e, fun f => ?_⟩
  filter_upwards [p.quasiMeasurePreserving.ae (he f)] with y hy
  rw [hy]
  simp [p.symm_apply_apply, (hr0 y).ne']

/-- Square integrable fields correspond if the factor between them is the square of that between
the lengths. -/
private theorem exists_lpEquiv :
    ∃ e : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume,
      ∀ f, ∀ᵐ y ∂T'.volume, e f y = p.factor y ^ 2 • B y (f (j y)) := by
  have h0 := p.continuous_factor.measurable.pow_const 2
  have h1 (y : M') : 0 < p.factor y ^ 2 := pow_pos (p.factor_pos y) 2
  have h2 (y : M') : ‖p.factor y ^ 2 • (B y : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)‖ ≤
      (1 : ℝ≥0) * p.factor y ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (h1 y).le, NNReal.coe_one, one_mul]
    exact mul_le_of_le_one_right (h1 y).le (B y).toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨e, he⟩ := exists_lpMap_of_map p.quasiMeasurePreserving h0 h1 p.map_withDensity
    (h0.aestronglyMeasurable.smul hB) h2
  obtain ⟨e', he'⟩ := p.exists_lpMap hB h0 h1 (C := 1) (by simp)
  refine ⟨.equivOfInverse e e' (fun f => Lp.ext ((p.ae_iff _).1 ?_)) (fun f => Lp.ext ?_), he⟩
  · filter_upwards [he f, he' (e f)] with y h3 h4
    rw [h3] at h4
    exact (B y).injective (smul_right_injective _ (h1 y).ne' h4.symm)
  · filter_upwards [he (e' f), he' f] with y h3 h4
    rw [h3, h4]
    rfl

end

/-- **Square integrable forms** without the points are square integrable with the points. -/
theorem exists_formLp :
    ∃ e : Lp (ImaginaryForm 4) 2 T'.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ∀ f, ∀ᵐ y ∂T'.volume,
        toForm (f y) = formMap (p.matrix y) (p.turn y).symm (toForm (e f (j y))) := by
  obtain ⟨C, hC⟩ := p.exists_factor_le
  obtain ⟨e, he⟩ := p.exists_lpMap (p.aestronglyMeasurable_turnForm
    (fun y => (Matrix.mem_specialOrthogonalGroup_iff.1 (p.smul_matrix_mem y)).1)
      p.aestronglyMeasurable_formMap.1) p.continuous_factor.measurable p.factor_pos
        (C := C.toNNReal) fun y => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right ((hC y).trans (Real.le_coe_toNNReal C))
            (p.factor_pos y).le
  refine ⟨e, fun f => (he f).mono fun y hy => ?_⟩
  rw [hy, map_smul, toForm_turnForm]
  ext i : 1
  simp only [PiLp.smul_apply, InstantonKnot.formMap_apply, Finset.smul_sum, smul_smul,
    Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (p.factor_pos y).ne']

/-- **Square integrable values correspond.** -/
theorem exists_valueLp :
    ∃ e : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume,
      ∀ f, ∀ᵐ y ∂T'.volume, toForm (e f y) = p.value y (toForm (f (j y))) := by
  obtain ⟨e, he⟩ := p.exists_lpEquiv (p.aestronglyMeasurable_turnForm
    (fun y => (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).2
      (InstantonKnot.valueTurn_mul_transpose (p.smul_matrix_mem y)))
        p.aestronglyMeasurable_formMap.2)
  refine ⟨e, fun f => (he f).mono fun y hy => ?_⟩
  rw [hy, map_smul, toForm_turnForm]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
