/-
Twisted functions of class `L²_1` on a manifold with two frames.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Near

/-!
# Square integrable functions for two measures which bound each other

* `FurtherProofs.PropertyP.eLpNorm_le_mul_of_le_smul`: Lebesgue norms for a measure which is at
  most a multiple of another one.
* `FurtherProofs.PropertyP.exists_lpMap`: a field of linear maps and a change of the measure as an
  operator.
* `FurtherProofs.PropertyP.exists_lpEquiv`: the square integrable functions for two measures which
  bound each other.
* `FurtherProofs.PropertyP.IsTwist.frameMatrix_smul`: the matrix of two invariant frames is
  invariant.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.PropertyP

section Measure

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {c : ℝ≥0}

/-- Lebesgue norms for a measure which is at most a multiple of another one. -/
theorem eLpNorm_le_mul_of_le_smul {W : Type*} [TopologicalSpace W] [ContinuousENorm W]
    (hν : ν ≤ (c : ℝ≥0∞) • μ) (hc : 1 ≤ c) {p : ℝ≥0∞} (hp : 1 ≤ p) (g : X → W) :
    eLpNorm g p ν ≤ c * eLpNorm g p μ := by
  have hc' : (1 : ℝ≥0∞) ≤ c := by exact_mod_cast hc
  refine (eLpNorm_mono_measure g hν).trans ?_
  rw [eLpNorm_smul_measure_of_ne_zero (zero_lt_one.trans_le hc').ne', smul_eq_mul]
  refine mul_le_mul_left ((ENNReal.rpow_le_rpow_of_exponent_le hc' ?_).trans_eq
    (ENNReal.rpow_one _)) _
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, one_div]
  exact ENNReal.inv_le_one.2 hp

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **A field of linear maps and a change of the measure** as an operator. -/
theorem exists_lpMap (hν : ν ≤ (c : ℝ≥0∞) • μ) (hc : 1 ≤ c) {B : X → V →L[ℝ] W}
    (hB : AEStronglyMeasurable B ν) {b : ℝ≥0} (hb : ∀ x, ‖B x‖ ≤ b) :
    ∃ T : Lp V 2 μ →L[ℝ] Lp W 2 ν, (∀ F, ‖T F‖ ≤ b * c * ‖F‖) ∧
      ∀ F, T F =ᵐ[ν] fun x => B x (F x) := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hν
  have hle : ∀ F : Lp V 2 μ, eLpNorm (fun x => B x (F x)) 2 ν ≤ b * c * eLpNorm F 2 μ :=
    fun F => by
      have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (f := fun x => B x (F x)) (g := F)
        (μ := ν) (c := b) (ae_of_all _ fun x => (B x).le_of_opNorm_le (hb x) _) 2
      rw [ENNReal.smul_def, smul_eq_mul] at h1
      refine h1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_right (eLpNorm_le_mul_of_le_smul hν hc one_le_two _) _
  have hmem : ∀ F : Lp V 2 μ, MemLp (fun x => B x (F x)) 2 ν := fun F =>
    ⟨isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hB.prodMk ((Lp.aestronglyMeasurable F).mono_ac hac)),
      (hle F).trans_lt (by finiteness [Lp.eLpNorm_lt_top F])⟩
  have hnorm : ∀ F : Lp V 2 μ, ‖(hmem F).toLp‖ ≤ b * c * ‖F‖ := fun F => by
    have h1 := ENNReal.toReal_mono (by finiteness [Lp.eLpNorm_lt_top F]) (hle F)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ← Lp.norm_toLp _ (hmem F), ← Lp.norm_def] at h1
  refine ⟨LinearMap.mkContinuous
    { toFun := fun F => (hmem F).toLp
      map_add' := fun F F' => Lp.ext ?_
      map_smul' := fun r F => Lp.ext ?_ } (b * c) hnorm, hnorm, fun F => (hmem F).coeFn_toLp⟩
  · filter_upwards [(hmem (F + F')).coeFn_toLp, (hmem F).coeFn_toLp, (hmem F').coeFn_toLp,
      Lp.coeFn_add (hmem F).toLp (hmem F').toLp, hac.ae_le (Lp.coeFn_add F F')]
      with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add]
  · filter_upwards [(hmem (r • F)).coeFn_toLp, (hmem F).coeFn_toLp,
      Lp.coeFn_smul r (hmem F).toLp, hac.ae_le (Lp.coeFn_smul r F)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul]

/-- **The square integrable functions** for two measures which bound each other. -/
theorem exists_lpEquiv {c' : ℝ≥0} (hν : ν ≤ (c : ℝ≥0∞) • μ) (hc : 1 ≤ c)
    (hμ : μ ≤ (c' : ℝ≥0∞) • ν) (hc' : 1 ≤ c') :
    ∃ ι : Lp W 2 μ ≃L[ℝ] Lp W 2 ν, ∀ f, ι f =ᵐ[ν] f := by
  obtain ⟨p, -, hp⟩ := exists_lpMap hν hc (B := fun _ => ContinuousLinearMap.id ℝ W)
    aestronglyMeasurable_const (b := 1) fun _ => ContinuousLinearMap.norm_id_le
  obtain ⟨q, -, hq⟩ := exists_lpMap hμ hc' (B := fun _ => ContinuousLinearMap.id ℝ W)
    aestronglyMeasurable_const (b := 1) fun _ => ContinuousLinearMap.norm_id_le
  exact ⟨.equivOfInverse p q
    (fun f => Lp.ext ((hq (p f)).trans
      ((Measure.absolutelyContinuous_of_le_smul hμ).ae_le (hp f))))
    fun f => Lp.ext ((hp (q f)).trans
      ((Measure.absolutelyContinuous_of_le_smul hν).ae_le (hq f))), hp⟩

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ}

/-- The matrix of two invariant frames is invariant. -/
theorem IsTwist.frameMatrix_smul {ι : Type*} [Fintype ι] {e f : ι → (x : M) → TangentSpace I x}
    (ht : IsTwist e q) (ht' : IsTwist f q) (he : IsLocalFrameOn I E ∞ e univ) (g : G) (x : M) :
    frameMatrix he f (g • x) = frameMatrix he f x := by
  refine frameMatrix_eq he fun i => ?_
  rw [← ht'.mfderiv_smul g i x, ← sum_frameMatrix_smul he f i x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ht.mfderiv_smul g j x]

end FurtherProofs.PropertyP
