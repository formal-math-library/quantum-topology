/-
Gauge transformations act on one-forms of class `L²` and `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.GaugeAction

/-!
# The action of gauge transformations on one-forms

Gauge transformations act by conjugation on one-forms with imaginary values: by isometries on those
which are square integrable and, if they have bounded derivatives, by isomorphisms on those of class
`L²_1`.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.conjugateLp`: the action on forms of class `L²`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.conjugateJets`: the action on forms of class
  `L²_1`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Conjugate

variable {M : Type*} {u : M → ℍ[ℝ]} {x : M}

theorem norm_conjugate_apply (h : ‖u x‖ = 1) (a : ImaginaryForm 4) : ‖conjugate u x a‖ = ‖a‖ := by
  rw [← toForm.norm_map, toForm_conjugate, PropertyP.norm_twistForm_apply h, toForm.norm_map]

theorem conjugate_inv_conjugate (h : ∀ x, u x ≠ 0) (a : ImaginaryForm 4) :
    conjugate (fun y => (u y)⁻¹) x (conjugate u x a) = a :=
  toForm.injective <| by
    rw [toForm_conjugate, toForm_conjugate, PropertyP.twistForm_inv_twistForm h]

theorem conjugate_conjugate_inv (h : ∀ x, u x ≠ 0) (a : ImaginaryForm 4) :
    conjugate u x (conjugate (fun y => (u y)⁻¹) x a) = a :=
  toForm.injective <| by
    rw [toForm_conjugate, toForm_conjugate, PropertyP.twistForm_twistForm_inv h]

end Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {u : M → ℍ[ℝ]}

namespace QuaternionBundle

/-- Conjugation is a bounded field. -/
theorem memLp_top_conjugate (hu : u ∈ F.gaugeGroup) : MemLp (conjugate u) ∞ T.volume := by
  have h1 : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => imaginaryPart (n := 4) ∘L PropertyP.mapForm
      (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p.1 p.2) ∘L toForm.toContinuousLinearMap :=
    continuous_const.clm_comp ((PropertyP.isBoundedLinearMap_mapForm.continuous.comp
      (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.comp continuous_fst).clm_apply
        continuous_snd)).clm_comp continuous_const)
  have h2 := h1.comp_stronglyMeasurable
    (hu.1.stronglyMeasurable.prodMk (inv_mem_gaugeGroup hu).1.stronglyMeasurable)
  refine memLp_top_of_bound h2.aestronglyMeasurable 1 (ae_of_all _ fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_)
  exact (norm_conjugate_apply (hu.2 x) a).trans_le (one_mul _).ge

/-- The action of a gauge transformation on square-integrable one-forms. -/
def conjugateLp (g : F.gaugeGroup) :
    Lp (ImaginaryForm 4) 2 T.volume ≃ₗᵢ[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  LinearIsometryEquiv.ofSurjective
    ⟨(fieldMulL T.volume _ (memLp_top_conjugate g.2)).toLinearMap, fun f => by
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg _ (eLpNorm_congr_norm_ae ?_)
      filter_upwards [coeFn_fieldMulL (memLp_top_conjugate g.2) f] with x hx
      exact (congrArg norm hx).trans (norm_conjugate_apply (g.2.2 x) (f x))⟩ fun f =>
    ⟨fieldMulL T.volume _ (memLp_top_conjugate (inv_mem_gaugeGroup g.2)) f, Lp.ext <| by
      filter_upwards [coeFn_fieldMulL (memLp_top_conjugate g.2)
        (fieldMulL T.volume _ (memLp_top_conjugate (inv_mem_gaugeGroup g.2)) f),
        coeFn_fieldMulL (memLp_top_conjugate (inv_mem_gaugeGroup g.2)) f] with x h1 h2
      refine h1.trans ?_
      rw [h2]
      exact conjugate_conjugate_inv (ne_zero_of_mem_gaugeGroup g.2) _⟩

theorem coeFn_conjugateLp (g : F.gaugeGroup) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    conjugateLp g f =ᵐ[T.volume] fun x => conjugate g.1 x (f x) :=
  coeFn_fieldMulL (memLp_top_conjugate g.2) f

variable [BoundarylessManifold I M] [T2Space M]

private theorem exists_conjugateJets (g : F.boundedGaugeGroup) :
    ∃ Φ : F.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets,
      (∀ (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
        F.imaginaryForms.IsJet (Φ J).1 fun x => conjugate g.1.1 x (w x)) ∧
      (∀ (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
        F.imaginaryForms.IsJet (Φ.symm J).1 fun x => conjugate (g⁻¹).1.1 x (w x)) := by
  obtain ⟨C, hC⟩ := g.2
  obtain ⟨C', hC'⟩ := (g⁻¹).2
  have h0 := ne_zero_of_mem_gaugeGroup g.1.2
  obtain ⟨Φ, -, -, h1, h2, -⟩ := (isJetField_conjugate g.1.2 hC).exists_jetEquiv
    (isJetField_conjugate (g⁻¹).1.2 hC') (fun x p => conjugate_inv_conjugate h0 p)
    fun x p => conjugate_conjugate_inv h0 p
  exact ⟨Φ, h1, h2⟩

/-- The action of a gauge transformation on one-forms of class `L²_1`. -/
def conjugateJets (g : F.boundedGaugeGroup) : F.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets :=
  (exists_conjugateJets g).choose

theorem isJet_conjugateJets (g : F.boundedGaugeGroup) {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (h : F.imaginaryForms.IsJet J.1 w) :
    F.imaginaryForms.IsJet (conjugateJets g J).1 fun x => conjugate g.1.1 x (w x) :=
  (exists_conjugateJets g).choose_spec.1 J w h

theorem isJet_conjugateJets_symm (g : F.boundedGaugeGroup) {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (h : F.imaginaryForms.IsJet J.1 w) :
    F.imaginaryForms.IsJet ((conjugateJets g).symm J).1 fun x => conjugate (g⁻¹).1.1 x (w x) :=
  (exists_conjugateJets g).choose_spec.2 J w h

end QuaternionBundle

end FurtherProofs.InstantonKnot
