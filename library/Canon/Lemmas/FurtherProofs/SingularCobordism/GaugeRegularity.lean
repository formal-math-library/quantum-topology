/-
Gauge transformations between smooth connections over a cobordism of links are smooth.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.RadialDerivative
import Canon.Lemmas.InstantonFloer.SobolevSections.GaugeClasses
import Canon.Lemmas.FurtherProofs.SingularCobordism.Instantons
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevConnections

/-!
# Gauge transformations between smooth connections

A gauge transformation `g` of class `C¹` that carries the connection `A` to `A'` solves the equation
`dg = g A' - A g`.  So it is smooth if both connections are smooth.

## Main results

* `SingularInstanton.mem_sobolevGaugeOrbit_iff`: the gauge classes of smooth connections by gauge
  transformations of class `C¹` and by smooth ones are the same.
* `SingularInstanton.CobordismData.IsInstanton.mem_sobolevGaugeOrbit_iff`: so are those of the
  solutions over a cobordism of links.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric MeasureTheory Set

noncomputable section

namespace SingularInstanton

/-- Functions that are continuous over an open part of `ℝ × S³` and equal almost everywhere there
are equal. -/
theorem eq_of_ae_cylinderMeasure {F : Type*} [TopologicalSpace F] [T2Space F]
    {U : Set (ℝ × EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    {f g : ℝ × EuclideanSpace ℝ (Fin 4) → F} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ᵐ p ∂cylinderMeasure, p ∈ U → f p = g p) {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ U) (hp1 : ‖p.2‖ = 1) : f p = g p := by
  set j : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × EuclideanSpace ℝ (Fin 4) :=
    Prod.map id Subtype.val
  have hj : Continuous j := by fun_prop
  have hm : MeasurePreserving j ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) cylinderMeasure :=
    (MeasurePreserving.id _).prod ⟨measurable_subtype_coe, rfl⟩
  have hUj := hU.preimage hj
  exact Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hUj.measurableSet).2 (hm.quasiMeasurePreserving.ae h)) hUj
    (hf.comp hj.continuousOn fun _ h => h) (hg.comp hj.continuousOn fun _ h => h)
    (show (p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp1⟩) ∈ j ⁻¹' U from hp)

variable {V : ℝ → Set ℍ[ℝ]} (hV : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V p.1})
  (h1 : ∀ t, ∀ x ∈ V t, ‖x‖ = 1)
include hV h1

/-- The derivatives along the frame of a function of class `C¹` are continuous. -/
private theorem continuousOn_alongFrame {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hg : ContDiffOn ℝ 1 (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V p.1})
    (μ : Fin 4) : ContinuousOn (fun p : ℝ × ℍ[ℝ] => alongFrame μ g p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V p.1} := by
  set G := fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)
  set U := {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V p.1}
  have h2 : ContinuousOn (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) U :=
    continuousOn_fst.prodMk ((continuousOn_snd.norm.inv₀ fun p hp h0 => by
      simpa [norm_eq_zero.1 h0] using h1 _ _ hp).smul continuousOn_snd)
  have h3 : MapsTo (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) U U := fun p hp => by
    simpa [U, h1 _ _ hp] using hp
  have h4 : Continuous fun x : ℍ[ℝ] => frameVector μ x :=
    μ.cases continuous_const fun a => by
      change Continuous fun x : ℍ[ℝ] => ((0 : ℝ), x * imUnit a)
      fun_prop
  refine (((hg.continuousOn_fderiv_of_isOpen hV le_rfl).comp h2 h3).clm_apply
    (h4.comp_continuousOn (continuous_snd.comp_continuousOn h2))).congr fun p hp => ?_
  exact alongFrame_eq_fderiv (h1 _ _ hp)
    (((hg _ (h3 hp)).contDiffAt (hV.mem_nhds (h3 hp))).differentiableAt one_ne_zero) μ

/-- **Gauge classes of smooth connections.** Two smooth connections are carried to each other by a
gauge transformation of class `C¹` exactly if a smooth one does so. -/
theorem mem_sobolevGaugeOrbit_iff {A A' : PairPath}
    (hA : ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => formComponent A μ p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V p.1})
    (hA' : ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => formComponent A' μ p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V p.1}) :
    A' ∈ sobolevGaugeOrbit V A ↔ A' ∈ cobordismGaugeOrbit V A := by
  refine ⟨fun ⟨g, hg, hn, hae⟩ => ?_, fun h => cobordismGaugeOrbit_subset_sobolevGaugeOrbit V A h⟩
  have h2 {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖⁻¹ • p.2 ∈ V p.1) : p.2 ≠ 0 := fun h0 => by
    simpa [h0] using h1 _ _ hp
  have h0 {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖⁻¹ • p.2 ∈ V p.1) : g p.1 (‖p.2‖⁻¹ • p.2) ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [hn _ _ hp])
  have he (μ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) (hx : x ∈ V t) : formComponent A' μ t x =
      (g t x)⁻¹ * formComponent A μ t x * g t x + (g t x)⁻¹ * alongFrame μ g t x := by
    have hi := hg.continuousOn.inv₀ fun p hp => h0 hp
    have hr : ContinuousOn (fun p : ℝ × ℍ[ℝ] => (g p.1 (‖p.2‖⁻¹ • p.2))⁻¹ *
        formComponent A μ p.1 (‖p.2‖⁻¹ • p.2) * g p.1 (‖p.2‖⁻¹ • p.2) +
          (g p.1 (‖p.2‖⁻¹ • p.2))⁻¹ * alongFrame μ g p.1 (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ V p.1} :=
      ((hi.mul (hA μ).continuousOn).mul hg.continuousOn).add
        (hi.mul (continuousOn_alongFrame hV h1 hg μ))
    have hq : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, toQuaternion p.2) :=
      continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd)
    obtain ⟨y, hy, hy1⟩ : ∃ y, toQuaternion y = x ∧ ‖y‖ = 1 :=
      ⟨Quaternion.linearIsometryEquivTuple x,
        Quaternion.linearIsometryEquivTuple.symm_apply_apply x,
        (Quaternion.linearIsometryEquivTuple.norm_map x).trans (h1 t x hx)⟩
    have h3 := eq_of_ae_cylinderMeasure (hV.preimage hq)
      ((hA' μ).continuousOn.comp hq.continuousOn fun _ h => h)
      (hr.comp hq.continuousOn fun _ h => h) (by
      filter_upwards [hae, SobolevData.ae_norm_eq_one] with p hp hp1 hpV
      simp only [mem_preimage, mem_ofPred_eq, hp1, inv_one, one_smul, Function.comp_apply] at hpV ⊢
      exact valueAt_eq_transform_iff.1 (hp hpV) μ)
      (p := (t, y)) (by simpa [hy, h1 t x hx] using hx) hy1
    simpa [hy, h1 t x hx] using h3
  refine ⟨g, ?_, hn, fun t x hx => ⟨he 0 t x hx, fun a => he a.succ t x hx⟩⟩
  refine SmoothConvergence.contDiffOn_of_fderiv_eq hV (p := fun p => (dualForm p,
    (fun μ => formComponent A μ p.1 (‖p.2‖⁻¹ • p.2)), fun μ =>
      formComponent A' μ p.1 (‖p.2‖⁻¹ • p.2)))
    (Φ := fun q => ∑ μ, (q.2.1 μ).smulRight (q.1 * q.2.2.2 μ - q.2.2.1 μ * q.1)) ?_ ?_
    fun p hp => ?_
  · refine ContDiff.sum fun μ _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℍ[ℝ]) ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun q : ℍ[ℝ] × (Fin 4 → ℝ × ℍ[ℝ] →L[ℝ] ℝ) × (Fin 4 → ℍ[ℝ]) ×
        (Fin 4 → ℍ[ℝ]) => (q.2.1 μ, q.1 * q.2.2.2 μ - q.2.2.1 μ * q.1))
  · exact (contDiffOn_pi.2 fun μ => (contDiffOn_dualForm μ).mono fun p hp => h2 hp).prodMk
      ((contDiffOn_pi.2 hA).prodMk (contDiffOn_pi.2 hA'))
  · have h3 := hasFDerivAt_radial (h2 hp) (((hg p hp).contDiffAt
      (hV.mem_nhds hp)).differentiableAt one_ne_zero)
    refine h3.congr_fderiv (Finset.sum_congr rfl fun μ _ => congrArg _ ?_)
    dsimp only
    rw [he μ _ _ hp, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (h0 hp), one_mul,
      mul_inv_cancel_left₀ (h0 hp), add_sub_cancel_left]

omit hV h1

namespace CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {c : CobordismData S a₁ a₀}

variable (c) in
/-- The complement of the surface and the sheet is open. -/
theorem isOpen_complement : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} :=
  have h := FurtherProofs.Orbifold.isClosedEmbedding_cylinderPoint.continuous
  FurtherProofs.Orbifold.isOpen_sliceComplement (c.isSurface.isClosed.preimage h)
    (c.isSheet.1.preimage h)

/-- A solution between critical connections is smooth over the complement. -/
theorem IsInstanton.contDiffOn {β₁ β₀ : Form} {A : PairPath} (h : c.IsInstanton β₁ β₀ A)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => formComponent A μ p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} := by
  have h2 := FurtherProofs.Orbifold.isSmoothOver_between c.isOpen_complement hβ₁.1 hβ₀.1
    (B := reference c.model M₁ M₀ β₁ β₀) (A₀ := c.model) (c₁ := 0) (c₀ := 1)
    (fun t => by rw [reference, zero_sub]) (fun t ht => c.complement_of_nonpos ht.le)
    (fun t ht => c.complement_of_one_le ht.le) μ
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => formComponent (fun t => restrict (c.complement t)
      (A t - reference c.model M₁ M₀ β₁ β₀ t)) μ p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} := μ.cases h.2.1.1.1 h.2.1.1.2.1
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => formComponent (fun t => restrict (c.complement t)
      (c.model t)) μ p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} :=
    μ.cases c.isSingularModelAlong.1.1 c.isSingularModelAlong.1.2.1
  refine ((h3.add h2).add h4).congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1) => ?_
  refine μ.cases ?_ fun k => ?_ <;>
  · refine Eq.trans ?_ (congrArg₂ (fun u v => u + _ + v) (indicator_of_mem hp _).symm
      (indicator_of_mem hp _).symm)
    exact (((congrArg (· + _) (sub_add_sub_cancel _ _ _)).trans (sub_add_cancel _ _))).symm

/-- **Gauge classes of solutions** between critical connections. -/
theorem IsInstanton.mem_sobolevGaugeOrbit_iff {β₁ β₀ β₁' β₀' : Form} {A A' : PairPath}
    (h : c.IsInstanton β₁ β₀ A) (h' : c.IsInstanton β₁' β₀' A')
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁' : β₁' ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀' : β₀' ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    A' ∈ sobolevGaugeOrbit c.complement A ↔ A' ∈ cobordismGaugeOrbit c.complement A :=
  SingularInstanton.mem_sobolevGaugeOrbit_iff c.isOpen_complement (fun _ _ hx => hx.1)
    (h.contDiffOn hβ₁ hβ₀) (h'.contDiffOn hβ₁' hβ₀')

end CobordismData

end SingularInstanton
