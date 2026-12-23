/-
Changes of coordinates and gauge between the charts of an atlas, on jets of weighted forms.
-/
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.Gauge.NahmPole.Covariance.Gauge
import Canon.Lemmas.Gauge.NahmPole.OrientedChange
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Canon.Lemmas.Gauge.NahmPole.WeakChain
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The rule of change for jets of weighted forms

On the part of the region of a chart over the core of another the change of coordinates is an
orientation preserving diffeomorphism.  The rule of change that is asked of the values of a
weighted form then determines that of its weak derivatives: almost everywhere the jets are moved
by the chain rule and the change of gauge.

## Main definitions

* `KapustinWitten.Atlas.changeJet`: a jet in the chart `d` moved to the chart `c`.

## Main results

* `KapustinWitten.Atlas.isDiffeoOn_change`: the changes are diffeomorphisms of the overlaps.
* `KapustinWitten.Atlas.unweight_ae_eq`: the rule of change for jets.
-/

open Set MeasureTheory Filter Module
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

variable (𝒰 : Atlas P o)

/-- The change of coordinates is smooth on the overlap. -/
theorem contDiffOn_change (c d : Fin 𝒰.size) :
    ContDiffOn ℝ ∞ (𝒰.change c d) (𝒰.overlap c d) :=
  (contDiffOn_coords_param (𝒰.isOrientedChart c).1 (𝒰.isOrientedChart d).1).mono
    fun _ hz => ⟨hz.1.1.1, 𝒰.mem_source_of_mem_core hz.2⟩

/-- The change carries an overlap into the reverse overlap. -/
theorem change_mem_overlap {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d) :
    𝒰.change c d z ∈ 𝒰.overlap d c := by
  refine ⟨𝒰.change_mem_region hz, ?_⟩
  rw [mem_preimage, 𝒰.param_change hz]
  exact hz.1.1.2

/-- The Jacobian of the change is `KapustinWitten.jacobianOf`. -/
theorem jacobianOf_change (c d : Fin 𝒰.size) (z : Coord) :
    jacobianOf (𝒰.change c d) z = 𝒰.jacobian c d z := rfl

/-- On an overlap the change of coordinates is an orientation preserving diffeomorphism. -/
theorem isDiffeoOn_change (c d : Fin 𝒰.size) :
    IsDiffeoOn (𝒰.change c d) (𝒰.change d c) (𝒰.overlap c d) (𝒰.overlap d c) where
  isOpen_source := 𝒰.isOpen_overlap c d
  isOpen_target := 𝒰.isOpen_overlap d c
  contDiffOn := 𝒰.contDiffOn_change c d
  contDiffOn_inv := 𝒰.contDiffOn_change d c
  mapsTo _ hz := 𝒰.change_mem_overlap hz
  mapsTo_inv _ hz := 𝒰.change_mem_overlap hz
  left_inv _ hz := 𝒰.change_change hz
  right_inv _ hz := 𝒰.change_change hz
  det_pos z hz := by
    have h := 𝒰.mem_source_of_mem_core hz.2
    exact (chartJacobian_eq_jacobianOf (𝒰.isOrientedChart c).1 hz.1.1.1 hz.1.2 h).symm ▸
      det_chartJacobian_pos (𝒰.isOrientedChart c) (𝒰.isOrientedChart d) hz.1.1.1 h

/-- The value of the transition `τ` from the trivialisation of `d` to that of `c` at the point
with coordinates `z` in the chart `c`. -/
def gauge (c d : Fin 𝒰.size) (z : Coord) : 𝔸 :=
  P.transition (𝒰.triv d) (𝒰.triv c) (param (𝒰.chart c) z)

/-- The conjugation `X ↦ τ⁻¹ X τ` as a linear map. -/
def conjMap (c d : Fin 𝒰.size) (z : Coord) : 𝔸 →ₗ[ℝ] 𝔸 :=
  (LinearMap.mulRight ℝ (𝒰.gauge c d z)).comp
    (LinearMap.mulLeft ℝ (P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z)))

/-- The form `θ = τ⁻¹ dτ` of the change of gauge. -/
def gaugeForm (c d : Fin 𝒰.size) (z : Coord) (μ : Fin 4) : 𝔸 :=
  P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z) *
    fderiv ℝ (𝒰.gauge c d) z (Pi.single μ 1)

/-- A jet at the point with coordinates `change c d z` in the chart `d` moved to the chart `c`. -/
def changeJet (c d : Fin 𝒰.size) (z : Coord) (j : OneJet 𝔸) : OneJet 𝔸 :=
  conjJet (𝒰.conjMap c d z) (𝒰.gaugeForm c d z)
    (pullJet (jacobianOf (𝒰.change c d) z) (hessianOf (𝒰.change c d) z) j)

theorem conjMap_apply (c d : Fin 𝒰.size) (z : Coord) (X : 𝔸) :
    𝒰.conjMap c d z X = 𝒰.carry c d z X := rfl

theorem gauge_mul_inverse {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d) :
    P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z) * 𝒰.gauge c d z = 1 ∧
      𝒰.gauge c d z * P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z) = 1 := by
  have hc := 𝒰.source_subset c (param_mem_source hz.1.1.1)
  have hd := 𝒰.source_subset d (𝒰.mem_source_of_mem_core hz.2)
  exact ⟨(P.transition_mul _ _ _ _ ⟨⟨hc, hd⟩, hc⟩).trans (P.transition_self _ _ hc),
    (P.transition_mul _ _ _ _ ⟨⟨hd, hc⟩, hd⟩).trans (P.transition_self _ _ hd)⟩

theorem conjMap_mul {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d) (X Y : 𝔸) :
    𝒰.conjMap c d z (X * Y) = 𝒰.conjMap c d z X * 𝒰.conjMap c d z Y := by
  simp only [conjMap, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    mul_assoc]
  rw [← mul_assoc (𝒰.gauge c d z), (𝒰.gauge_mul_inverse hz).2, one_mul]

/-- The transition is smooth on the overlap. -/
theorem contDiffOn_transition_overlap (c d : Fin 𝒰.size) :
    ContDiffOn ℝ ∞ (fun z => P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z))
        (𝒰.overlap c d) ∧
      ContDiffOn ℝ ∞ (𝒰.gauge c d) (𝒰.overlap c d) := by
  have hmap : MapsTo (param (𝒰.chart c)) (𝒰.overlap c d)
      (P.baseSet (𝒰.triv c) ∩ P.baseSet (𝒰.triv d)) := fun z hz =>
    ⟨𝒰.source_subset c (param_mem_source hz.1.1.1),
      𝒰.source_subset d (𝒰.mem_source_of_mem_core hz.2)⟩
  have hp := (contMDiffOn_param (𝒰.isOrientedChart c).1).mono
    fun z (hz : z ∈ 𝒰.overlap c d) => hz.1.1.1
  exact ⟨contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition _ _).comp hp hmap),
    contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition _ _).comp hp
      fun z hz => ⟨(hmap hz).2, (hmap hz).1⟩)⟩

variable {𝒰} {lam : ℝ} [FiniteDimensional ℝ 𝔸]

omit [FiniteDimensional ℝ 𝔸] in
/-- The value and the derivatives of `y^λ u` are locally integrable on the region. -/
theorem locallyIntegrableOn_unweight {c : Fin 𝒰.size} {j : Coord → OneJet 𝔸}
    (hj : MemLp j 2 (volume.restrict (𝒰.region c))) :
    LocallyIntegrableOn (fun z => (unweight lam (z 3) (j z)).1) (𝒰.region c) ∧
      ∀ μ, LocallyIntegrableOn (fun z => (unweight lam (z 3) (j z)).2 μ) (𝒰.region c) := by
  have hcont : ∀ p : ℝ, ∀ K ⊆ 𝒰.region c, ContinuousOn (fun z : Coord => z 3 ^ p) K :=
    fun p K hK => (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (hK hz).2.ne'
  have hint : ∀ (p : ℝ) {u : Coord → Fin 4 → 𝔸}, MemLp u 2 (volume.restrict (𝒰.region c)) →
      LocallyIntegrableOn (fun z => z 3 ^ p • u z) (𝒰.region c) := fun p u hu => by
    rw [locallyIntegrableOn_iff (𝒰.isOpen_region c).isLocallyClosed]
    intro K hK hKc
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    have h : IntegrableOn u K :=
      (hu.mono_measure (Measure.restrict_mono hK le_rfl)).integrable one_le_two
    exact h.continuousOn_smul (hcont p K hK) hKc
  refine ⟨hint lam ?_, fun μ => hint (lam - 1) ?_⟩
  · exact (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)).comp_memLp' hj
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))).comp_memLp' hj |>.add
      (((ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)).comp_memLp' hj).const_smul
        (if μ = 3 then lam else (0 : ℝ)))

/-- The derivatives recorded by a weighted form are its weak gradient on the region. -/
theorem IsWeightedForm.isWeakGradientOn {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsWeightedForm lam j) {c : Fin 𝒰.size}
    (hj : MemLp (j c) 2 (volume.restrict (𝒰.region c))) :
    IsWeakGradientOn (𝒰.region c) (fun z => (unweight lam (z 3) (j c z)).1)
      fun μ z => (unweight lam (z 3) (j c z)).2 μ := by
  intro χ hχ hc hs μ
  obtain ⟨hl, hl'⟩ := locallyIntegrableOn_unweight (lam := lam) hj
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  funext ν
  let pr : (Fin 4 → 𝔸) →L[ℝ] 𝔸 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν
  change pr (∫ z, fderiv ℝ χ z (Pi.single μ 1) • (unweight lam (z 3) (j c z)).1) =
    pr (-∫ z, χ z • (unweight lam (z 3) (j c z)).2 μ)
  rw [map_neg, ← pr.integral_comp_comm (integrable_test_smul
      ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hs) hl),
    ← pr.integral_comp_comm (integrable_test_smul hχ.continuous hc hs (hl' μ))]
  simp only [map_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒰.region c) fun z hz => by
      simp [fderiv_of_notMem_tsupport ℝ fun hm => hz (hs hm)],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒰.region c)
      (f := fun z => χ z • pr ((unweight lam (z 3) (j c z)).2 μ)) fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hs hm)]]
  exact h.2.1 c χ hχ hc hs μ ν

/-- **A weak gradient moved by the rule of change.**  Jets that record a weak gradient on one
overlap, moved by the chain rule and the change of gauge, record one on the other. -/
theorem isWeakGradientOn_changeJet {c d : Fin 𝒰.size} {u : Coord → OneJet 𝔸}
    (hu : IsWeakGradientOn (𝒰.overlap d c) (fun w => (u w).1) fun μ w => (u w).2 μ)
    (hi : LocallyIntegrableOn (fun w => (u w).1) (𝒰.overlap d c))
    (hi' : ∀ μ, LocallyIntegrableOn (fun w => (u w).2 μ) (𝒰.overlap d c)) :
    IsWeakGradientOn (𝒰.overlap c d) (fun z => (𝒰.changeJet c d z (u (𝒰.change c d z))).1)
        (fun μ z => (𝒰.changeJet c d z (u (𝒰.change c d z))).2 μ) ∧
      LocallyIntegrableOn (fun z => (𝒰.changeJet c d z (u (𝒰.change c d z))).1) (𝒰.overlap c d) ∧
      ∀ μ, LocallyIntegrableOn (fun z => (𝒰.changeJet c d z (u (𝒰.change c d z))).2 μ)
        (𝒰.overlap c d) := by
  set Φ := 𝒰.change c d
  set O := 𝒰.overlap c d
  set σ := fun z => P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z)
  have hO : IsOpen O := 𝒰.isOpen_overlap c d
  have hdiff := 𝒰.isDiffeoOn_change c d
  obtain ⟨hσ, hτ⟩ := 𝒰.contDiffOn_transition_overlap c d
  -- the linear map that moves values
  set L : Coord → (Fin 4 → 𝔸) →L[ℝ] Fin 4 → 𝔸 := fun z =>
    ContinuousLinearMap.pi fun μ => ∑ ν, jacobianOf Φ z μ ν •
      ((ContinuousLinearMap.mulLeftRight ℝ 𝔸 (σ z) (𝒰.gauge c d z)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν)) with hLdef
  have hLv : ∀ z p μ, L z p μ = ∑ ν, jacobianOf Φ z μ ν • (σ z * p ν * 𝒰.gauge c d z) := by
    intro z p μ
    simp [hLdef, ContinuousLinearMap.mulLeftRight_apply]
  have hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun z => jacobianOf Φ z μ ν) O := fun μ ν =>
    contDiffOn_pi.1 ((hdiff.contDiffOn.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const) ν
  have hL : ContDiffOn ℝ ∞ L O := by
    rw [contDiffOn_clm_apply]
    intro p
    rw [contDiffOn_pi]
    intro μ
    simp only [hLv]
    exact ContDiffOn.sum fun ν _ => (hJ μ ν).smul ((hσ.mul contDiffOn_const).mul hτ)
  have hfi := hdiff.locallyIntegrableOn_comp hi
  have hgi : ∀ μ, LocallyIntegrableOn (fun z => ∑ m, jacobianOf Φ z μ m • (u (Φ z)).2 m) O :=
    fun μ => (locallyIntegrableOn_iff hO.isLocallyClosed).2 fun K hK hKc =>
      integrable_finsetSum _ fun m _ => IntegrableOn.continuousOn_smul
        ((hdiff.locallyIntegrableOn_comp (hi' m)).integrableOn_compact_subset hK hKc)
        ((hJ μ m).continuousOn.mono hK) hKc
  have hL1 := (hu.comp hdiff hi hi').clm_apply hO hL hfi hgi
  have hLc : ∀ μ, LocallyIntegrableOn (fun z => L z (∑ m, jacobianOf Φ z μ m • (u (Φ z)).2 m) +
      fderiv ℝ L z (Pi.single μ 1) (u (Φ z)).1) O := fun μ =>
    (locallyIntegrableOn_clm_apply hO hL.continuousOn (hgi μ)).add
      (locallyIntegrableOn_clm_apply hO
        ((hL.fderiv_of_isOpen hO (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const) hfi)
  have hv : ∀ z, L z (u (Φ z)).1 = (𝒰.changeJet c d z (u (Φ z))).1 := fun z => by
    funext μ
    rw [hLv]
    simp [changeJet, conjJet, pullJet, pullOne, conjMap, σ, map_sum, Φ, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
  suffices hg : ∀ μ, ∀ z ∈ O, L z (∑ m, jacobianOf Φ z μ m • (u (Φ z)).2 m) +
      fderiv ℝ L z (Pi.single μ 1) (u (Φ z)).1 = (𝒰.changeJet c d z (u (Φ z))).2 μ by
    exact ⟨hL1.congr_ae (Eventually.of_forall fun z _ => hv z)
        fun μ => Eventually.of_forall (hg μ),
      (locallyIntegrableOn_clm_apply hO hL.continuousOn hfi).congr
        ((ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun z _ => hv z)),
      fun μ => (hLc μ).congr
        ((ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall (hg μ)))⟩
  intro μ z hzO
  funext ν
  -- the derivative of the moving map
  have hzn := hO.mem_nhds hzO
  have hσd : DifferentiableAt ℝ σ z := (hσ.contDiffAt hzn).differentiableAt (by simp)
  have hτd : DifferentiableAt ℝ (𝒰.gauge c d) z := (hτ.contDiffAt hzn).differentiableAt (by simp)
  have hLd : DifferentiableAt ℝ L z := (hL.contDiffAt hzn).differentiableAt (by simp)
  have hJd : ∀ a b, DifferentiableAt ℝ (fun z => jacobianOf Φ z a b) z := fun a b =>
    ((hJ a b).contDiffAt hzn).differentiableAt (by simp)
  have hσ' : fderiv ℝ σ z (Pi.single μ 1) =
      -(σ z * fderiv ℝ (𝒰.gauge c d) z (Pi.single μ 1) * σ z) := by
    have he : (fun w => σ w * 𝒰.gauge c d w) =ᶠ[𝓝 z] fun _ => (1 : 𝔸) :=
      eventually_of_mem hzn fun w hw => (𝒰.gauge_mul_inverse hw).1
    have h2 : fderiv ℝ (fun w => σ w * 𝒰.gauge c d w) z (Pi.single μ 1) = 0 := by
      rw [he.fderiv_eq]; simp
    rw [fderiv_fun_mul' hσd hτd] at h2
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at h2
    have h3 := congrArg (· * σ z) (eq_neg_of_add_eq_zero_right h2)
    have hts : 𝒰.gauge c d z * σ z = 1 := (𝒰.gauge_mul_inverse hzO).2
    simp only [mul_assoc, neg_mul, hts, mul_one] at h3
    rw [h3, ← mul_assoc]
  have hdL : ∀ p : Fin 4 → 𝔸, fderiv ℝ L z (Pi.single μ 1) p ν =
      ∑ l, (hessianOf Φ z μ ν l • (σ z * p l * 𝒰.gauge c d z) +
        jacobianOf Φ z ν l • (σ z * p l * 𝒰.gauge c d z * 𝒰.gaugeForm c d z μ -
          𝒰.gaugeForm c d z μ * (σ z * p l * 𝒰.gauge c d z))) := by
    intro p
    have h1 : fderiv ℝ L z (Pi.single μ 1) p ν =
        fderiv ℝ (fun w => L w p ν) z (Pi.single μ 1) := by
      have hd1 : DifferentiableAt ℝ (fun w => L w p) z := hLd.clm_apply (differentiableAt_const _)
      rw [show (fun w => L w p ν) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν) ∘ fun w => L w p from rfl,
        fderiv_comp z (ContinuousLinearMap.differentiableAt _) hd1, ContinuousLinearMap.fderiv,
        fderiv_clm_apply hLd (differentiableAt_const _)]
      simp
    rw [h1]
    simp only [hLv]
    have hm : ∀ l, DifferentiableAt ℝ (fun w => σ w * p l * 𝒰.gauge c d w) z := fun l =>
      (hσd.mul (differentiableAt_const _)).mul hτd
    rw [fderiv_fun_sum fun l _ => (hJd ν l).fun_smul (hm l), _root_.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_fun_smul (hJd ν l) (hm l),
      fderiv_fun_mul' (hσd.fun_mul (differentiableAt_const _)) hτd,
      fderiv_fun_mul' hσd (differentiableAt_const _)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.smulRight_apply, hessianOf, fderiv_fun_const,
      Pi.zero_apply, _root_.zero_apply, mul_zero, zero_add, hσ', gaugeForm]
    rw [show P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z) = σ z from rfl,
      ← mul_assoc (σ z * p l * 𝒰.gauge c d z), mul_assoc (σ z * p l) (𝒰.gauge c d z),
      (𝒰.gauge_mul_inverse hzO).2, mul_one, add_comm]
    congr 2
    simp only [neg_mul, mul_assoc, sub_eq_add_neg]
  simp only [Pi.add_apply, hdL, hLv, changeJet, conjJet, pullJet, pullTwo, pullOne, conjMap,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Finset.sum_apply,
    Pi.smul_apply, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (jacobianOf Φ z ν _)]
  abel

/-- **The rule of change for jets.**  Where the point lies over the core of the chart `d`, the
jet in the chart `c` is that in the chart `d` moved by the chain rule and the change of gauge. -/
theorem IsWeightedForm.unweight_ae_eq {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (hj : ∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c))) (h : 𝒰.IsWeightedForm lam j)
    (c d : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d →
      unweight lam (z 3) (j c z) =
        𝒰.changeJet c d z (unweight lam (𝒰.change c d z 3) (j d (𝒰.change c d z))) := by
  have hO : IsOpen (𝒰.overlap c d) := 𝒰.isOpen_overlap c d
  obtain ⟨-, hcl'⟩ := locallyIntegrableOn_unweight (lam := lam) (hj c)
  obtain ⟨hdl, hdl'⟩ := locallyIntegrableOn_unweight (lam := lam) (hj d)
  have hOc : 𝒰.overlap c d ⊆ 𝒰.region c := inter_subset_left
  have hOd : 𝒰.overlap d c ⊆ 𝒰.region d := inter_subset_left
  obtain ⟨hgd, -, hgdi⟩ := isWeakGradientOn_changeJet
    (u := fun w => unweight lam (w 3) (j d w)) ((h.isWeakGradientOn (hj d)).mono hOd)
    (hdl.mono_set hOd) fun μ => (hdl' μ).mono_set hOd
  -- the values agree
  have hval : ∀ᵐ z, z ∈ 𝒰.overlap c d → (unweight lam (z 3) (j c z)).1 =
      (𝒰.changeJet c d z (unweight lam (𝒰.change c d z 3) (j d (𝒰.change c d z)))).1 := by
    filter_upwards [(ae_restrict_iff' (𝒰.isOpen_region c).measurableSet).1 (h.2.2 c d)] with z hz hzO
    funext μ
    refine (hz hzO.1 hzO.2 μ).trans ?_
    simp [changeJet, conjJet, pullJet, pullOne, unweight, carry, Atlas.gauge, conjMap,
      jacobianOf_change, map_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hgc : IsWeakGradientOn (𝒰.overlap c d)
      (fun z => (𝒰.changeJet c d z (unweight lam (𝒰.change c d z 3) (j d (𝒰.change c d z)))).1)
      fun μ z => (unweight lam (z 3) (j c z)).2 μ :=
    ((h.isWeakGradientOn (hj c)).mono hOc).congr_ae hval fun _ => Eventually.of_forall fun _ _ => rfl
  have hder := fun μ => hgc.ae_eq hO hgd (fun ν => (hcl' ν).mono_set hOc) hgdi μ
  rw [ae_restrict_iff' (𝒰.isOpen_region c).measurableSet]
  filter_upwards [hval, eventually_all.2 hder] with z hz hz' hzc hzd
  exact Prod.ext (hz ⟨hzc, hzd⟩) (funext fun μ => hz' μ ⟨hzc, hzd⟩)

end Atlas

end KapustinWitten

end
