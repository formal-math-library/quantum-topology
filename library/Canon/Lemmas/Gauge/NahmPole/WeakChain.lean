/-
Weak gradients on open sets of the coordinate space under changes of coordinates.
-/
import Canon.Lemmas.Gauge.NahmPole.Covariance.Divergence
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The chain rule for weak gradients

A weak gradient on an open set of the coordinate space is tested against smooth functions with
compact support there.  It obeys the chain rule under diffeomorphisms of open sets, because the
cofactors of their Jacobians have vanishing divergence, and the rule of Leibniz under smooth
families of linear maps of the values.

## Main definitions

* `KapustinWitten.IsWeakGradientOn`: the weak gradient of a function on an open set.

## Main results

* `KapustinWitten.IsWeakGradientOn.comp`: the chain rule.
* `KapustinWitten.IsWeakGradientOn.clm_apply`: the rule of Leibniz.
* `KapustinWitten.IsWeakGradientOn.ae_eq`: a weak gradient is determined almost everywhere.
-/

open Set MeasureTheory Filter Function
open scoped ContDiff Topology

noncomputable section

namespace KapustinWitten

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The functions `g μ` are the weak partial derivatives of `f` on the open set `O`. -/
def IsWeakGradientOn (O : Set Coord) (f : Coord → V) (g : Fin 4 → Coord → V) : Prop :=
  ∀ χ : Coord → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O → ∀ μ,
    ∫ z, fderiv ℝ χ z (Pi.single μ 1) • f z = -∫ z, χ z • g μ z

/-- A function smooth on an open set and zero there off a compact subset, extended by zero, is a
test function on the open set. -/
theorem exists_test_eq {O K : Set Coord} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {k : Coord → ℝ} (hk : ContDiffOn ℝ ∞ k O) (hk0 : ∀ q ∈ O, q ∉ K → k q = 0) :
    ∃ χ : Coord → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧ EqOn χ k O := by
  have h0 : ∀ q ∉ K, O.indicator k q = 0 := fun q hq => by
    by_cases hqO : q ∈ O
    · rw [indicator_of_mem hqO, hk0 q hqO hq]
    · exact indicator_of_notMem hqO _
  have hsupp : tsupport (O.indicator k) ⊆ K :=
    closure_minimal (fun q hq => by_contra fun hqK => hq (h0 q hqK)) hK.isClosed
  refine ⟨O.indicator k, contDiff_iff_contDiffAt.2 fun q => ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hKO,
    fun q hq => indicator_of_mem hq k⟩
  by_cases hq : q ∈ O
  · exact ((hk q hq).contDiffAt (hO.mem_nhds hq)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hq) fun r hr => indicator_of_mem hr k)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hqK => hq (hKO hqK)) h0)

/-- A test function times a locally integrable one is integrable. -/
theorem integrable_test_smul {O : Set Coord} {χ : Coord → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) {f : Coord → V}
    (hf : LocallyIntegrableOn f O) : Integrable fun z => χ z • f z := by
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1
    ((hf.integrableOn_compact_subset hs hc).continuousOn_smul hχ.continuousOn hc)
  by_contra hzK
  exact hz (by simp [image_eq_zero_of_notMem_tsupport hzK])

/-- A continuous family of linear maps applied to a locally integrable function gives a locally
integrable one. -/
theorem locallyIntegrableOn_clm_apply [FiniteDimensional ℝ V] {O : Set Coord} (hO : IsOpen O)
    {M : Coord → V →L[ℝ] V'} (hM : ContinuousOn M O) {u : Coord → V}
    (hu : LocallyIntegrableOn u O) : LocallyIntegrableOn (fun z => M z (u z)) O := by
  have hb : ∀ z, M z (u z) = ∑ k, (Module.finBasis ℝ V).coord k (u z) •
      M z (Module.finBasis ℝ V k) := fun z => by
    conv_lhs => rw [← (Module.finBasis ℝ V).sum_repr (u z), map_sum]
    simp
  simp only [hb]
  refine (locallyIntegrableOn_iff hO.isLocallyClosed).2 fun K hK hKc =>
    integrable_finsetSum _ fun k _ => ?_
  exact IntegrableOn.smul_continuousOn
    (((Module.finBasis ℝ V).coord k).toContinuousLinearMap.integrable_comp
      (hu.integrableOn_compact_subset hK hKc))
    ((hM.clm_apply continuousOn_const).mono hK) hKc

/-- The determinant of the derivative is that of the Jacobian. -/
theorem det_fderiv_eq (Φ : Coord → Coord) (z : Coord) :
    (fderiv ℝ Φ z).det = (jacobianOf Φ z).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
  congr 1

/-- A diffeomorphism of open sets. -/
structure IsDiffeoOn (Φ Ψ : Coord → Coord) (O O' : Set Coord) : Prop where
  /-- The source is open. -/
  isOpen_source : IsOpen O
  /-- The target is open. -/
  isOpen_target : IsOpen O'
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ Φ O
  /-- The inverse is smooth. -/
  contDiffOn_inv : ContDiffOn ℝ ∞ Ψ O'
  /-- The map goes to the target. -/
  mapsTo : MapsTo Φ O O'
  /-- The inverse goes to the source. -/
  mapsTo_inv : MapsTo Ψ O' O
  /-- The inverse is a left inverse. -/
  left_inv : LeftInvOn Ψ Φ O
  /-- The inverse is a right inverse. -/
  right_inv : LeftInvOn Φ Ψ O'
  /-- The map preserves the orientation. -/
  det_pos : ∀ z ∈ O, 0 < (jacobianOf Φ z).det

namespace IsDiffeoOn

variable {Φ Ψ : Coord → Coord} {O O' : Set Coord} (h : IsDiffeoOn Φ Ψ O O')
include h

theorem hasFDerivWithinAt {z : Coord} (hz : z ∈ O) (s : Set Coord) :
    HasFDerivWithinAt Φ (fderiv ℝ Φ z) s z :=
  ((h.contDiffOn.contDiffAt (h.isOpen_source.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.hasFDerivWithinAt

theorem image_eq : Φ '' O = O' :=
  Subset.antisymm h.mapsTo.image_subset fun w hw => ⟨Ψ w, h.mapsTo_inv hw, h.right_inv hw⟩

/-- The Jacobians of the map and its inverse are inverse to each other. -/
theorem jacobianOf_mul {z : Coord} (hz : z ∈ O) :
    jacobianOf Φ z * jacobianOf Ψ (Φ z) = 1 := by
  have hd : DifferentiableAt ℝ Φ z :=
    (h.contDiffOn.contDiffAt (h.isOpen_source.mem_nhds hz)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ Ψ (Φ z) :=
    (h.contDiffOn_inv.contDiffAt (h.isOpen_target.mem_nhds (h.mapsTo hz))).differentiableAt
      (by simp)
  have he : fderiv ℝ (fun w => Ψ (Φ w)) z = ContinuousLinearMap.id ℝ Coord := by
    rw [(eventuallyEq_of_mem (h.isOpen_source.mem_nhds hz) h.left_inv : _ =ᶠ[𝓝 z] id).fderiv_eq]
    exact fderiv_id
  rw [fderiv_fun_comp z hd' hd] at he
  ext μ a
  have hμ := congrFun (congrArg (fun L : Coord →L[ℝ] Coord => L (Pi.single μ 1)) he) a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hμ
  rw [pi_eq_sum_univ' (fderiv ℝ Φ z (Pi.single μ 1)), map_sum, Finset.sum_apply] at hμ
  simpa [Matrix.mul_apply, jacobianOf, Matrix.one_apply, Pi.single_apply, eq_comm] using hμ

theorem det_pos_inv {z : Coord} (hz : z ∈ O) : 0 < (jacobianOf Ψ (Φ z)).det := by
  have he := congrArg Matrix.det (h.jacobianOf_mul hz)
  rw [Matrix.det_mul, Matrix.det_one] at he
  nlinarith [h.det_pos z hz]

/-- Change of variables. -/
theorem setIntegral_comp (k : Coord → V) :
    ∫ w in O', k w = ∫ z in O, (jacobianOf Φ z).det • k (Φ z) := by
  rw [← h.image_eq, integral_image_eq_integral_abs_det_fderiv_smul volume
    h.isOpen_source.measurableSet (fun z hz => h.hasFDerivWithinAt hz O) h.left_inv.injOn k]
  refine setIntegral_congr_fun h.isOpen_source.measurableSet fun z hz => ?_
  simp only [det_fderiv_eq, abs_of_pos (h.det_pos z hz)]

/-- A locally integrable function composed with the map is locally integrable. -/
theorem locallyIntegrableOn_comp {f : Coord → V} (hf : LocallyIntegrableOn f O') :
    LocallyIntegrableOn (fun z => f (Φ z)) O := by
  rw [locallyIntegrableOn_iff h.isOpen_source.isLocallyClosed]
  intro K hKO hK
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet
    (fun z hz => h.hasFDerivWithinAt (hKO hz) K) (h.left_inv.injOn.mono hKO) f).1
    (hf.integrableOn_compact_subset ((h.mapsTo.mono_left hKO).image_subset)
      (hK.image_of_continuousOn (h.contDiffOn.continuousOn.mono hKO)))
  have hc : ContinuousOn (fun z => |(fderiv ℝ Φ z).det|⁻¹) K := by
    refine ContinuousOn.inv₀ (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen_source (by simp)).mono hKO)).abs
      fun z hz => ?_
    rw [det_fderiv_eq]
    exact abs_ne_zero.2 (h.det_pos z (hKO hz)).ne'
  refine (hi.continuousOn_smul hc hK).congr_fun (fun z hz => ?_) hK.measurableSet
  simp only [smul_smul]
  rw [inv_mul_cancel₀ (by rw [det_fderiv_eq]; exact abs_ne_zero.2 (h.det_pos z (hKO hz)).ne'),
    one_smul]

end IsDiffeoOn

namespace IsWeakGradientOn

variable {O O' : Set Coord} {f : Coord → V} {g : Fin 4 → Coord → V}

theorem mono {U : Set Coord} (hg : IsWeakGradientOn O f g) (hU : U ⊆ O) :
    IsWeakGradientOn U f g := fun χ h1 h2 h3 => hg χ h1 h2 (h3.trans hU)

/-- A weak gradient only depends on the classes almost everywhere on the open set. -/
theorem congr_ae (hg : IsWeakGradientOn O f g) {f' : Coord → V}
    {g' : Fin 4 → Coord → V} (hf : ∀ᵐ z, z ∈ O → f z = f' z)
    (hg' : ∀ μ, ∀ᵐ z, z ∈ O → g μ z = g' μ z) : IsWeakGradientOn O f' g' := by
  intro χ h1 h2 h3 μ
  have e1 : ∫ z, fderiv ℝ χ z (Pi.single μ 1) • f' z = ∫ z, fderiv ℝ χ z (Pi.single μ 1) • f z :=
    integral_congr_ae (hf.mono fun z hz => by
      by_cases hs : z ∈ tsupport χ
      · simp only [hz (h3 hs)]
      · simp [fderiv_of_notMem_tsupport ℝ hs])
  have e2 : ∫ z, χ z • g' μ z = ∫ z, χ z • g μ z :=
    integral_congr_ae ((hg' μ).mono fun z hz => by
      by_cases hs : z ∈ tsupport χ
      · simp only [hz (h3 hs)]
      · simp [image_eq_zero_of_notMem_tsupport hs])
  rw [e1, e2, hg χ h1 h2 h3 μ]

/-- A weak gradient is determined almost everywhere on the open set. -/
theorem ae_eq [FiniteDimensional ℝ V] (hO : IsOpen O) (hg : IsWeakGradientOn O f g)
    {g' : Fin 4 → Coord → V} (hg' : IsWeakGradientOn O f g')
    (hgi : ∀ μ, LocallyIntegrableOn (g μ) O) (hgi' : ∀ μ, LocallyIntegrableOn (g' μ) O)
    (μ : Fin 4) : ∀ᵐ z, z ∈ O → g μ z = g' μ z := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have h0 := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hgi μ).sub (hgi' μ))
    fun χ h1 h2 h3 => by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_test_smul h1.continuous h2 h3 (hgi μ))
        (integrable_test_smul h1.continuous h2 h3 (hgi' μ)), sub_eq_zero,
        ← neg_inj, ← hg χ h1 h2 h3 μ, hg' χ h1 h2 h3 μ]
  filter_upwards [h0] with z hz hzO
  exact sub_eq_zero.1 (hz hzO)

/-- **The chain rule for weak gradients.** -/
theorem comp {Φ Ψ : Coord → Coord} (h : IsDiffeoOn Φ Ψ O O') (hg : IsWeakGradientOn O' f g)
    (hfi : LocallyIntegrableOn f O') (hgi : ∀ m, LocallyIntegrableOn (g m) O') :
    IsWeakGradientOn O (fun z => f (Φ z))
      fun μ z => ∑ m, jacobianOf Φ z μ m • g m (Φ z) := by
  intro χ hχ hχc hχO μ
  set J' := jacobianOf Ψ
  have hJ' : ∀ a b, ContDiffOn ℝ ∞ (fun w => J' w a b) O' := fun a b =>
    contDiffOn_pi.1 ((h.contDiffOn_inv.fderiv_of_isOpen h.isOpen_target le_rfl).clm_apply
      contDiffOn_const) b
  set k : Fin 4 → Coord → ℝ := fun m w => χ (Ψ w) * (J' w).adjugate μ m
  have hk : ∀ m, ContDiffOn ℝ ∞ (k m) O' := fun m => by
    refine (hχ.comp_contDiffOn h.contDiffOn_inv).mul ?_
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_det fun a b => ?_
    by_cases hm : a = m
    · subst hm; simpa using contDiffOn_const
    · simpa [Matrix.updateRow_ne hm] using hJ' a b
  have hK : IsCompact (Φ '' tsupport χ) :=
    hχc.image_of_continuousOn (h.contDiffOn.continuousOn.mono hχO)
  have hk0 : ∀ m, ∀ w ∈ O', w ∉ Φ '' tsupport χ → k m w = 0 := fun m w hw hwK => by
    have : χ (Ψ w) = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      hwK ⟨Ψ w, hs, h.right_inv hw⟩
    simp [k, this]
  choose ψ hψ hψc hψO hψe using fun m => exists_test_eq h.isOpen_target hK
    ((h.mapsTo.mono_left hχO).image_subset) (hk m) (hk0 m)
  have hdiv : ∀ z ∈ O, ∑ m, fderiv ℝ (ψ m) (Φ z) (Pi.single m 1) =
      (J' (Φ z)).det * fderiv ℝ χ z (Pi.single μ 1) := by
    intro z hz
    have hw := h.mapsTo hz
    have hΨ : ContDiffAt ℝ 2 Ψ (Φ z) :=
      (h.contDiffOn_inv.contDiffAt (h.isOpen_target.mem_nhds hw)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hd : DifferentiableAt ℝ Ψ (Φ z) := hΨ.differentiableAt (by norm_num)
    have hχd : DifferentiableAt ℝ χ (Ψ (Φ z)) := hχ.differentiable (by simp) _
    have hval : ∀ m, fderiv ℝ (ψ m) (Φ z) (Pi.single m 1) =
        χ z * fderiv ℝ (fun w => (J' w).adjugate μ m) (Φ z) (Pi.single m 1) +
          (J' (Φ z)).adjugate μ m * ∑ a, J' (Φ z) m a * fderiv ℝ χ z (Pi.single a 1) := fun m => by
      rw [((hψe m).eventuallyEq_of_mem (h.isOpen_target.mem_nhds hw)).fderiv_eq]
      simp only [k]
      rw [fderiv_fun_mul (hχd.fun_comp' _ hd)
        (differentiableAt_adjugate (differentiableAt_jacobianOf hΨ) μ m),
        fderiv_fun_comp _ hχd hd]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        h.left_inv hz]
      rw [pi_eq_sum_univ' (fderiv ℝ Ψ (Φ z) (Pi.single m 1)), map_sum]
      simp [J', jacobianOf]
    simp only [hval, Finset.sum_add_distrib]
    rw [← Finset.mul_sum,
      show ∑ m, fderiv ℝ (fun w => (J' w).adjugate μ m) (Φ z) (Pi.single m 1) = 0 from
        sum_fderiv_adjugate hΨ (h.det_pos_inv hz) μ, mul_zero, zero_add]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hdet : ∀ z ∈ O, (jacobianOf Φ z).det * (J' (Φ z)).det = 1 := fun z hz => by
    rw [← Matrix.det_mul, h.jacobianOf_mul hz, Matrix.det_one]
  have hz0 : ∀ {q : Coord → ℝ} {u : Coord → V} {s : Set Coord}, (∀ z ∉ s, q z = 0) →
      ∫ z in s, q z • u z = ∫ z, q z • u z := fun hq =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hq z hz]
  have hd0 : ∀ m, ∀ w ∉ O', fderiv ℝ (ψ m) w (Pi.single m 1) = 0 := fun m w hw => by
    simp [fderiv_of_notMem_tsupport ℝ fun hs => hw (hψO m hs)]
  have i1 : ∀ m, Integrable fun w => fderiv ℝ (ψ m) w (Pi.single m 1) • f w := fun m =>
    integrable_test_smul (((hψ m).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψc m).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (hψO m)) hfi
  have i2 : ∀ m, Integrable fun w => ψ m w • g m w := fun m =>
    integrable_test_smul (hψ m).continuous (hψc m) (hψO m) (hgi m)
  have hL : ∫ z, fderiv ℝ χ z (Pi.single μ 1) • f (Φ z) =
      ∫ w, ∑ m, fderiv ℝ (ψ m) w (Pi.single m 1) • f w := by
    simp only [← Finset.sum_smul]
    rw [← hz0 (s := O) fun z hz => by simp [fderiv_of_notMem_tsupport ℝ fun hs => hz (hχO hs)],
      ← hz0 (s := O') fun w hw => Finset.sum_eq_zero fun m _ => hd0 m w hw, h.setIntegral_comp]
    refine setIntegral_congr_fun h.isOpen_source.measurableSet fun z hz => ?_
    simp only [hdiv z hz, smul_smul, ← mul_assoc, hdet z hz, one_mul]
  have hR : ∫ z, χ z • ∑ m, jacobianOf Φ z μ m • g m (Φ z) = ∫ w, ∑ m, ψ m w • g m w := by
    rw [← hz0 (s := O) fun z hz => image_eq_zero_of_notMem_tsupport fun hs => hz (hχO hs),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O')
        (f := fun w => ∑ m, ψ m w • g m w) fun w hw =>
        Finset.sum_eq_zero fun m _ => by
          simp [image_eq_zero_of_notMem_tsupport fun hs => hw (hψO m hs)],
      h.setIntegral_comp]
    refine setIntegral_congr_fun h.isOpen_source.measurableSet fun z hz => ?_
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hJ : (J' (Φ z)).adjugate = (J' (Φ z)).det • jacobianOf Φ z := by
      rw [← Matrix.mul_one (J' (Φ z)).adjugate, ← mul_eq_one_comm.1 (h.jacobianOf_mul hz),
        ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [hψe m (h.mapsTo hz)]
    simp only [k, h.left_inv hz, hJ, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(χ z * jacobianOf Φ z μ m)) * hdet z hz
  rw [hL, hR, integral_finsetSum _ fun m _ => i1 m, integral_finsetSum _ fun m _ => i2 m,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => hg (ψ m) (hψ m) (hψc m) (hψO m) m

/-- **The rule of Leibniz for weak gradients.** -/
theorem clm_apply [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (hO : IsOpen O)
    {L : Coord → V →L[ℝ] V'} (hL : ContDiffOn ℝ ∞ L O) (hg : IsWeakGradientOn O f g)
    (hfi : LocallyIntegrableOn f O) (hgi : ∀ m, LocallyIntegrableOn (g m) O) :
    IsWeakGradientOn O (fun z => L z (f z))
      fun μ z => L z (g μ z) + fderiv ℝ L z (Pi.single μ 1) (f z) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : CompleteSpace V' := FiniteDimensional.complete ℝ V'
  intro χ hχ hχc hχO μ
  obtain ⟨n, b⟩ : Σ n, Module.Basis (Fin n) ℝ V := ⟨_, Module.finBasis ℝ V⟩
  set co : Fin n → V →L[ℝ] ℝ := fun k => (b.coord k).toContinuousLinearMap
  have hexp : ∀ (z : Coord) (M : V →L[ℝ] V') (p : V), M p = ∑ k, co k p • M (b k) := fun z M p => by
    conv_lhs => rw [← b.sum_repr p, map_sum]
    simp [co]
  set dL := fun z => fderiv ℝ L z (Pi.single μ 1)
  have hdL : ContDiffOn ℝ ∞ dL O := (hL.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
  have iA : ∀ {M : Coord → V →L[ℝ] V'} {q : Coord → ℝ} {u : Coord → V}, ContinuousOn M O →
      Continuous q → HasCompactSupport q → tsupport q ⊆ O → LocallyIntegrableOn u O →
      Integrable fun z => q z • M z (u z) := fun {M q u} hM hq hqc hqO hu => by
    refine Integrable.congr (integrable_finsetSum Finset.univ fun k _ => ?_)
      (Eventually.of_forall fun z => by
        show ∑ k, q z • (co k (u z) • M z (b k)) = q z • M z (u z)
        rw [← Finset.smul_sum, ← hexp z])
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport q) fun z hz => ?_).1 ?_
    · by_contra hzK
      exact hz (by simp [image_eq_zero_of_notMem_tsupport hzK])
    have h1 : IntegrableOn (fun z => co k (u z)) (tsupport q) :=
      (co k).integrable_comp (hu.integrableOn_compact_subset hqO hqc)
    have h2 := h1.smul_continuousOn
      ((hq.continuousOn.smul (((hM.mono hqO).clm_apply continuousOn_const (g := fun _ => b k))))) hqc
    exact h2.congr_fun (fun z _ => smul_comm _ _ _) (isClosed_tsupport q).measurableSet
  have hdχ : Continuous fun z => fderiv ℝ χ z (Pi.single μ 1) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have j0 := iA hL.continuousOn hdχ (hχc.fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _).trans hχO) hfi
  have j1 := iA hL.continuousOn hχ.continuous hχc hχO (hgi μ)
  have j2 := iA hdL.continuousOn hχ.continuous hχc hχO hfi
  simp only [smul_add]
  rw [integral_add j1 j2]
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  rw [map_neg, map_add, ← ℓ.integral_comp_comm j0, ← ℓ.integral_comp_comm j1,
    ← ℓ.integral_comp_comm j2]
  simp only [map_smul, smul_eq_mul]
  -- test the components of `f` against `χ · ℓ (L b k)`
  have hkey : ∀ k, ∫ z, (fderiv ℝ χ z (Pi.single μ 1) * ℓ (L z (b k)) +
      χ z * ℓ (dL z (b k))) * co k (f z) = -∫ z, χ z * ℓ (L z (b k)) * co k (g μ z) := by
    intro k
    have hc : ContDiffOn ℝ ∞ (fun z => χ z * ℓ (L z (b k))) O :=
      hχ.contDiffOn.mul (ℓ.contDiff.comp_contDiffOn (hL.clm_apply contDiffOn_const))
    obtain ⟨ψ, hψ, hψc, hψO, hψe⟩ := exists_test_eq hO hχc hχO hc fun z _ hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
    have hψz : ∀ z, ψ z = χ z * ℓ (L z (b k)) := fun z => by
      by_cases hz : z ∈ O
      · exact hψe hz
      · simp [image_eq_zero_of_notMem_tsupport fun hs => hz (hψO hs),
          image_eq_zero_of_notMem_tsupport fun hs => hz (hχO hs)]
    have hψd : ∀ z, fderiv ℝ ψ z (Pi.single μ 1) =
        fderiv ℝ χ z (Pi.single μ 1) * ℓ (L z (b k)) + χ z * ℓ (dL z (b k)) := fun z => by
      by_cases hz : z ∈ O
      · have hLd : DifferentiableAt ℝ L z :=
          (hL.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
        have h3 : DifferentiableAt ℝ (fun w => L w (b k)) z :=
          hLd.clm_apply (differentiableAt_const _)
        rw [(hψe.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq,
          fderiv_fun_mul (hχ.differentiable (by simp) z) (ℓ.differentiableAt.fun_comp' z h3),
          fderiv_fun_comp z ℓ.differentiableAt h3, ContinuousLinearMap.fderiv,
          fderiv_clm_apply hLd (differentiableAt_const _)]
        simp [dL]
        ring
      · simp [fderiv_of_notMem_tsupport ℝ fun hs => hz (hψO hs),
          fderiv_of_notMem_tsupport ℝ fun hs => hz (hχO hs),
          image_eq_zero_of_notMem_tsupport fun hs => hz (hχO hs)]
    have h := congrArg (co k) (hg ψ hψ hψc hψO μ)
    rw [map_neg, ← (co k).integral_comp_comm (integrable_test_smul
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hψc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hψO) hfi),
      ← (co k).integral_comp_comm (integrable_test_smul hψ.continuous hψc hψO (hgi μ))] at h
    simpa only [map_smul, smul_eq_mul, hψd, hψz] using h
  have hI : ∀ {M : Coord → V →L[ℝ] V'} {q : Coord → ℝ} {u : Coord → V} (k : Fin n),
      ContinuousOn M O → Continuous q → HasCompactSupport q → tsupport q ⊆ O →
      LocallyIntegrableOn u O → Integrable fun z => q z * ℓ (M z (b k)) * co k (u z) := by
    intro M q u k hM hq hqc hqO hu
    have h := ℓ.integrable_comp (iA (M := fun z => (co k).smulRight (M z (b k))) ?_ hq hqc hqO hu)
    · exact h.congr (Eventually.of_forall fun z => by simp; ring)
    · exact ((ContinuousLinearMap.smulRightL ℝ V V' (co k)).continuous.comp_continuousOn
        (hM.clm_apply continuousOn_const))
  have hsplit : ∀ (q : Coord → ℝ) (M : Coord → V →L[ℝ] V') (u : Coord → V) (z : Coord),
      q z * ℓ (M z (u z)) = ∑ k, q z * ℓ (M z (b k)) * co k (u z) := fun q M u z => by
    rw [hexp z (M z), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; ring
  simp only [hsplit (fun z => fderiv ℝ χ z (Pi.single μ 1)) L f, hsplit χ L (g μ), hsplit χ dL f]
  rw [integral_finsetSum _ fun k _ => hI k hL.continuousOn hdχ (hχc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hχO) hfi,
    integral_finsetSum _ fun k _ => hI k hL.continuousOn hχ.continuous hχc hχO (hgi μ),
    integral_finsetSum _ fun k _ => hI k hdL.continuousOn hχ.continuous hχc hχO hfi,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hkey k
  simp only [add_mul] at hk
  rw [integral_add (hI k hL.continuousOn hdχ (hχc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hχO) hfi)
    (hI k hdL.continuousOn hχ.continuous hχc hχO hfi)] at hk
  linarith

end IsWeakGradientOn

end KapustinWitten

end
