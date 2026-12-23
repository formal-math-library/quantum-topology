/-
Linearised equations of anti-self-duality at connections which a weak gauge transformation carries
to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.GaugedDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ConjugatedJets
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Intertwining

/-!
# The linearised equation and weak gauge transformations

Let a weak gauge transformation `u` carry the connection `A + J` to `A + J'`, for a smooth
connection `A` and forms `J` and `J'` of class `L²_1`.  Then `a ↦ u a u⁻¹` carries the linearised
equation of anti-self-duality with gauge fixing at `A + J'` to that at `A + J`.  For the
perturbation this follows from its equivariance by differentiation.

## Main results

* `FurtherProofs.Orbifold.Perturbation.ae_jetDeriv`: the derivative of the perturbation.
* `FurtherProofs.Orbifold.Perturbation.ae_gaugedDeriv`: **the linearised equations.**
-/

open scoped Quaternion ENNReal NNReal Topology
open Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm conjugate imaginaryBracket imaginaryPart re_toForm
  toForm toForm_conjugate toForm_imaginaryBracket)
open FurtherProofs.PropertyP (FormSpace twistForm twistForm_apply)

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {u : M → ℍ[ℝ]} {C : ℝ≥0} [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The terms at two connections which a weak gauge transformation carries to each other. -/
private theorem ae_toFun_add_jetMap {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) {J J' : F.imaginaryForms.jets}
    (hu : F.IsWeakGauge (A + fun x => toForm (F.imaginaryForms.jetValue J x))
      (A + fun x => toForm (F.imaginaryForms.jetValue J' x)) u) : ∀ᵐ x ∂T.volume,
    P.toFun A x + toForm (P.jetMap hA hC J x) =
      twistForm u x (P.toFun A x + toForm (P.jetMap hA hC J' x)) := by
  obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1
    (MetricBundle.denseRange_smoothJet (F := F.imaginaryForms) J')
  choose w hw using hK
  have hJ (n : ℕ) : F.imaginaryForms.IsJet (K n).1 (w n).1 :=
    hw n ▸ MetricBundle.isJet_smoothJet (w n)
  have hB (n : ℕ) : F.IsConnection (A + fun x => toForm ((w n).1 x)) :=
    hA.add (QuaternionBundle.isConnection_toForm (hJ n).isSmooth)
  have hm (g : Lp (ImaginaryForm 4) 2 T.volume) : MemLp (fun x => toForm (g x)) 2 T.volume :=
    (toForm (n := 4)).toContinuousLinearMap.comp_memLp' (Lp.memLp g)
  have h1 (n : ℕ) : (fun x => toForm (F.imaginaryForms.jetValue (K n) x)) =ᵐ[T.volume]
      fun x => toForm ((w n).1 x) := (hJ n).fst_ae_eq.mono fun x hx => congrArg toForm hx
  have h2 (n : ℕ) : F.IsWeakTransform (A + fun x => toForm (F.imaginaryForms.jetValue J x))
      (A + fun x => toForm ((w n).1 x))
      (fun x => toForm (F.imaginaryForms.jetValue J' x) - toForm ((w n).1 x)) u := by
    refine ⟨(hm _).sub ((hm _).ae_eq (h1 n)), fun x i => by simp, ?_⟩
    have h3 : (fun x => (A + fun x => toForm ((w n).1 x)) x +
        (toForm (F.imaginaryForms.jetValue J' x) - toForm ((w n).1 x))) =
          A + fun x => toForm (F.imaginaryForms.jetValue J' x) := funext fun x => by simp
    rwa [h3]
  set Q : M → FormSpace := P.toFun A + fun x => toForm (P.jetMap hA hC J x)
  have h3 (n : ℕ) :=
    (isTerm_jetMap (P := P) hA hC J).eLpNorm_sub_le P.intertwinesUpTo hχ (hB n) (h2 n)
  set X : M → FormSpace := fun x => WithLp.toLp 2 fun i => star (u x) * Q x i * u x
  set Y : M → FormSpace := fun x => P.toFun A x + toForm (P.jetMap hA hC J' x)
  have hum := hu.aestronglyMeasurable
  have hPm {B : M → FormSpace} (hB : F.IsConnection B) :
      AEStronglyMeasurable (P.toFun B) T.volume :=
    (P.isSmooth hB).stronglyMeasurable.aestronglyMeasurable
  have hX : AEStronglyMeasurable X T.volume := PropertyP.aestronglyMeasurable_form fun i =>
    ((PropertyP.conjugation.continuous.comp_aestronglyMeasurable hum).mul
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable ((hPm hA).add (hm _).1))).mul hum
  have hY : AEStronglyMeasurable Y T.volume := (hPm hA).add (hm _).1
  have hn (g : Lp (ImaginaryForm 4) 2 T.volume) :
      eLpNorm (fun x => toForm (g x)) 2 T.volume = ‖g‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map _)
  have h4 (n : ℕ) : eLpNorm (X - Y) 2 T.volume ≤ P.majorant.bound *
      ‖F.imaginaryForms.jetValue J' - F.imaginaryForms.jetValue (K n)‖ₑ +
        ‖P.jetMap hA hC (K n) - P.jetMap hA hC J'‖ₑ := by
    rw [← sub_add_sub_cancel X (P.toFun (A + fun x => toForm ((w n).1 x))) Y]
    refine (eLpNorm_add_le (hX.sub (hPm (hB n))) ((hPm (hB n)).sub hY) one_le_two).trans
      (add_le_add ((h3 n).trans (mul_le_mul' le_rfl ?_)) ?_)
    · rw [← hn]
      refine (eLpNorm_congr_ae ?_).le
      filter_upwards [Lp.coeFn_sub (F.imaginaryForms.jetValue J') (F.imaginaryForms.jetValue (K n)),
        h1 n] with x h5 h6
      rw [h5, Pi.sub_apply, map_sub, ← h6]
    · rw [← hn]
      refine (eLpNorm_congr_ae ?_).le
      filter_upwards [Lp.coeFn_sub (P.jetMap hA hC (K n)) (P.jetMap hA hC J'),
        toForm_jetMap (P := P) hA hC (hJ n)] with x h5 h6
      exact (sub_add_eq_sub_sub _ _ _).trans ((congrArg (· - _) h6.symm).trans
        ((map_sub toForm _ _).symm.trans (congrArg toForm h5.symm)))
  have h5 : eLpNorm (X - Y) 2 T.volume = 0 := by
    have h6 := ((F.imaginaryForms.jetValue.continuous.tendsto J').comp hlim).const_sub
      (F.imaginaryForms.jetValue J')
    have h7 := (((hasFDerivAt_jetMap (P := P) hA hC J').continuousAt.tendsto).comp hlim).sub_const
      (P.jetMap hA hC J')
    have h8 := (ENNReal.Tendsto.const_mul (a := (P.majorant.bound : ℝ≥0∞)) h6.enorm
      (Or.inr ENNReal.coe_ne_top)).add h7.enorm
    rw [sub_self, sub_self, enorm_zero, mul_zero, add_zero] at h8
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h8 h4)
  rw [eLpNorm_eq_zero_iff (hX.sub hY) two_ne_zero] at h5
  filter_upwards [h5] with x hx
  have h5 : P.toFun A x + toForm (P.jetMap hA hC J' x) = X x := (sub_eq_zero.1 hx).symm
  have h6 : u x * star (u x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.norm_eq_one, mul_one,
      Quaternion.coe_one]
  have h7 : (u x)⁻¹ = star (u x) := inv_eq_of_mul_eq_one_right h6
  rw [h5]
  ext i : 1
  rw [twistForm_apply]
  show Q x i = u x * (star (u x) * Q x i * u x) * (u x)⁻¹
  rw [h7, mul_assoc, mul_assoc, mul_assoc, h6, mul_one, ← mul_assoc, h6, one_mul]

omit [I.Boundaryless] [T2Space M] in
/-- Conjugation by a weak gauge transformation is a bounded field. -/
private theorem memLp_top_conjugate {A B : M → FormSpace} (hu : F.IsWeakGauge A B u) :
    MemLp (conjugate u) ∞ T.volume := by
  have h1 : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => imaginaryPart (n := 4) ∘L PropertyP.mapForm
      (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p.1 p.2) ∘L toForm.toContinuousLinearMap :=
    continuous_const.clm_comp ((PropertyP.isBoundedLinearMap_mapForm.continuous.comp
      (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.comp continuous_fst).clm_apply
        continuous_snd)).clm_comp continuous_const)
  have hum := hu.aestronglyMeasurable
  have h2 := h1.comp_aestronglyMeasurable (hum.prodMk hum.inv₀)
  refine memLp_top_of_bound h2 1 (ae_of_all _ fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_)
  rw [one_mul, ← toForm.norm_map, toForm_conjugate, ← toForm.norm_map a]
  exact (PropertyP.norm_twistForm_apply (hu.norm_eq_one x) _).le

/-- **The derivatives of a perturbation at two connections which a weak gauge transformation carries
to each other** are conjugate. -/
theorem ae_jetDeriv {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) {J J' K K' : F.imaginaryForms.jets}
    (hu : F.IsWeakGauge (A + fun x => toForm (F.imaginaryForms.jetValue J x))
      (A + fun x => toForm (F.imaginaryForms.jetValue J' x)) u)
    (h : ∀ᵐ x ∂T.volume, toForm (F.imaginaryForms.jetValue K' x) =
      twistForm u x (toForm (F.imaginaryForms.jetValue K x))) : ∀ᵐ x ∂T.volume,
    toForm (P.jetDeriv hA hC J K' x) = twistForm u x (toForm (P.jetDeriv hA hC J' K x)) := by
  set Φ := fieldMulL T.volume _ (memLp_top_conjugate hu)
  have h1 (t : ℝ) : F.IsWeakGauge
      (A + fun x => toForm (F.imaginaryForms.jetValue (J + t • K') x))
      (A + fun x => toForm (F.imaginaryForms.jetValue (J' + t • K) x)) u := by
    refine ⟨hu.norm_eq_one, hu.isLocalJet.congr .rfl ?_⟩
    have h2 (J K : F.imaginaryForms.jets) : ∀ᵐ x ∂T.volume,
        toForm (F.imaginaryForms.jetValue (J + t • K) x) =
          toForm (F.imaginaryForms.jetValue J x) + t • toForm (F.imaginaryForms.jetValue K x) := by
      rw [map_add, map_smul]
      filter_upwards [Lp.coeFn_add (F.imaginaryForms.jetValue J)
        (t • F.imaginaryForms.jetValue K), Lp.coeFn_smul t (F.imaginaryForms.jetValue K)]
        with x h3 h4
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, map_add, map_smul]
    filter_upwards [h, h2 J K', h2 J' K] with x h3 h4 h5
    have h0 : u x ≠ 0 := norm_ne_zero_iff.1 (hu.norm_eq_one x ▸ one_ne_zero)
    ext i : 1
    simp only [Pi.add_apply, h4, h5, h3, PiLp.add_apply, PiLp.smul_apply, twistForm_apply]
    rw [← add_assoc, ← add_assoc, mul_add _ _ (t • _), add_mul _ (t • _), smul_mul_assoc,
      mul_assoc _ _ (u x), inv_mul_cancel₀ h0, mul_one, mul_smul_comm, add_sub_add_right_eq_sub]
  have h2 (t : ℝ) : P.jetMap hA hC (J + t • K') = Φ (P.jetMap hA hC (J' + t • K)) +
      (P.jetMap hA hC J - Φ (P.jetMap hA hC J')) := by
    refine Lp.ext ?_
    filter_upwards [ae_toFun_add_jetMap (P := P) hχ hA hC (h1 t),
      ae_toFun_add_jetMap (P := P) hχ hA hC hu,
      Lp.coeFn_add (Φ (P.jetMap hA hC (J' + t • K))) (P.jetMap hA hC J - Φ (P.jetMap hA hC J')),
      Lp.coeFn_sub (P.jetMap hA hC J) (Φ (P.jetMap hA hC J')),
      coeFn_fieldMulL (memLp_top_conjugate hu) (P.jetMap hA hC (J' + t • K)),
      coeFn_fieldMulL (memLp_top_conjugate hu) (P.jetMap hA hC J')] with x h3 h4 h5 h6 h7 h8
    refine toForm.injective ?_
    rw [h5, Pi.add_apply, h6, Pi.sub_apply, h7, h8, map_add, map_sub, toForm_conjugate,
      toForm_conjugate]
    rw [map_add] at h3 h4
    refine add_left_cancel (h3.trans ?_)
    rw [add_left_comm, ← add_sub_assoc, h4, add_sub_cancel_right, add_comm]
  have h3 : HasDerivAt (fun t : ℝ => P.jetMap hA hC (J + t • K')) (P.jetDeriv hA hC J K') 0 :=
    (hasFDerivAt_jetMap (P := P) hA hC J).hasLineDerivAt K'
  have h4 : HasDerivAt (fun t : ℝ => P.jetMap hA hC (J' + t • K)) (P.jetDeriv hA hC J' K) 0 :=
    (hasFDerivAt_jetMap (P := P) hA hC J').hasLineDerivAt K
  have h5 : P.jetDeriv hA hC J K' = Φ (P.jetDeriv hA hC J' K) := by
    refine h3.unique ?_
    simp only [h2]
    exact (Φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4).add_const _
  filter_upwards [coeFn_fieldMulL (memLp_top_conjugate hu) (P.jetDeriv hA hC J' K)] with x hx
  rw [h5, hx, toForm_conjugate]

/-- **The linearised equations with gauge fixing** at two connections which a weak gauge
transformation carries to each other are conjugate. -/
theorem ae_gaugedDeriv {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) (hA : F.IsConnection A)
    (hb : ∃ R, ∀ x, ‖A x‖ ≤ R) (hC : F.imaginaryForms.IsEmbedded C)
    {J J' K K' : F.imaginaryForms.jets}
    (hJ : MemLp (fun x => toForm (F.imaginaryForms.jetValue J x)) ∞ T.volume)
    (hJ' : MemLp (fun x => toForm (F.imaginaryForms.jetValue J' x)) ∞ T.volume)
    (hu : F.IsWeakGauge (A + fun x => toForm (F.imaginaryForms.jetValue J x))
      (A + fun x => toForm (F.imaginaryForms.jetValue J' x)) u)
    (h : ∀ᵐ x ∂T.volume, toForm (F.imaginaryForms.jetValue K' x) =
      twistForm u x (toForm (F.imaginaryForms.jetValue K x))) : ∀ᵐ x ∂T.volume,
    toForm (P.gaugedDeriv hA hb hC J K' x) =
      twistForm u x (toForm (P.gaugedDeriv hA hb hC J' K x)) := by
  have key (J K : F.imaginaryForms.jets) : ∀ᵐ x ∂T.volume,
      toForm (P.gaugedDeriv hA hb hC J K x) = toForm (F.deformationOperator hA hb K x) +
          PropertyP.formBracket (toForm (F.imaginaryForms.jetValue J x))
            (toForm (F.imaginaryForms.jetValue K x)) + toForm (P.jetDeriv hA hC J K x) := by
    filter_upwards [Lp.coeFn_add (F.deformationOperator hA hb K +
        MetricBundle.jetProduct hC imaginaryBracket J K) (P.jetDeriv hA hC J K),
      Lp.coeFn_add (F.deformationOperator hA hb K)
        (MetricBundle.jetProduct hC imaginaryBracket J K),
      MetricBundle.coeFn_jetProduct hC imaginaryBracket J K] with x h1 h2 h3
    rw [show P.gaugedDeriv hA hb hC J K x = _ from h1, Pi.add_apply, h2, Pi.add_apply, h3, map_add,
      map_add, toForm_imaginaryBracket]
  filter_upwards [key J K', key J' K, ae_jetDeriv (P := P) hχ hA hC hu h,
    hu.toForm_deformationOperator hA hb hA hb (fun x i => re_toForm _ i) hJ
      (fun x i => re_toForm _ i) hJ' h] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, ← map_add]

end FurtherProofs.Orbifold.Perturbation
