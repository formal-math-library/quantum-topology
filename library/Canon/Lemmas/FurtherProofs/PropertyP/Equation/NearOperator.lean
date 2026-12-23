/-
The linearised equation at connections which are close in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count

/-!
# The linearised equation at nearby connections

The linearised equation with gauge fixing, as an operator from `L²_1` to `L²`, is Lipschitz in the
connection for the norm of `L⁴`.  So it stays invertible near a regular solution.

## Main definition

* `FurtherProofs.PropertyP.linearBound P C`: the constant.

## Main results

* `FurtherProofs.PropertyP.norm_sliceDeriv_sub_le_of_near`: the estimate.
* `FurtherProofs.PropertyP.exists_equiv_sliceDeriv_of_near`: inverses at nearby connections.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A B : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0}

variable (P C) in
/-- The constant of the linearised equation as a function of the connection. -/
def linearBound : ℝ≥0 := (32 + (4 * P.majorant.bound) ^ 2) * C

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  (ht : IsTwist e q) (hA : IsConnection I q A) (hB : IsConnection I q B)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
  (hm' : MemLp (deformationPotential he B) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {δ : ℝ≥0}
  (h : eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ δ)

include h

/-- **The linearised equation at nearby connections.** -/
theorem norm_sliceDeriv_sub_le_of_near :
    ‖sliceDeriv P ht hB hm' hC hd 0 - sliceDeriv P ht hA hm hC hd 0‖ ≤ linearBound P C * δ := by
  set β := toForm (B - A)
  set T := sliceDeriv P ht hB hm' hC hd 0 - sliceDeriv P ht hA hm hC hd 0
  have hβ : IsConnection I q (components β) := hB.sub hA
  have hβc : Continuous β :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hβ i).1.continuous)
  have hBA : A + components β = B := add_sub_cancel _ _
  suffices key : ∀ J, ‖T J‖ ≤ (linearBound P C * δ : ℝ≥0) * ‖J‖ from
    T.opNorm_le_bound (by positivity) key
  intro J
  refine hd.induction_on (p := fun J => ‖T J‖ ≤ (linearBound P C * δ : ℝ≥0) * ‖J‖) J
    (isClosed_le T.continuous.norm (continuous_norm.const_mul _)) fun w => ?_
  have hw := isSmoothJet_smoothJet w
  set J := smoothJet (twistForm q) imaginaryForms he w
  have h1 : (T J).1 =ᵐ[frameVolume e] fun x => formBracket (β x) (w.1 x) +
      selfDualForm (P.deriv B (components w.1) - P.deriv A (components w.1)) x := by
    filter_upwards [isLinearization_sliceDeriv (P := P) ht hA hm hC hd J w.1 hw,
      isLinearization_sliceDeriv (P := P) ht hB hm' hC hd J w.1 hw,
      Lp.coeFn_sub (sliceDeriv P ht hB hm' hC hd 0 J).1 (sliceDeriv P ht hA hm hC hd 0 J).1]
      with x h2 h3 h4
    have h5 : (WithLp.toLp 2 fun i => B i x : FormSpace) =
        (WithLp.toLp 2 fun i => A i x) + β x := by
      ext i : 1
      exact (add_sub_cancel _ _).symm
    refine h4.trans ?_
    rw [Pi.sub_apply, h2, h3, deformationPotential_eq he B, deformationPotential_eq he A, h5,
      map_add, selfDualForm_sub]
    simp only [add_apply]
    abel
  have h2 : eLpNorm (fun x => formBracket (β x) (w.1 x)) 2 (frameVolume e) ≤
      32 * (eLpNorm β 4 (frameVolume e) * eLpNorm w.1 4 (frameVolume e)) := by
    have h5 := eLpNorm_mul_le_two (μ := frameVolume e) hβc.enorm.measurable.aemeasurable
      hw.contMDiff.continuous.enorm.measurable.aemeasurable
    rw [eLpNorm_enorm, eLpNorm_enorm] at h5
    have h6 : eLpNorm (fun x => formBracket (β x) (w.1 x)) 2 (frameVolume e) ≤
        ENNReal.ofReal 32 * eLpNorm (fun x => ‖β x‖ * ‖w.1 x‖) 2 (frameVolume e) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_formBracket_le _ _) 2
    have h7 : eLpNorm (fun x => ‖β x‖ * ‖w.1 x‖) 2 (frameVolume e) =
        eLpNorm (fun x => ‖β x‖ₑ * ‖w.1 x‖ₑ) 2 (frameVolume e) :=
      eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by simp)
    rw [h7, ENNReal.ofReal_ofNat] at h6
    exact h6.trans (mul_le_mul' le_rfl h5)
  have h3 : eLpNorm (selfDualForm (P.deriv B (components w.1) - P.deriv A (components w.1))) 2
      (frameVolume e) ≤ (4 * P.majorant.bound) ^ 2 *
        (eLpNorm β 4 (frameVolume e) * eLpNorm w.1 4 (frameVolume e)) := by
    have hf : ∀ {a : M → FormSpace}, Continuous a → Measurable (formSize (components a)) :=
      fun ha => Finset.measurable_fun_sum _ fun i _ =>
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).continuous.comp ha).enorm.measurable
    have h5 : ∀ {a : M → FormSpace}, Continuous a →
        eLpNorm (P.majorant.toFun (formSize (components a))) 4 (frameVolume e) ≤
          4 * P.majorant.bound * eLpNorm a 4 (frameVolume e) := fun {a} ha =>
      (P.majorant.eLpNorm_le (hf ha) (by norm_num)).trans
        ((mul_le_mul_right (eLpNorm_formSize_le a 4 _) _).trans_eq (by ring))
    have h6 := eLpNorm_mono_enorm (p := 2) (μ := frameVolume e)
      (f := selfDualForm (P.deriv B (components w.1) - P.deriv A (components w.1)))
      (g := fun x => P.majorant.toFun (formSize (components β)) x *
        P.majorant.toFun (formSize (components w.1)) x) fun x => by
          have h7 := P.formSize_deriv_sub_le x hA hw.isConnection hβ
          rw [hBA] at h7
          exact (enorm_selfDualForm_le _ _).trans h7
    refine h6.trans ((eLpNorm_mul_le_two (P.majorant.measurable (hf hβc)).aemeasurable
      (P.majorant.measurable (hf hw.contMDiff.continuous)).aemeasurable).trans
        ((mul_le_mul' (h5 hβc) (h5 hw.contMDiff.continuous)).trans_eq (by ring)))
  have h4 : ‖T J‖ₑ ≤ (linearBound P C * δ : ℝ≥0) * ‖J‖ₑ := by
    refine (Lp.enorm_def (T J).1).trans_le ((eLpNorm_congr_ae h1).trans_le ?_)
    refine (eLpNorm_add_le
      (formBracket.continuous₂.comp (hβc.prodMk hw.contMDiff.continuous)).aestronglyMeasurable
      (continuous_selfDualForm fun i => (P.contMDiff_deriv i hB hw.isConnection).continuous.sub
        (P.contMDiff_deriv i hA hw.isConnection).continuous).aestronglyMeasurable
      one_le_two).trans ((add_le_add h2 h3).trans ?_)
    rw [← add_mul]
    refine (mul_le_mul' le_rfl (mul_le_mul' h (hw.eLpNorm_le hC))).trans_eq ?_
    simp only [linearBound, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat]
    ring
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h4
  exact_mod_cast h4

/-- **Inverses of the linearised equation** at nearby connections. -/
theorem exists_equiv_sliceDeriv_of_near {L : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hL : sliceDeriv P ht hA hm hC hd 0 = L) {c : ℝ} (hc : 0 < c)
    (hLc : ∀ w, ‖L.symm w‖ ≤ c * ‖w‖) (hδ : 2 * (c * (linearBound P C * δ)) ≤ 1) :
    ∃ L' : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
      sliceDeriv P ht hB hm' hC hd 0 = L' ∧ ∀ w, ‖L'.symm w‖ ≤ 2 * c * ‖w‖ := by
  have h1 := norm_sliceDeriv_sub_le_of_near (P := P) ht hA hB hm hm' hC hd h
  have h2 : ∀ J, ‖J‖ ≤ c * ‖sliceDeriv P ht hA hm hC hd 0 J‖ := fun J => by
    rw [hL]
    simpa using hLc (L J)
  obtain ⟨L', hL'⟩ := isInvertible_of_norm_sub_lt (S := sliceDeriv P ht hA hm hC hd 0)
    (T := sliceDeriv P ht hB hm' hC hd 0) ⟨L, hL.symm⟩ (c := c⁻¹)
    (fun J => (inv_mul_le_iff₀ hc).2 (h2 J)) (h1.trans_lt (by
      rw [← one_div, lt_div_iff₀' hc]
      linarith))
  refine ⟨L', hL'.symm, fun w => ?_⟩
  set J := L'.symm w
  have h3 : sliceDeriv P ht hB hm' hC hd 0 J = w := by
    rw [← hL']
    exact L'.apply_symm_apply w
  have h4 : ‖sliceDeriv P ht hA hm hC hd 0 J‖ ≤ ‖w‖ + linearBound P C * δ * ‖J‖ := by
    have h5 := (ContinuousLinearMap.le_opNorm _ J).trans (mul_le_mul_of_nonneg_right h1
      (norm_nonneg J))
    rw [sub_apply, h3] at h5
    have h6 := norm_sub_le w (w - sliceDeriv P ht hA hm hC hd 0 J)
    rw [sub_sub_cancel] at h6
    linarith
  have h5 := (h2 J).trans (mul_le_mul_of_nonneg_left h4 hc.le)
  nlinarith [norm_nonneg J]

end FurtherProofs.PropertyP
