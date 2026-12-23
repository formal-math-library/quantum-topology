/-
The linearised equation of anti-self-duality for two frames which are close.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Conditions
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count

/-!
# The linearised equation for two frames

If two frames are close and the perturbations for both add the same term to the curvature, then the
linearised equations at a connection are close as operators on the same functions.

## Main definition

* `FurtherProofs.PropertyP.IsSameTerm he P P'`: the perturbations `P` for the frame `e` and `P'`
  for the frame `f` add the same term.

## Main result

* `FurtherProofs.PropertyP.IsFrameNear.norm_linearization_sub_le`: the difference.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e f : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ}
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q} {A : Fin 4 → M → ℍ[ℝ]}

/-- The perturbations `P` for the frame `e` and `P'` for the frame `f` add the same term to the
self-dual curvature of a connection. -/
structure IsSameTerm (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (P' : Perturbation (I := I) f q) : Prop where
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → P'.toFun (formIn he f A) = P.toFun A
  deriv_eq {A a : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    P'.deriv (formIn he f A) (formIn he f a) = P.deriv A a

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [Nonempty M] {K : Set M} {δ N L : ℝ}

/-- The constant of the comparison. -/
def frameConstant (P : Perturbation (I := I) e q) (N L : ℝ) : ℝ :=
  64 * (16 + 64 * (400 * (N + 1) + 4 * L) + 128 * P.majorant.bound)

/-- **The linearised equations for two frames** are close. -/
theorem IsFrameNear.norm_linearization_sub_le (h : IsFrameNear he f K δ) (hδ : δ ≤ 1 / 8)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hPP' : IsSameTerm he P P')
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hL : ∀ i x, ‖A i x‖ ≤ L)
    (hA : IsConnection I q A) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A D)
    {D' : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hD' : IsLinearization hf P' (formIn he f A) D')
    {T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms hf}
    (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x =>
      jetTurn FormSpace (frameMatrix he f x) (J.1.1 x))
    {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hS : ∀ F, (S F).1 =ᵐ[frameVolume f] F.1) :
    ‖D' ∘L T - S ∘L D‖ ≤ frameConstant P N L * δ := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hδ0 : 0 ≤ δ := (h.isNearOne x₀).nonneg
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN x₀ 0 0 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 x₀)
  have hac := h.absolutelyContinuous hf hδ
  suffices key : ∀ J, ‖D' (T J) - S (D J)‖ ≤ frameConstant P N L * δ * ‖J‖ from
    ContinuousLinearMap.opNorm_le_bound _ (by rw [frameConstant]; positivity) key
  intro J
  refine hd.induction_on (p := fun J => ‖D' (T J) - S (D J)‖ ≤ frameConstant P N L * δ * ‖J‖) J
    (isClosed_le ((D'.continuous.comp T.continuous).sub (S.continuous.comp D.continuous)).norm
      (continuous_norm.const_mul _)) fun w => ?_
  have hw := isSmoothJet_smoothJet w
  set J := smoothJet (twistForm q) imaginaryForms he w
  obtain ⟨w, hw'⟩ := w
  dsimp only at hw
  have hTw : IsSmoothJet (T J) w := hw.of_jetTurn hac (hT J)
  have hwc := hw.isConnection
  -- the form of which the components in the frame `f` are those of `w` in the frame `e`
  set b := formIn hf e (components w) with hb
  have hbc : IsConnection I q b := hwc.formIn ht' ht hf he
  set g₁ : M → FormSpace := fun x => ∑ k, deformationSymbol k (frameDeriv f k w x -
    frameDeriv e k w x) + (deformationPotential hf (formIn he f A) x -
      deformationPotential he A x) (w x) with hg₁
  set g₂ : M → FormSpace := selfDualForm (P.deriv A (b - components w)) with hg₂
  have h1 : (D' (T J) - S (D J)).1 =ᵐ[frameVolume f] g₁ + g₂ := by
    have h4 : P'.deriv (formIn he f A) (components w) = P.deriv A b := by
      rw [← hPP'.deriv_eq hA hbc, formIn_formIn he hf]
    have h5 : P.deriv A (b - components w) = P.deriv A b - P.deriv A (components w) := by
      rw [eq_sub_iff_add_eq, ← P.deriv_add hA (hbc.sub hwc) hwc, sub_add_cancel]
    filter_upwards [Lp.coeFn_sub (D' (T J)).1 (S (D J)).1, hD' _ _ hTw, hS (D J),
      hac.ae_le (hD _ _ hw)] with x h6 h7 h8 h9
    refine h6.trans ?_
    rw [Pi.sub_apply, h7, h8, h9, h4, Pi.add_apply, hg₁, hg₂, h5, selfDualForm_sub]
    simp only [map_sub, Finset.sum_sub_distrib, sub_apply]
    abel
  have hJ : eLpNorm (fun x => (w x, fun i => frameDeriv e i w x)) 2 (frameVolume e) = ‖J‖ₑ :=
    ((Lp.enorm_def J.1.1).trans (eLpNorm_congr_ae hw.ae_eq)).symm
  have h2 : eLpNorm g₁ 2 (frameVolume e) ≤
      ENNReal.ofReal ((16 + 64 * (400 * (N + 1) + 4 * L)) * δ) * ‖J‖ₑ := by
    rw [← hJ]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    set C := ‖(w x, fun i => frameDeriv e i w x)‖
    have hC0 : 0 ≤ C := norm_nonneg _
    have h4 : ∀ i, ‖frameDeriv e i w x‖ ≤ C := fun i =>
      (norm_le_pi_norm (fun i => frameDeriv e i w x) i).trans
        (norm_snd_le (w x, fun i => frameDeriv e i w x))
    have h5 : ‖w x‖ ≤ C := norm_fst_le (w x, fun i => frameDeriv e i w x)
    have h6 : ‖∑ k, deformationSymbol k (frameDeriv f k w x - frameDeriv e k w x)‖ ≤
        16 * (δ * C) := by
      refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq
        (by simp; ring : ∑ _ : Fin 4, 4 * (δ * C) = 16 * (δ * C))
      rw [isDiracSymbol_deformationSymbol.norm_map]
      exact h.norm_frameDeriv_sub_le h4 k
    have h7 := norm_deformationPotential_sub_le (hf := hf) (he := he) (A := A)
      (B := formIn he f A) (fun i j k => h.abs_structureFunction_sub_le hf hδ (hN x) i j k)
      fun i => (h.isNearOne x).norm_sum_smul_sub_le (fun j => hL j x) i
    have h8 := ContinuousLinearMap.le_of_opNorm_le_of_le _ h7 h5
    refine (norm_add_le_of_le h6 h8).trans_eq ?_
    ring
  have h3 : eLpNorm g₂ 2 (frameVolume e) ≤
      ENNReal.ofReal (128 * P.majorant.bound * δ) * ‖J‖ₑ := by
    set v : M → FormSpace := fun x => formTurn (frameMatrix hf e x) (w x) - w x
    have hv : b - components w = components v := rfl
    have h4 : eLpNorm v 2 (frameVolume e) ≤ ENNReal.ofReal (32 * δ) * ‖J‖ₑ := by
      rw [← hJ]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
      refine ((h.isNearOne_symm hf hδ x).norm_formTurn_sub_le (w x)).trans ?_
      have h5 : δ * ‖w x‖ ≤ δ * ‖(w x, fun i => frameDeriv e i w x)‖ :=
        mul_le_mul_of_nonneg_left (norm_fst_le (w x, fun i => frameDeriv e i w x)) hδ0
      linarith
    have h5 : Measurable (formSize (components v)) :=
      Finset.measurable_fun_sum _ fun i _ => ((hbc.sub hwc) i).1.continuous.enorm.measurable
    refine (eLpNorm_mono_enorm (g := P.majorant.toFun (formSize (components v))) fun x => ?_).trans
      ((P.majorant.eLpNorm_le h5 one_le_two).trans ((mul_le_mul_right
        ((eLpNorm_formSize_le v 2 _).trans (mul_le_mul_right h4 _)) _).trans_eq ?_))
    · exact (enorm_selfDualForm_le _ x).trans (hv ▸ P.formSize_deriv_le x hA (hbc.sub hwc))
    · rw [show 128 * (P.majorant.bound : ℝ) * δ = P.majorant.bound * (4 * (32 * δ)) by ring,
        ENNReal.ofReal_mul (p := P.majorant.bound) P.majorant.bound.2,
        ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
      ring
  have hfc : ∀ {e : Fin 4 → (x : M) → TangentSpace I x}, IsLocalFrameOn I E ∞ e univ → ∀ k,
      Continuous (frameDeriv e k w) := fun he k =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous
      hw.contMDiff (by simp)
  have hg₁c : Continuous g₁ := by
    refine (continuous_finsetSum _ fun k _ => (deformationSymbol k).continuous.comp
      ((hfc hf k).sub (hfc he k))).add (Continuous.clm_apply ?_ hw.contMDiff.continuous)
    exact (continuous_deformationPotential hf fun i =>
      ((hA.formIn ht ht' he hf) i).1.continuous).sub
        (continuous_deformationPotential he fun i => (hA i).1.continuous)
  have hg₂c : Continuous g₂ := continuous_selfDualForm fun i =>
    (P.contMDiff_deriv i hA (hbc.sub hwc)).continuous
  have h6 : ‖D' (T J) - S (D J)‖ₑ ≤ ENNReal.ofReal (frameConstant P N L * δ * ‖J‖) := by
    refine (Lp.enorm_def (D' (T J) - S (D J)).1).trans_le ((eLpNorm_congr_ae h1).trans_le ?_)
    refine (eLpNorm_le_mul_of_le_smul (h.frameVolume_le hf hδ) (by norm_num) one_le_two _).trans
      ((mul_le_mul_right ((eLpNorm_add_le hg₁c.aestronglyMeasurable hg₂c.aestronglyMeasurable
        one_le_two).trans (add_le_add h2 h3)) _).trans_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), frameConstant]
    congr 1
    push_cast
    ring
  rw [← ofReal_norm] at h6
  exact (ENNReal.ofReal_le_ofReal_iff (by rw [frameConstant]; positivity)).1 h6

end FurtherProofs.PropertyP
