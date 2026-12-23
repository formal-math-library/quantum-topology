/-
One lower bound for the deformation operators of connections with little energy on each slab.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.NearFlatBound
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.SlabBound
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.Slabs

/-!
# Lower bounds from flat pieces

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_norm_le_of_flat`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}

section Smooth

variable [BoundarylessManifold I M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {he : IsLocalFrameOn I E ∞ e univ} {θ τ : M → ℝ}

/-- A lower bound for smooth functions with support in that of a function `θ` holds for the twisted
functions of class `L²_1` with support where `θ` is one. -/
theorem norm_twistedValue_le_of_cutoff (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (hr : IsIsometricAction r V₀) (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) {S : Set M} (hθS : ∀ x ∈ S, θ x = 1)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : TwistedJets r V₀ he →L[ℝ] X} {C : ℝ}
    (hT : ∀ (J : TwistedJets r V₀ he) (w : M → V), IsSmoothJet J w → HasCompactSupport w →
      tsupport w ⊆ tsupport θ → ‖twistedValue r V₀ he J‖ ≤ C * ‖T J‖)
    {J : TwistedJets r V₀ he} (hJ : J.1 ∈ supportedJets V he S) :
    ‖twistedValue r V₀ he J‖ ≤ C * ‖T J‖ := by
  set L := twistedJetSmul ht hr he hθ hθG
  have h1 : ‖twistedValue r V₀ he (L J)‖ ≤ C * ‖T (L J)‖ := by
    refine induction_on_twisted ht hr.isTwistedProjection hτ
      (Q := fun J => ‖twistedValue r V₀ he (L J)‖ ≤ C * ‖T (L J)‖) (isClosed_le
        ((twistedValue r V₀ he).continuous.comp L.continuous).norm
        (continuous_const.mul (T.continuous.comp L.continuous).norm))
      (fun J w hw hwc hwr hJ => ?_) J
    exact hT (L J) _ (IsSmoothJet.twistedJetSmul ⟨hw, hwr, hJ⟩ ht hr hθ _) hwc.smul_left
      (closure_mono (Function.support_smul_subset_left θ w))
  have h2 : L J = J := Subtype.ext (injective_jetValue he (Lp.ext (by
    have h3 : jetValue he V (L J).1 = lpSmul V hθ (jetValue he V J.1) := jetValue_jetSmul hθ J.1
    rw [h3]
    filter_upwards [coeFn_lpSmul hθ (jetValue he V J.1), coeFn_jetValue he J.1,
      mem_supportedJets.1 hJ] with x h3 h4 h5
    rw [h3]
    by_cases hx : x ∈ S
    · rw [hθS x hx, one_smul]
    · rw [h4, h5 hx, Prod.fst_zero, smul_zero])))
  rwa [h2] at h1

end Smooth

section Weight

variable [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ} {δ : ℝ}
  {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}

/-- The deformation operator with a weight on smooth forms. -/
theorem IsSmoothJet.coeFn_add_weightTerm (h : IsSmoothJet J w) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) :
    ((deformationOperator ht hA hm + weightTerm ht he hτ hτG δ ∘L
      twistedValue (twistForm q) imaginaryForms he) J).1 =ᵐ[frameVolume e] fun x =>
        deformationAt he A w x + δ • symbolAt e deformationSymbol τ x (w x) := by
  have h3 := Lp.coeFn_add (deformationOperator ht hA hm J).1
    (weightTerm ht he hτ hτG δ (twistedValue (twistForm q) imaginaryForms he J)).1
  filter_upwards [h3, coeFn_deformationOperator ht hA hm J, h.ae_eq,
    coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol δ)
      (hτ.isTwistedField_weight ht hτG δ) (twistedValue (twistForm q) imaginaryForms he J),
    h.coeFn_twistedValue] with x h3 h4 h5 h6 h7
  refine h3.trans ?_
  rw [Pi.add_apply, h4, h5]
  exact congrArg₂ (· + ·) rfl (h6.trans (congrArg (δ • symbolAt e deformationSymbol τ x) h7))

/-- Lower bounds on smooth forms. -/
theorem IsSmoothJet.norm_le_of_eLpNorm_le (h : IsSmoothJet J w) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ≥0}
    (hC : eLpNorm w 2 (frameVolume e) ≤ C * eLpNorm (fun x => deformationAt he A w x +
      δ • symbolAt e deformationSymbol τ x (w x)) 2 (frameVolume e)) :
    ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ C * ‖(deformationOperator ht hA hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖ := by
  rw [← eLpNorm_congr_ae h.coeFn_twistedValue,
    ← eLpNorm_congr_ae (h.coeFn_add_weightTerm ht hA hm hτ hτG)] at hC
  have h3 := ENNReal.toReal_mono (by finiteness [(Lp.memLp ((deformationOperator ht hA hm +
    weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J).1).2]) hC
  rwa [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at h3

end Weight

section Pieces

variable [I.Boundaryless] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {δ : ℝ}

/-- The deformation operators with the weight `exp (δ τ)` of all connections which are flat near the
set `K` have the lower bound `C⁻¹` on the forms with support in `K`. -/
def HasFlatBound (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (τ : M → ℝ) (δ : ℝ) (C : ℝ≥0)
    (K : Set M) : Prop :=
  ∀ (B : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace), IsConnection I q B →
    (∀ᶠ x in 𝓝ˢ K, ∀ i j, curvature he B i j x = 0) → ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
    tsupport w ⊆ K → IsCarried (twistForm q) imaginaryForms w → eLpNorm w 2 (frameVolume e) ≤
      C * eLpNorm (fun x => deformationAt he B w x + δ • symbolAt e deformationSymbol τ x (w x)) 2
        (frameVolume e)

/-- The bound for flat connections holds, up to a factor, if the energy near the set is small. -/
theorem HasFlatBound.exists_forall_eLpNorm_le {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0}
    {K O : Set M} (h : HasFlatBound he q τ δ C K) (ht : IsTwist e q) (hτ : IsExhaustion e τ)
    {N₀ : ℝ} (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (Λ : ℝ) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace), IsConnection I q A →
      (∀ x ∈ O, ∀ i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
      ∫⁻ x in O, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ η →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → tsupport w ⊆ K →
      IsCarried (twistForm q) imaginaryForms w → eLpNorm w 2 (frameVolume e) ≤
        (3 * C : ℝ≥0) * eLpNorm (fun x => deformationAt he A w x +
          δ • symbolAt e deformationSymbol τ x (w x)) 2 (frameVolume e) := by
  have hd : ∀ i, Continuous (frameDeriv e i τ) := fun i =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hτ.contMDiff).continuous
  have hσ : Continuous (symbolAt e deformationSymbol τ) :=
    continuous_finsetSum _ fun i _ => (hd i).smul continuous_const
  have hW : Continuous fun x => δ • symbolAt e deformationSymbol τ x :=
    (continuous_const (y := δ)).fun_smul hσ
  obtain ⟨η, hη, h1⟩ := exists_forall_eLpNorm_le_of_flat he ht hN₀ hS hK hO hKO Λ hW h
  exact ⟨η, hη, fun A w hA hF hE hw hwK hwc => (h1 A w hA hF hE hw hwK hwc).trans_eq (by
    rw [ENNReal.coe_mul]
    rfl)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {he : IsLocalFrameOn I E ∞ e univ}

/-- **One lower bound for all connections with little energy on each slab**, from a lower bound for
flat connections on the bounded parts and on the slabs. -/
theorem IsProductEnd.exists_forall_norm_le_of_flat (h : IsProductEnd G f e τ R j)
    (ht : IsTwist e q) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {C : ℝ≥0}
    (hcore : ∀ r > 0, HasFlatBound he q τ δ C {x | τ x ≤ r})
    (hslab : ∀ l t, l < t → HasFlatBound he q τ δ C {x | |τ x - t| ≤ l}) (Λ : ℝ) :
    ∃ r : ℝ, ∃ η : ℝ≥0, 0 < η ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (hA : IsConnection I q A)
      (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
      (∀ x i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
      (∀ t, ∫⁻ x in {x | |τ x - t| < r}, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ η) →
      ∀ J, ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤
        6 * C * ‖(deformationOperator ht hA hm +
          weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖ := by
  obtain ⟨l₀, hl₀, hslabs⟩ := exists_forall_norm_le_of_slabs hτ hτG ht
    ht.isTwistedSymbol_deformationSymbol he (C := 3 * C) (by positivity)
  set t₀ := l₀ + 3
  have hτc := hτ.contMDiff.continuous
  have hopen : ∀ s l, IsOpen {x | |τ x - s| < l} := fun s l =>
    isOpen_lt (hτc.sub continuous_const).abs continuous_const
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, -c ≤ τ x := by
    obtain ⟨c, hc⟩ := (hτ.isCompact_le 0).exists_bound_of_continuousOn hτc.continuousOn
    refine ⟨max c 0, fun x => ?_⟩
    rcases le_or_gt (τ x) 0 with hx | hx
    · exact (neg_le_neg (le_max_left _ _)).trans (neg_le_of_abs_le (hc x hx))
    · exact (neg_nonpos.2 (le_max_right _ _)).trans hx.le
  -- the slab at `t₀` and the bounded part
  obtain ⟨η₁, hη₁, h1⟩ := (hslab (l₀ + 1) t₀ (by linarith)).exists_forall_eLpNorm_le ht hτ hN₀ hS
    ((hτ.isCompact_le (t₀ + (l₀ + 1))).of_isClosed_subset
      (isClosed_le (hτc.sub continuous_const).abs continuous_const) fun x hx => by
        have h2 := (abs_le.1 (show |τ x - t₀| ≤ l₀ + 1 from hx)).2
        show τ x ≤ _
        linarith) (hopen t₀ (l₀ + 1 + 1)) (fun x (hx : |τ x - t₀| ≤ l₀ + 1) => by
          show |τ x - t₀| < l₀ + 1 + 1
          linarith) Λ
  have h2 : HasSlabBound he q τ δ Λ (l₀ + 1) η₁ (3 * C) t₀ := fun A w hA hF hE hw hwK hwc =>
    h1 A w hA hF hE hw hwK hwc
  obtain ⟨η₂, hη₂, h3⟩ := (hcore (t₀ + l₀ + 1) (by positivity)).exists_forall_eLpNorm_le ht hτ hN₀
    hS (hτ.isCompact_le _) (isOpen_lt hτc (continuous_const (y := t₀ + l₀ + 2)))
    (fun x (hx : τ x ≤ _) => by
      show τ x < _
      linarith) Λ
  refine ⟨t₀ + l₀ + 2 + |c|, min η₁ η₂, lt_min hη₁ hη₂, fun A hA hm hF hE J => ?_⟩
  set T := deformationOperator ht hA hm +
    weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he
  -- the bound on each slab
  have h4 : ∀ (t : ℝ) (J : TwistedJets (twistForm q) imaginaryForms he),
      J.1 ∈ supportedJets FormSpace he {x | |τ x - t| ≤ l₀} →
      ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ 3 * C * ‖T J‖ := fun t J hJ => by
    set ψ : ℝ → ℝ := fun s => stepCutoff (t + l₀) s * (1 - stepCutoff (t - l₀ - 1) s)
    have hθ : IsBoundedCutoff e fun x => ψ (τ x) := by
      obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
      have h5 : ∀ r s, DifferentiableAt ℝ (stepCutoff r) s := fun r s =>
        (contDiff_stepCutoff r).differentiable (by simp) s
      have h6 : ∀ r s, |1 - stepCutoff r s| ≤ 1 := fun r s => abs_le.2
        ⟨by linarith [stepCutoff_le_one r s], by linarith [stepCutoff_nonneg r s]⟩
      refine hτ.isBoundedCutoff_comp (ψ := ψ) ((contDiff_stepCutoff _).mul
        (contDiff_const.sub (contDiff_stepCutoff _))) (C := max 1 (2 * D)) fun s => ⟨?_, ?_⟩
      · rw [abs_mul]
        exact (mul_le_one₀ (abs_stepCutoff_le_one _ _) (abs_nonneg _) (h6 _ _)).trans
          (le_max_left _ _)
      · rw [deriv_fun_mul (h5 _ _) ((h5 _ _).const_sub 1), deriv_const_sub]
        refine ((abs_add_le _ _).trans ?_).trans (le_max_right _ _)
        rw [abs_mul, abs_mul, abs_neg, two_mul]
        exact add_le_add ((mul_le_mul (hD _ _) (h6 _ _) (abs_nonneg _) hD0).trans_eq (mul_one D))
          ((mul_le_mul (abs_stepCutoff_le_one _ _) (hD _ _) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul D))
    have hθS : tsupport (fun x => ψ (τ x)) ⊆ {x | |τ x - t| ≤ l₀ + 1} := by
      refine closure_minimal (fun x hx => ?_)
        (isClosed_le (hτc.sub continuous_const).abs continuous_const)
      have h5 := mul_ne_zero_iff.1 (Function.mem_support.1 hx)
      show |τ x - t| ≤ l₀ + 1
      refine abs_le.2 ⟨not_lt.1 fun h6 => ?_, not_lt.1 fun h6 => ?_⟩
      · exact h5.2 (by rw [stepCutoff_eq_one (by linarith), sub_self])
      · exact h5.1 (stepCutoff_eq_zero (by linarith))
    refine norm_twistedValue_le_of_cutoff hτ ht ht.isIsometricAction_twistForm hθ
      (fun g x => by rw [hτG]) (fun x hx => ?_) (fun J w hJ _ hw => ?_) hJ
    · obtain ⟨h5, h6⟩ := abs_le.1 (show |τ x - t| ≤ l₀ from hx)
      show stepCutoff _ _ * _ = _
      rw [stepCutoff_eq_one (by linarith), stepCutoff_eq_zero (by linarith), sub_zero, one_mul]
    · refine (hJ.norm_le_of_eLpNorm_le ht hA hm hτ hτG (C := 3 * C) ?_).trans_eq (by push_cast; rfl)
      rcases le_or_gt t₀ t with htt | htt
      · refine h.hasSlabBound_of_le he hτ.contMDiff hτG (by linarith) h2 htt A w hA
          (fun x _ => hF x) ((lintegral_mono_set fun x hx => ?_).trans ((hE t).trans (by simp)))
            hJ.contMDiff (hw.trans hθS) hJ.isCarried
        have h5 : |τ x - t| < l₀ + 1 + 1 := hx
        show |τ x - t| < _
        linarith [abs_nonneg c]
      · refine h3 A w hA (fun x _ => hF x)
          ((lintegral_mono_set fun x hx => ?_).trans ((hE 0).trans (by simp))) hJ.contMDiff
            ((hw.trans hθS).trans fun x hx => ?_) hJ.isCarried
        · have h5 : τ x < t₀ + l₀ + 2 := hx
          show |τ x - 0| < _
          rw [sub_zero, abs_lt]
          constructor <;> linarith [abs_nonneg c, hc x, le_abs_self c]
        · have h5 := (abs_le.1 (show |τ x - t| ≤ l₀ + 1 from hx)).2
          show τ x ≤ _
          linarith
  have hs := ht.isTwistedSymbol_deformationSymbol
  set b₀ := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA)
  have hT : T = twistedOperator ht hs he (b₀ + weightTerm ht he hτ hτG δ) :=
    (twistedOperator_add ht hs b₀ _).symm
  have hb : IsLayeredAbove (-c - 2 * l₀) τ (b₀ + weightTerm ht he hτ hτG δ) :=
    fun ψ hψ h0 f f' hf => by
      have h5 := isLayeredAbove_twistedField hm (ht.isTwistedField_deformationPotential hA) _ τ ψ hψ
        h0 f f' hf
      have h6 := isLayeredAbove_twistedField (hτ.memLp_top_weight he deformationSymbol δ)
        (hτ.isTwistedField_weight ht hτG δ) _ τ ψ hψ h0 f f' hf
      exact (congrArg₂ (· + ·) h5 h6).trans (map_add _ _ _).symm
  have h5 := hslabs l₀ le_rfl (-c - 2 * l₀) (b₀ + weightTerm ht he hτ hτG δ) hb
    (fun t J _ hJ => hT ▸ h4 t J hJ) J (mem_supportedJets.2 (ae_of_all _ fun x hx => absurd (by
      show -c - 2 * l₀ + 2 * l₀ ≤ τ x
      linarith [hc x]) hx))
  rw [hT]
  exact h5.trans_eq (by ring)

end Pieces

end FurtherProofs.PropertyP
