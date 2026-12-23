/-
The linearised equation of anti-self-duality and functions which commute with the perturbation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckWeight

/-!
# Weights and the linearised equation

Multiplication with an invariant function commutes with the linearised perturbed equation of
anti-self-duality up to the symbol, if it commutes with the derivative of the perturbation.  On a
product end this holds for functions of the time, so the linearised equation can be conjugated with
the weight `exp (δ τ)`.

## Main results

* `FurtherProofs.PropertyP.sliceDeriv_twistedJetSmul`: products with functions.
* `FurtherProofs.PropertyP.denseRange_expJets`: the forms with a weight are dense.
* `FurtherProofs.PropertyP.sliceDeriv_expJets`: the weight.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Function
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {θ τ : M → ℝ}

section Products

variable {ι V : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  (hθ : IsBoundedCutoff e θ) (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) (hθ0 : ∀ x, θ x ≠ 0)

include hθ0

/-- Products with a function without zeros. -/
theorem injective_twistedSmul :
    Injective (twistedSmul (r := r) (V₀ := V₀) hθ hθG) :=
  (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (Lp.ext (by
    have h1 : lpSmul V hθ f.1 = 0 := congrArg Subtype.val hf
    filter_upwards [coeFn_lpSmul hθ f.1, Lp.ext_iff.1 h1, Lp.coeFn_zero V 2 (frameVolume e)]
      with x h2 h3 h4
    refine Eq.trans ?_ h4.symm
    exact (smul_eq_zero.1 (h2.symm.trans (h3.trans h4))).resolve_left (hθ0 x)))

/-- Products with a function without zeros have a dense range. -/
theorem denseRange_twistedSmul : DenseRange (twistedSmul (r := r) (V₀ := V₀) hθ hθG) := by
  refine dense_iff_closure_eq.2 ?_
  have h1 := Submodule.topologicalClosure_eq_top_iff (K := (twistedSmul (r := r) (V₀ := V₀)
    hθ hθG).range) |>.2 ((Submodule.eq_bot_iff _).2 fun g hg => ?_)
  · exact congrArg SetLike.coe h1
  · have h2 := (Submodule.mem_orthogonal _ _).1 hg (twistedSmul hθ hθG (twistedSmul hθ hθG g))
      ⟨_, rfl⟩
    have h3 : ⟪lpSmul V hθ g.1, lpSmul V hθ g.1⟫ = (0 : ℝ) := (inner_lpSmul hθ _ g.1).symm.trans h2
    exact (injective_iff_map_eq_zero _).1 (injective_twistedSmul hθ hθG hθ0) g
      (Subtype.ext (inner_self_eq_zero.1 h3))

end Products

/-- Products with functions and fields. -/
theorem twistedField_twistedSmul {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
    (hθ : IsBoundedCutoff e θ) (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) {B : M → V →L[ℝ] W}
    (hB : MemLp B ∞ (frameVolume e)) (hBr : IsTwistedField B r V₀ s W₀)
    (f : TwistedLp r V₀ 2 (frameVolume e)) :
    twistedField (frameVolume e) B hB hBr (twistedSmul hθ hθG f) =
      twistedSmul hθ hθG (twistedField (frameVolume e) B hB hBr f) :=
  Subtype.ext (Lp.ext (by
    filter_upwards [coeFn_twistedField hB hBr (twistedSmul hθ hθG f), coeFn_lpSmul hθ f.1,
      coeFn_lpSmul hθ (twistedField (frameVolume e) B hB hBr f).1, coeFn_twistedField hB hBr f]
      with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [h4, ← map_smul]
    exact congrArg (B x) h2))

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}
  {C : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hθ : IsBoundedCutoff e θ)
  (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x)

/-- **The deformation operator and functions.** -/
theorem deformationOperator_twistedJetSmul (J : TwistedJets (twistForm q) imaginaryForms he) :
    deformationOperator ht hA hm (twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG J) =
      twistedSmul hθ hθG (deformationOperator ht hA hm J) +
        twistedSymbol ht ht.isTwistedSymbol_deformationSymbol he hθ hθG
          (twistedValue (twistForm q) imaginaryForms he J) :=
  twistedOperator_twistedJetSmul ht ht.isTwistedSymbol_deformationSymbol hθ hθG
    (twistedField_twistedSmul hθ hθG hm _ _)

/-- The derivative of the perturbation and functions which commute with it at smooth forms. -/
theorem perturbationDeriv_twistedJetSmul (hP : ∀ {A a : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) (x : M),
      IsConnection I q A → IsConnection I q a →
        P.deriv A (fun k y => θ y • a k y) i x = θ x • P.deriv A a i x)
    (J K : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationDeriv P hA hC ht hd J
        (twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG K) =
      twistedSmul hθ hθG (perturbationDeriv P hA hC ht hd J K) := by
  have hc : Continuous (perturbationDeriv P hA hC ht hd) :=
    (LipschitzWith.of_dist_le_mul (K := perturbationBound P C) fun J J' => by
      simpa only [dist_eq_norm] using norm_perturbationDeriv_sub_le hA hC ht hd J J').continuous
  set S := twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG
  refine hd.induction_on₂ (p := fun J K : TwistedJets (twistForm q) imaginaryForms he =>
    perturbationDeriv P hA hC ht hd J (S K) =
      twistedSmul hθ hθG (perturbationDeriv P hA hC ht hd J K)) (isClosed_eq ?_ ?_)
    (fun w v => ?_) J K
  · exact (hc.comp continuous_fst).clm_apply (S.continuous.comp continuous_snd)
  · exact (twistedSmul hθ hθG).continuous.comp ((hc.comp continuous_fst).clm_apply continuous_snd)
  · have hw := isSmoothJet_smoothJet w
    have hv := isSmoothJet_smoothJet v
    have hv' := hv.twistedJetSmul ht ht.isIsometricAction_twistForm hθ hθG
    set J := smoothJet (twistForm q) imaginaryForms he w
    set K := smoothJet (twistForm q) imaginaryForms he v
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_perturbationDeriv (P := P) hA hC ht hd hw hv',
      coeFn_lpSmul hθ (perturbationDeriv P hA hC ht hd J K).1,
      coeFn_perturbationDeriv (P := P) hA hC ht hd hw hv] with x h1 h2 h3
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [h3]
    ext i : 1
    refine Fin.cases (smul_zero (θ x)).symm (fun i => ?_) i
    exact hP i x (hA.add hw.isConnection) hv.isConnection

/-- **The linearised equation and functions** which commute with the derivative of the
perturbation. -/
theorem sliceDeriv_twistedJetSmul (hP : ∀ {A a : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) (x : M),
      IsConnection I q A → IsConnection I q a →
        P.deriv A (fun k y => θ y • a k y) i x = θ x • P.deriv A a i x)
    (J K : TwistedJets (twistForm q) imaginaryForms he) :
    sliceDeriv P ht hA hm hC hd J
        (twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG K) =
      twistedSmul hθ hθG (sliceDeriv P ht hA hm hC hd J K) +
        twistedSymbol ht ht.isTwistedSymbol_deformationSymbol he hθ hθG
          (twistedValue (twistForm q) imaginaryForms he K) := by
  set S := twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG
  have hS : ∀ᵐ x ∂frameVolume e, ((S K).1.1 x).1 = θ x • (K.1.1 x).1 := by
    filter_upwards [coeFn_jetSmul he hθ K.1] with x hx using congrArg Prod.fst hx
  have h1 : bracketMap hC ht J (S K) = twistedSmul hθ hθG (bracketMap hC ht J K) :=
    Subtype.ext (Lp.ext (by
      filter_upwards [coeFn_bracketMap hC ht J (S K), coeFn_lpSmul hθ (bracketMap hC ht J K).1,
        coeFn_bracketMap hC ht J K, hS] with x h1 h2 h3 h4
      refine h1.trans (Eq.trans ?_ h2.symm)
      rw [h3, h4, map_smul]))
  have h2 : bracketMap hC ht (S K) J = twistedSmul hθ hθG (bracketMap hC ht K J) :=
    Subtype.ext (Lp.ext (by
      filter_upwards [coeFn_bracketMap hC ht (S K) J, coeFn_lpSmul hθ (bracketMap hC ht K J).1,
        coeFn_bracketMap hC ht K J, hS] with x h1 h2 h3 h4
      refine h1.trans (Eq.trans ?_ h2.symm)
      rw [h3, h4, map_smul, smul_apply]))
  simp only [sliceDeriv, add_apply, smul_apply, ContinuousLinearMap.flip_apply, map_add, map_smul]
  rw [deformationOperator_twistedJetSmul, h1, h2,
    perturbationDeriv_twistedJetSmul ht hA hC hd hθ hθG hP]
  abel

section Exponential

variable (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {δ : ℝ}

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] in
/-- The weight is a bounded function with bounded derivatives. -/
theorem IsExhaustion.isBoundedCutoff_exp (hτ : IsExhaustion e τ) (hδ : 0 ≤ δ) :
    IsBoundedCutoff e fun x => Real.exp (-(δ * τ x)) := by
  obtain ⟨c, hc⟩ := (hτ.isCompact_le 0).exists_bound_of_continuousOn
    hτ.contMDiff.continuous.continuousOn
  obtain ⟨B, hB⟩ := hτ.exists_bound
  have hc' : ∀ x, Real.exp (-(δ * τ x)) ≤ Real.exp (δ * |c|) := fun x => by
    rw [Real.exp_le_exp, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    rcases le_or_gt (τ x) 0 with hx | hx
    · exact (neg_le_abs _).trans ((hc x hx).trans (le_abs_self c))
    · linarith [abs_nonneg c]
  have h0 : 0 ≤ δ * |B| := mul_nonneg hδ (abs_nonneg B)
  refine ⟨(by fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-(δ * t))).comp_contMDiff hτ.contMDiff,
    Real.exp (δ * |c|) * (1 + δ * |B|), fun x => ⟨?_, fun i => ?_⟩⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact (hc' x).trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))
  · rw [hτ.frameDeriv_exp, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hδ]
    refine mul_le_mul (hc' x) ?_ (by positivity) (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left ((hB x i).trans (le_abs_self B)) hδ]

variable (hδ : 0 ≤ δ)

/-- Multiplication of twisted jets with the weight `exp (-δ τ)`. -/
def expJets (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ) :
    TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms he :=
  twistedJetSmul ht ht.isIsometricAction_twistForm he (hτ.isBoundedCutoff_exp hδ) fun g x => by
    rw [hτG]

/-- Multiplication of twisted forms with the weight `exp (-δ τ)`. -/
def expLp (q : G → ℍ[ℝ]) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hδ : 0 ≤ δ) : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedSmul (hτ.isBoundedCutoff_exp hδ) fun g x => by rw [hτG]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
theorem injective_expLp : Injective (expLp q hτ hτG hδ) :=
  injective_twistedSmul _ _ fun _ => (Real.exp_pos _).ne'

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
theorem denseRange_expLp : DenseRange (expLp q hτ hτG hδ) :=
  denseRange_twistedSmul _ _ fun _ => (Real.exp_pos _).ne'

theorem injective_expJets : Injective (expJets ht he hτ hτG hδ) :=
  (injective_iff_map_eq_zero _).2 fun J hJ => by
    have h1 : expLp q hτ hτG hδ (twistedValue (twistForm q) imaginaryForms he J) = 0 := by
      have h1 := congrArg (twistedValue (twistForm q) imaginaryForms he) hJ
      rw [map_zero] at h1
      exact (Subtype.ext (jetValue_jetSmul (hτ.isBoundedCutoff_exp hδ) J.1)).symm.trans h1
    have h2 := (injective_iff_map_eq_zero _).1 (injective_expLp hτ hτG hδ) _ h1
    exact Subtype.ext (injective_jetValue he (congrArg Subtype.val h2))

/-- The forms with a weight are dense: the smooth forms of compact support have one. -/
theorem denseRange_expJets : DenseRange (expJets ht he hτ hτG hδ) := by
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
    (Q := fun J => J ∈ closure (range (expJets ht he hτ hτG hδ))) isClosed_closure
    fun J w hw hwc hwr hJ => subset_closure ?_
  obtain ⟨R, hR⟩ := hwc.isCompact.exists_bound_of_continuousOn hτ.contMDiff.continuous.continuousOn
  have hθ : IsBoundedCutoff e fun x => Real.exp (δ * τ x) * stepCutoff R (τ x) :=
    isBoundedCutoff_of_hasCompactSupport he ((((by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      Real.exp (δ * t)).mul (contDiff_stepCutoff R)).comp_contMDiff hτ.contMDiff))
      (hτ.hasCompactSupport_comp (ψ := fun t => Real.exp (δ * t) * stepCutoff R t) (r := R + 1)
        fun t h => by rw [stepCutoff_eq_zero h, mul_zero])
  have hθG : ∀ (g : G) (x : M), Real.exp (δ * τ (g • x)) * stepCutoff R (τ (g • x)) =
      Real.exp (δ * τ x) * stepCutoff R (τ x) := fun g x => by rw [hτG]
  have h1 := ((⟨hw, hwr, hJ⟩ : IsSmoothJet J w).twistedJetSmul ht ht.isIsometricAction_twistForm hθ
    hθG).twistedJetSmul ht ht.isIsometricAction_twistForm (hτ.isBoundedCutoff_exp hδ)
      fun g x => by rw [hτG]
  have h2 : (fun x => Real.exp (-(δ * τ x)) • (Real.exp (δ * τ x) * stepCutoff R (τ x)) • w x) =
      w := funext fun x => by
    by_cases hx : w x = 0
    · rw [hx, smul_zero, smul_zero]
    · rw [stepCutoff_eq_one ((le_abs_self _).trans (hR x (subset_tsupport _ hx))), mul_one,
        smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  rw [h2] at h1
  exact ⟨twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG J,
    Subtype.ext (Subtype.ext (Lp.ext (by
      filter_upwards [h1.ae_eq, hJ] with x h3 h4 using h3.trans h4.symm)))⟩

/-- **The linearised equation and the weight.** -/
theorem sliceDeriv_expJets (hP : ∀ {A a : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) (x : M),
      IsConnection I q A → IsConnection I q a → P.deriv A (fun k y =>
        Real.exp (-(δ * τ y)) • a k y) i x = Real.exp (-(δ * τ x)) • P.deriv A a i x)
    (J K : TwistedJets (twistForm q) imaginaryForms he) :
    sliceDeriv P ht hA hm hC hd J (expJets ht he hτ hτG hδ K) =
      expLp q hτ hτG hδ (sliceDeriv P ht hA hm hC hd J K +
        weightTerm ht he hτ hτG (-δ) (twistedValue (twistForm q) imaginaryForms he K)) := by
  set f := twistedValue (twistForm q) imaginaryForms he K
  have h1 : twistedSymbol ht ht.isTwistedSymbol_deformationSymbol he (hτ.isBoundedCutoff_exp hδ)
      (fun g x => by rw [hτG]) f =
        expLp q hτ hτG hδ (weightTerm ht he hτ hτG (-δ) f) := Subtype.ext (Lp.ext (by
    filter_upwards [coeFn_twistedField (memLp_top_symbolAt he (hτ.isBoundedCutoff_exp hδ)
        deformationSymbol) (isTwistedField_symbolAt ht ht.isTwistedSymbol_deformationSymbol
          (hτ.isBoundedCutoff_exp hδ).contMDiff fun g x => by rw [hτG]) f,
      coeFn_lpSmul (hτ.isBoundedCutoff_exp hδ) (weightTerm ht he hτ hτG (-δ) f).1,
      coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol (-δ))
        (hτ.isTwistedField_weight ht hτG (-δ)) f] with x h1 h2 h3
    refine h1.trans (Eq.trans ?_ h2.symm)
    have h4 : (weightTerm ht he hτ hτG (-δ) f).1 x =
      (-δ • symbolAt e deformationSymbol τ x) (f.1 x) := h3
    rw [h4]
    simp only [symbolAt, hτ.frameDeriv_exp, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ring))
  rw [map_add, ← h1]
  exact sliceDeriv_twistedJetSmul ht hA hm hC hd _ _ hP J K

end Exponential

end FurtherProofs.PropertyP
