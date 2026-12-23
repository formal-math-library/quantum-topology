/-
Solutions of the perturbed equation of anti-self-duality near a connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SliceSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Solutions near a connection

Let the constants of the estimates at the connection `A` be at most `T`.  Solutions of the perturbed
equation within a distance which depends on `T` only are carried by gauge transformations to the sum
of `A` and a small form of class `L²_1` in the slice through `A`.

## Main definitions

* `FurtherProofs.PropertyP.IsSliceBound he P A T`: the constants at `A` are at most `T`.
* `FurtherProofs.PropertyP.sliceRadius T η`: the distance.

## Main results

* `FurtherProofs.PropertyP.IsSliceBound.exists_sliceMap_eq`: the form in the slice.
* `FurtherProofs.PropertyP.IsSliceBound.isGaugeEquivalent`: if the slice contains only one small
  solution, all solutions near `A` are equivalent to it.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The constant of the elliptic estimate for deformation operators with constants at most `T`. -/
def ellipticBound (T : ℝ≥0) : ℝ≥0 :=
  (diracConstant deformationSymbol T).toNNReal * (1 + T)

/-- The distance within which solutions are transforms of forms in the slice with norm at
most `η`. -/
def sliceRadius (T η : ℝ≥0) : ℝ≥0 := min 1 η / (512 * (1 + T + ellipticBound T) ^ 6)

theorem sliceRadius_pos (T : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) : 0 < sliceRadius T η :=
  div_pos (lt_min one_pos hη) (by positivity)

/-- The arithmetic of the radius. -/
private theorem exists_radius (T : ℝ≥0) {η C B : ℝ≥0} (hη : 0 < η) (hC : C ≤ T) (hB : B ≤ T) :
    ∃ δ : ℝ≥0, sliceRadius T η ≤ δ ∧ C * ellipticBound T * (sliceRadius T η +
        (4 * B + 6 * T * T + 1) * sliceRadius T η + 2 * δ ^ 2 + 2 * 0 * δ) < δ ∧
      ellipticBound T * (sliceRadius T η + 4 * B * sliceRadius T η + 2 * δ ^ 2 +
        sliceRadius T η) ≤ η := by
  set F := ellipticBound T
  set S := 1 + T + F with hS
  have hr : sliceRadius T η * (512 * S ^ 6) = min 1 η := div_mul_cancel₀ _ (by positivity)
  have hr0 := sliceRadius_pos T hη
  set r := sliceRadius T η
  have hm : (r : ℝ) * (512 * S ^ 6) ≤ 1 ∧ (r : ℝ) * (512 * S ^ 6) ≤ η := by
    constructor
    · exact_mod_cast hr.trans_le (min_le_left _ _)
    · exact_mod_cast hr.trans_le (min_le_right _ _)
  have hS1 : (1 : ℝ) ≤ S := by
    rw [hS]
    push_cast
    linarith [T.coe_nonneg, F.coe_nonneg]
  have hFS : (F : ℝ) ≤ S := by
    rw [hS]
    push_cast
    linarith [T.coe_nonneg]
  have hTS : (T : ℝ) ≤ S := by
    rw [hS]
    push_cast
    linarith [F.coe_nonneg]
  have hC' : (C : ℝ) ≤ S := (NNReal.coe_le_coe.2 hC).trans hTS
  have hB' : (B : ℝ) ≤ S := (NNReal.coe_le_coe.2 hB).trans hTS
  have hr0' : (0 : ℝ) < r := hr0
  have hδ : (0 : ℝ) < 32 * S ^ 4 * r := by positivity
  have h1 : (S : ℝ) ^ 2 * (2 * (32 * S ^ 4 * r) ^ 2) ≤ 1 / 8 * (32 * S ^ 4 * r) := by
    have h2 : (S : ℝ) ^ 2 * (2 * (32 * S ^ 4 * r) ^ 2) =
        r * (512 * S ^ 6) * (1 / 8 * (32 * S ^ 4 * r)) := by ring
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) hm.1
  refine ⟨32 * S ^ 4 * r, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [one_le_pow₀ hS1 (n := 4)]
  · rw [← NNReal.coe_lt_coe]
    push_cast
    calc (C * F * (r + (4 * B + 6 * T * T + 1) * r + 2 * (32 * S ^ 4 * r) ^ 2 +
          2 * 0 * (32 * S ^ 4 * r)) : ℝ)
        ≤ S * S * (12 * S ^ 2 * r + 2 * (32 * S ^ 4 * r) ^ 2) := by
          have h3 : ((4 * B + 6 * T * T + 2 : ℝ)) ≤ 12 * S ^ 2 := by
            nlinarith [T.coe_nonneg]
          have h4 : (r : ℝ) + (4 * B + 6 * T * T + 1) * r + 2 * (32 * S ^ 4 * r) ^ 2 +
              2 * 0 * (32 * S ^ 4 * r) ≤ 12 * S ^ 2 * r + 2 * (32 * S ^ 4 * r) ^ 2 := by
            nlinarith
          gcongr
      _ = 12 / 32 * (32 * S ^ 4 * r) + S ^ 2 * (2 * (32 * S ^ 4 * r) ^ 2) := by ring
      _ < 32 * S ^ 4 * r := by linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    have h5 := one_le_pow₀ hS1 (n := 2)
    calc (F * (r + 4 * B * r + 2 * (32 * S ^ 4 * r) ^ 2 + r) : ℝ)
        ≤ S ^ 2 * (6 * S ^ 2 * r + 2 * (32 * S ^ 4 * r) ^ 2) := by
          have h3 : (r : ℝ) + 4 * B * r + 2 * (32 * S ^ 4 * r) ^ 2 + r ≤
              6 * S ^ 2 * r + 2 * (32 * S ^ 4 * r) ^ 2 := by
            have h6 : (2 + 4 * B : ℝ) * r ≤ 6 * S ^ 2 * r := by
              gcongr
              nlinarith
            linarith
          have h4 : (F : ℝ) ≤ S ^ 2 := by nlinarith
          gcongr
      _ = 6 / 32 * (32 * S ^ 4 * r) + S ^ 2 * (2 * (32 * S ^ 4 * r) ^ 2) := by ring
      _ ≤ 32 * S ^ 4 * r := by linarith
      _ ≤ r * (512 * S ^ 6) := by
          have h6 : (S : ℝ) ^ 4 * r * 1 ≤ S ^ 4 * r * S ^ 2 := by gcongr
          nlinarith [show (0 : ℝ) ≤ S ^ 4 * r by positivity]
      _ ≤ η := hm.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A₀ A : Fin 4 → M → ℍ[ℝ]} {C T : ℝ≥0}

/-- Weak transforms by a smooth form are gauge equivalent. -/
theorem IsWeakTransform.isGaugeEquivalent [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {b w : M → FormSpace} {u : M → ℍ[ℝ]} (h : IsWeakTransform he q A₀ A b u)
    (ht : IsTwist e q) (hA₀ : IsConnection I q A₀) (hA : IsConnection I q A)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hbw : b =ᵐ[frameVolume e] w) :
    IsGaugeEquivalent e q A₀ (A + components w) := by
  have hw' : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => w x i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff hw
  have h1 : IsWeakGauge he q A₀ (A + components w) u := by
    have h2 : ∀ i, (fun x => u x * (A i x + b x i) - A₀ i x * u x) =ᵐ[frameVolume e]
        fun x => u x * (A + components w) i x - A₀ i x * u x := fun i => by
      filter_upwards [hbw] with x hx
      rw [hx]
      rfl
    refine ⟨h.isWeakGauge.norm_eq_one, h.isWeakGauge.smul_mul, h.isWeakGauge.isLocalJet.memLp,
      fun i K hK => (h.isWeakGauge.isLocalJet.memLp_deriv i K hK).ae_eq (ae_restrict_of_ae (h2 i)),
      fun i => (h.isWeakGauge.isLocalJet.isWeakFrameDeriv i).congr (ae_eq_refl _) (h2 i)⟩
  obtain ⟨v, hv, -, hvA⟩ := h1.exists_mem_gaugeGroup ht (fun i => (hA₀ i).1)
    fun i => (hA i).1.add (hw' i)
  exact ⟨v, hv, hvA⟩

/-- The trivial gauge transformation carries a connection to its sum with the difference. -/
theorem isWeakTransform_toForm [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) (hA₀ : IsConnection I q A₀) (hA : IsConnection I q A)
    (h : eLpNorm (toForm (A₀ - A)) 2 (frameVolume e) < ⊤) :
    IsWeakTransform he q A₀ A (toForm (A₀ - A)) 1 := by
  have h1 := hA₀.sub hA
  have h2 : (fun i x => A i x + toForm (A₀ - A) x i) = A₀ := by
    funext i x
    exact add_sub_cancel _ _
  have hc : Continuous (toForm (A₀ - A)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (h1 i).1.continuous)
  have h3 := isWeakTransform_one (A := A) he (b := toForm (A₀ - A)) ⟨hc.aestronglyMeasurable, h⟩
    ⟨fun x i => (h1 i).2.1 x, fun g x => by
      ext i : 1
      exact (h1 i).2.2 g x⟩
  rwa [h2] at h3

/-- The equation at the connection `A`. -/
theorem sliceEquation_zero (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (A : Fin 4 → M → ℍ[ℝ]) :
    sliceEquation he P A 0 = selfDualForm (selfDualCurvature he A + P.toFun A) := by
  have h1 : A + components (0 : M → FormSpace) = A := add_zero A
  have h2 : ∀ i, components (0 : M → FormSpace) i = fun _ => 0 := fun i => rfl
  funext x
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [sliceEquation, selfDualForm, covDivergence, h2, frameDeriv_fun_const, Ring.lie_def]
  · simp only [sliceEquation, selfDualForm, Fin.cons_succ, h1]
    rfl

/-- **The constants of the estimates at the connection `A`** are at most `T`. -/
structure IsSliceBound (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (A : Fin 4 → M → ℍ[ℝ]) (T : ℝ≥0) : Prop where
  structureFunction_le (x : M) (i j k : Fin 4) : |structureFunction he i j k x| ≤ T
  potential_le (x : M) : ‖deformationPotential he A x‖ ≤ T
  curvature_le (i : Fin 3) (x : M) : ‖selfDualCurvature he A i x‖ ≤ T
  hasGap : HasGap (I := I) e q A T
  bound_le : P.majorant.bound ≤ T

namespace IsSliceBound

variable (h : IsSliceBound he P A T)

include h

/-- The bracket with the curvature. -/
theorem eLpNorm_curvatureBracket_le {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (hηζ : eLpNorm η 2 (frameVolume e) ≤ T * eLpNorm ζ 2 (frameVolume e)) :
    eLpNorm (curvatureBracket he A η) 2 (frameVolume e) ≤
      (6 * T * T : ℝ≥0) * eLpNorm ζ 2 (frameVolume e) := by
  have h1 : eLpNorm (curvatureBracket he A η) 2 (frameVolume e) ≤
      (6 * T : ℝ≥0) * eLpNorm η 2 (frameVolume e) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := η) (c := 6 * T)
      (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2)
    have h2 : ∀ i, ‖⁅selfDualCurvature he A i x, η x⁆‖ ≤ 2 * T * ‖η x‖ := fun i =>
      (norm_lie_le _ _).trans (by gcongr; exact h.curvature_le i x)
    refine (norm_le_sum_norm _).trans ?_
    rw [Fin.sum_univ_succ]
    refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h2 i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      coe_nnnorm]
    push_cast
    ring
  rw [ENNReal.coe_mul (6 * T) T, mul_assoc]
  exact h1.trans (mul_le_mul' le_rfl hηζ)

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G]

/-- **The elliptic estimate.** -/
theorem norm_le {τ : M → ℝ} (hτ : IsExhaustion e τ) (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    ‖J‖ ≤ ellipticBound T * (‖deformationOperator ht hA hm J‖ + ‖jetValue he FormSpace J.1‖) := by
  set B := fieldMulL (frameVolume e) _ hm
  have h1 : ‖B‖ ≤ T := ContinuousLinearMap.opNorm_le_bound _ T.2 fun f =>
    norm_fieldMulL_apply_le hm f (ae_of_all _ fun x _ => h.potential_le x)
  have h2 : (deformationOperator ht hA hm J).1 = diracOperator he deformationSymbol 0 J.1 +
      B (jetValue he FormSpace J.1) := coe_twistedOperator ht ht.isTwistedSymbol_deformationSymbol J
  refine (norm_le_diracOperator hτ isDiracSymbol_deformationSymbol h.structureFunction_le B
    J.1).trans ?_
  rw [norm_eq_norm_coe, h2, ← diracOperator_eq_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [ellipticBound, NNReal.coe_mul, Real.coe_toNNReal _ (diracConstant_pos _ _).le]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (diracConstant_pos _ _).le

/-- **Solutions near `A`** are transforms of small forms in the slice which solve the equation. -/
theorem exists_sliceMap_eq (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
    (hCT : C ≤ T) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {η : ℝ≥0}
    (hη : 0 < η) (hκ : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2
      (frameVolume e) ≤ sliceRadius T η)
    (hA₀ : IsLimitSolution he P A₀) {b₀ : M → FormSpace} {u₀ : M → ℍ[ℝ]}
    (h₀ : IsWeakTransform he q A₀ A b₀ u₀) (h2 : eLpNorm b₀ 2 (frameVolume e) ≤ sliceRadius T η)
    (h4 : eLpNorm b₀ 4 (frameVolume e) ≤ sliceRadius T η) :
    ∃ (J : TwistedJets (twistForm q) imaginaryForms he) (b : M → FormSpace) (u : M → ℍ[ℝ]),
      ‖J‖ ≤ η ∧ (fun x => (J.1.1 x).1) =ᵐ[frameVolume e] b ∧ IsWeakTransform he q A₀ A b u ∧
      IsCoclosed e q A b ∧ (sliceMap P ht hA hm hC hd J).1 =ᵐ[frameVolume e]
        fun x => -selfDualForm (selfDualCurvature he A + P.toFun A) x := by
  obtain ⟨δ, hrδ, hδ, hδη⟩ := exists_radius T hη hCT h.bound_le
  have hell : ∀ J : TwistedJets (twistForm q) imaginaryForms he, ‖J‖ₑ ≤ ellipticBound T *
      (‖deformationOperator ht hA hm J‖ₑ + ‖jetValue he FormSpace J.1‖ₑ) := fun J => by
    have h1 := h.norm_le hτ ht hA hm J
    simp only [← coe_nnnorm] at h1
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h1
  obtain ⟨J, b, u, hJ, hbu, hbc, hb2, hb4, hD, hsol⟩ :=
    FurtherProofs.PropertyP.exists_sliceMap_eq ht hχ hτ h.structureFunction_le hA hm hC hd
      h.hasGap h.curvature_le (K := C * ellipticBound T) (N := 6 * T * T) (ν := 0)
      (κ := sliceRadius T η) (δ := δ) (ε := sliceRadius T η) (fun J => by
        rw [ENNReal.coe_mul, mul_assoc]
        exact (hC J).trans (mul_le_mul' le_rfl (hell J)))
      (fun η ζ _ hηζ => by simpa using h.eLpNorm_curvatureBracket_le hηζ) hκ hδ hA₀ h₀ h2
      (h4.trans (ENNReal.coe_le_coe.2 hrδ))
  refine ⟨J, b, u, ?_, hJ, hbu, hbc, hsol⟩
  have h5 : ‖jetValue he FormSpace J.1‖ₑ ≤ sliceRadius T η :=
    ((Lp.enorm_def _).trans (eLpNorm_congr_ae ((coeFn_jetValue he J.1).trans hJ))).trans_le
      (hb2.trans h2)
  have h6 := (hell J).trans (mul_le_mul' le_rfl (add_le_add hD h5))
  rw [enorm_eq_nnnorm] at h6
  exact_mod_cast (show ‖J‖₊ ≤ η from (by exact_mod_cast h6 : ‖J‖₊ ≤ _).trans hδη)

/-- **Solutions near `A` are equivalent to the solution in the slice**, if there is only one. -/
theorem isGaugeEquivalent (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
    (hCT : C ≤ T) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {η : ℝ≥0}
    (hη : 0 < η) {J₀ : TwistedJets (twistForm q) imaginaryForms he} {w₀ : M → FormSpace}
    (hw₀ : IsSmoothJet J₀ w₀) (hJ₀ : ‖J₀‖ ≤ η) (hsol : sliceEquation he P A w₀ = 0)
    (hinj : InjOn (sliceMap P ht hA hm hC hd) {J | ‖J‖ ≤ η})
    (hκ : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤
      sliceRadius T η) (hA₀ : IsSolution he P A₀)
    (h2 : eLpNorm (toForm (A₀ - A)) 2 (frameVolume e) ≤ sliceRadius T η)
    (h4 : eLpNorm (toForm (A₀ - A)) 4 (frameVolume e) ≤ sliceRadius T η) :
    IsGaugeEquivalent e q A₀ (A + components w₀) := by
  obtain ⟨J, b, u, hJ, hJb, hbu, -, hJs⟩ := h.exists_sliceMap_eq ht hχ hτ hA hm hC hCT hd hη hκ
    hA₀.isLimitSolution (isWeakTransform_toForm he hA₀.isConnection hA
      (h2.trans_lt ENNReal.coe_lt_top)) h2 h4
  have h8 : J = J₀ := hinj hJ hJ₀ (Subtype.ext (Lp.ext (hJs.trans (EventuallyEq.symm ?_))))
  · refine hbu.isGaugeEquivalent ht hA₀.isConnection hA hw₀.contMDiff (hJb.symm.trans ?_)
    filter_upwards [hw₀.ae_eq] with x hx
    rw [h8, hx]
  · filter_upwards [coeFn_sliceMap (P := P) ht hA hm hC hd hw₀] with x hx
    rw [hx, hsol, sliceEquation_zero, Pi.zero_apply, zero_sub]

end IsSliceBound

end FurtherProofs.PropertyP
