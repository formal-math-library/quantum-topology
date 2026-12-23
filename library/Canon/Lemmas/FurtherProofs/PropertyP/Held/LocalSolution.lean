/-
The solution with insertions near one which is regular with a weight.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NearSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceChart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SliceSolutions

/-!
# The solution with insertions near a regular one

Let a connection solve the equation of anti-self-duality without perturbation and the conditions of
insertions, and let the linearised problem with the weight `exp (δ τ)` be invertible.  For small
perturbations on the ends there is exactly one solution with insertions near it, up to gauge
transformations.

## Main definition

* `FurtherProofs.PropertyP.Perturbation.IsSmallAt`: small perturbations on the ends.

## Main result

* `FurtherProofs.PropertyP.exists_insertion_of_weight`: the solution.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {τ : M → ℝ} {δ : ℝ}
  {A₀ A : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)

variable (δ) in
/-- **Small perturbations on the ends**: terms of the slices whose values and derivatives at the
connection `A` are at most `r`, the values with the weight `exp (δ τ)`, and for which the linearised
equation has the index of that with the weight. -/
structure Perturbation.IsSmallAt (P : Perturbation (I := I) e q) (b r : ℝ≥0) : Prop where
  isTermOver : P.IsTermOver τ
  bound_le : P.majorant.bound ≤ b
  norm_deriv_le : ‖perturbationDeriv P hA hK₀ ht hd 0‖ ≤ r
  isFredholm : IsFredholm (sliceDeriv P ht hA hm hK₀ hd 0)
  index_eq : (sliceDeriv P ht hA hm hK₀ hd 0).toLinearMap.index =
    (weightedDeformation ht hA hm hτ hτG δ).toLinearMap.index
  eLpNorm_le : eLpNorm (fun y => Real.exp (δ * τ y) • selfDualForm (P.toFun A) y) 2
    (frameVolume e) ≤ r

variable {ht hA hm hK₀ hd hτ hτG} in
theorem Perturbation.IsSmallAt.mono {P : Perturbation (I := I) e q} {b r r' : ℝ≥0}
    (h : P.IsSmallAt δ ht hA hm hK₀ hd hτ hτG b r) (hr : r ≤ r') :
    P.IsSmallAt δ ht hA hm hK₀ hd hτ hτG b r' :=
  { h with
    norm_deriv_le := h.norm_deriv_le.trans hr
    eLpNorm_le := h.eLpNorm_le.trans (ENNReal.coe_le_coe.2 hr) }

variable {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ} {x : ι → M}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ} (hδ : 0 ≤ δ)

/-- **The solution with insertions near one which is regular with a weight**, for small
perturbations on the ends. -/
theorem exists_insertion_of_weight (hE : finrank ℝ E = 4) (hτt : HasTranslations e τ) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (hC : C.IsAdmissible (0 : Perturbation (I := I) e q))
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hAx : (A, x) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀)
    (hgap : ∃ C, HasGap (I := I) e q A C)
    (hl : IsInsertionLinearization 0 C A x (deformationOperator ht hA hm) l)
    (hT : (weightedProblem l (C.derivPoints q A x) ht hA hm hτ hτG hδ).IsInvertible) (b : ℝ≥0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ η : ℝ≥0, 0 < η → η ≤ r → ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ η ∧
      ∀ P : Perturbation (I := I) e q, C.IsAdmissible P →
        P.IsSmallAt δ ht hA hm hK₀ hd hτ hτG b ε →
      IsConditionChart he P C A (fun v i => frameShift e (x i) (v i)) l (C.derivPoints q A x) η ∧
      ∃ (J : TwistedJets (twistForm q) imaginaryForms he) (w : M → FormSpace) (v : ι → ℍ[ℝ]),
        (IsSmoothJet J w ∧ ‖J‖ ≤ η ∧ ‖v‖ ≤ η ∧ sliceEquation he P A w = 0 ∧
          (A + components w, fun i => frameShift e (x i) (v i)) ∈ insertionsNear he P C A₀) ∧
        ∀ y ∈ insertionsNear he P C A₀, ∀ B, ∀ v' : ι → ℍ[ℝ], IsGaugeEquivalent e q y.1 B →
          ‖v'‖ ≤ ε → (y.2 = fun i => frameShift e (x i) (v' i)) →
          eLpNorm (toForm (B - A)) 2 (frameVolume e) ≤ ε →
          eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ ε →
          IsGaugeEquivalent e q y.1 (A + components w) ∧
            y.2 = fun i => frameShift e (x i) (v i) := by
  have := FiniteDimensional.complexToReal Φ
  have hA0 : ∀ y i, selfDualCurvature he A i y = 0 := fun y i =>
    (add_zero _).symm.trans (hAx.1.1.selfDualCurvature_add i y)
  have hAP : ∀ P : Perturbation (I := I) e q, selfDualCurvature he A + P.toFun A = P.toFun A :=
    fun P => by
      ext1 i
      funext y
      exact (congrArg (· + P.toFun A i y) (hA0 y i)).trans (zero_add _)
  obtain ⟨r₀, hr₀, hr⟩ := exists_isConditionChart_of_weight ht hA hm hK₀ hd hτ hτG hδ hA0 hC hrun
    hAx.2.1 hAx.2.2 hl hT b
  -- the constants of the slices
  obtain ⟨N, hN⟩ := hτt.exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨T₀, hT₀, hTs⟩ : ∃ T₀ : ℝ≥0, K₀ ≤ T₀ ∧ ∀ P : Perturbation (I := I) e q,
      P.majorant.bound ≤ b → IsSliceBound he P A T₀ := by
    obtain ⟨C, hC⟩ := hgap
    obtain ⟨T₀, -, hT₀⟩ := (⟨(), A, hAx.1.1, hAx.1.2⟩ : SolutionSpace he (fun _ : Unit => 0)
      A₀).exists_isSliceBound ⟨N, hN⟩ hA₀ hC b
    exact ⟨T₀ + K₀, le_add_self, fun P hP => (hT₀ P hP).mono le_self_add⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ≥0, ∀ y, Real.exp (-(δ * τ y)) ≤ c₁ := by
    obtain ⟨-, b, hb⟩ := hτ.isBoundedCutoff_exp hδ
    exact ⟨b.toNNReal, fun y => (le_abs_self _).trans ((hb y).1.trans (Real.le_coe_toNNReal b))⟩
  refine ⟨r₀, hr₀, fun η hη hηr => ?_⟩
  obtain ⟨ε', hε', hsol⟩ := hr η hη hηr
  -- the radius
  have hlim : ∀ {f : ℝ≥0 → ℝ} {b : ℝ}, Continuous f → f 0 = 0 → 0 < b →
      ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), f r ≤ b := fun hf h0 hb =>
    ((hf.tendsto' 0 0 h0).eventually_le_const hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨⟨⟨hεη, hεε⟩, hεT⟩, hεT'⟩, hε⟩ := ((((hlim (f := (↑)) (by fun_prop) rfl
    (NNReal.coe_pos.2 hη)).and (hlim (f := (↑)) (by fun_prop) rfl (NNReal.coe_pos.2 hε'))).and
    (hlim (f := (↑)) (by fun_prop) rfl (NNReal.coe_pos.2 (sliceRadius_pos T₀ hη)))).and
    (hlim (f := fun r => c₁ * r) (by fun_prop) (by simp)
      (NNReal.coe_pos.2 (sliceRadius_pos T₀ hη)))).and self_mem_nhdsWithin |>.exists
  refine ⟨ε, hε, hεη, fun P hCP hP => ?_⟩
  -- the error
  have hPm : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤
      sliceRadius T₀ η := by
    have h1 : ∀ y, ‖selfDualForm (P.toFun A) y‖₊ ≤
        c₁ * ‖Real.exp (δ * τ y) • selfDualForm (P.toFun A) y‖₊ := fun y => by
      have h2 : (1 : ℝ) ≤ c₁ * Real.exp (δ * τ y) := by
        have h3 := mul_le_mul_of_nonneg_right (hc₁ y) (Real.exp_pos (δ * τ y)).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) h2
    rw [hAP]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ h1) 2).trans ?_
    refine (mul_le_mul_right hP.eLpNorm_le (c₁ : ℝ≥0∞)).trans ?_
    exact_mod_cast hεT'
  have hF : MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) := by
    refine ⟨(continuous_selfDualForm fun i => ?_).aestronglyMeasurable,
      hPm.trans_lt ENNReal.coe_lt_top⟩
    rw [hAP]
    exact (P.contMDiff i hA).continuous
  have hsol' := hsol P hCP hP.isTermOver hP.bound_le (hP.norm_deriv_le.trans
    ((NNReal.coe_le_coe.1 hεη).trans hηr)) hP.isFredholm (hP.index_eq.trans (index_of_border hT))
  have hreg : ∀ J : TwistedJets (twistForm q) imaginaryForms he, ‖J‖ ≤ η →
      sliceMap P ht hA hm hK₀ hd J = -errorForm ht hA hF →
        ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K := fun J _ hJ =>
    hτt.exists_isSmoothJet hτ hS hE ht hA (hTs P hP.bound_le) hK₀ hd (R := 0) (L := 0)
      (fun y _ => by
        have h1 : selfDualForm (selfDualCurvature he A) y = 0 := PiLp.ext (Fin.cases rfl (hA0 y))
        rw [h1, norm_zero]) (by
        rw [hJ]
        filter_upwards [Lp.coeFn_neg hF.toLp, hF.coeFn_toLp] with x h2 h3
        exact h2.trans (congrArg Neg.neg h3))
  obtain ⟨J, w, v, hJ, huniq⟩ := exists_insertion_of_slice ht hK₀ hd hN hτ hχ hA₀ hA hAx.1.2
    hAx.1.1.integrable hm (hTs P hP.bound_le) hT₀ hη hCP (fun _ hv => hsol'.1.mem_domain hv) hF hPm
    hreg (hsol'.2 hF (fun J hJ h => (hreg J hJ h).imp fun _ h => h.1) (by
      rw [hAP]
      exact hP.eLpNorm_le.trans (by exact_mod_cast hεε)))
  have h5 : (ε : ℝ≥0∞) ≤ sliceRadius T₀ η := by exact_mod_cast hεT
  exact ⟨hsol'.1, J, w, v, hJ, fun y hy B v' hB hv hyv h2 h4 =>
    huniq y hy B v' hB (hv.trans hεη) hyv (h2.trans h5) (h4.trans h5)⟩

end FurtherProofs.PropertyP
