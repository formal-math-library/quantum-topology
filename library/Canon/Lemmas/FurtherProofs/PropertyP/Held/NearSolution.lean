/-
Solutions with insertions near one which is regular with a weight.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Conditions
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NearConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Held.RelativeSign
import Canon.Lemmas.FurtherProofs.PropertyP.Held.WeightedDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ConditionModel

/-!
# Solutions near one which is regular with a weight

Let a connection solve the equation of anti-self-duality without perturbation and the conditions of
insertions, and let the linearised problem with the weight `exp (δ τ)` be invertible.  For small
perturbations which are terms of the slices on the ends there is exactly one solution near it in the
slice, if the values of the perturbation at the connection are small with the weight.

## Main definitions

* `FurtherProofs.PropertyP.weightedProblem`: the linearised problem with the weight.
* `FurtherProofs.PropertyP.weightedSign`: its sign.

## Main results

* `FurtherProofs.PropertyP.exists_isConditionChart_of_weight`: the solution.
* `FurtherProofs.PropertyP.IsConditionChart.isConjugateNear`: the linearised problem there.
* `FurtherProofs.PropertyP.IsConjugateNear.relSign_eq_mul`: relative signs.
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
  {τ : M → ℝ} {δ : ℝ} {P : Perturbation (I := I) e q} [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [Fintype G] {A : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {x : ι → M}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {m : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ)

variable (l m) in
/-- **The linearised equation and conditions with the weight** `exp (δ τ)`: the conjugate of the
linearised problem without perturbation with this function. -/
def weightedProblem : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ) :=
  border (weightedDeformation ht hA hm hτ hτG δ) (l ∘L expJets ht he hτ hτG hδ) m

variable (l m) in
/-- **The sign of the linearised problem with the weight**, which is almost complex linear. -/
def weightedSign {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) : ℤ :=
  complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
    (weightedProblem l m ht hA hm hτ hτG hδ)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The constant of the linearised equation for bounded perturbations. -/
theorem sliceBound_le {b : ℝ≥0} (hP : P.majorant.bound ≤ b) :
    (sliceBound P K₀ : ℝ) ≤ 32 * K₀ ^ 2 + (4 * b + (4 * b * K₀) ^ 2) := by
  have h1 : sliceBound P K₀ ≤ 32 * K₀ ^ 2 + (4 * b + (4 * b * K₀) ^ 2) := by
    rw [sliceBound, perturbationBound]
    gcongr
  exact_mod_cast h1

/-- **Linearisations at solutions near `A`** have conjugates near that at `A`. -/
theorem IsConditionChart.isConjugateNear {ψ : (ι → ℍ[ℝ]) → ι → M} {η : ℝ≥0}
    (hψ : IsConditionChart he P C A ψ l m η) (hC : C.IsAdmissible P) (hP : P.IsTermOver τ)
    {D₁ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} {θ : ℝ}
    (hθ : ‖sliceDeriv P ht hA hm hK₀ hd 0 + weightTerm ht he hτ hτG (-δ) ∘L
      twistedValue (twistForm q) imaginaryForms he - D₁‖ ≤ θ)
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hw : IsSmoothJet J w)
    (h0 : sliceEquation he P A w = 0) (hJ : ‖J‖ ≤ η)
    (hm' : MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e)) {v : ι → ℍ[ℝ]}
    (hv : ‖v‖ ≤ η) {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {l' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
    (h : IsInsertionLinearization P C (A + components w) (ψ v) D l') :
    IsConjugateNear (sliceDeriv P ht hA hm hK₀ hd 0) D₁ (expJets ht he hτ hτG hδ)
      (expLp q hτ hτG hδ) (weightTerm ht he hτ hτG (-δ) ∘L
        twistedValue (twistForm q) imaginaryForms he) l m (θ + sliceBound P K₀ * η) D l'
      (C.derivPoints q (A + components w) (ψ v)) := by
  have hB := hA.add hw.isConnection
  have hD := (isLinearization_sliceDeriv ht hB hm' hK₀ hd).eq hd h.isLinearization
  refine ⟨hD ▸ sliceDeriv_add_mem_weightedOperators ht hA hm hK₀ hd hP hτ hτG hδ hw hm', ?_,
    fun K ξ hK => ?_⟩
  · have h1 := (norm_sliceDeriv_add_sub_le ht hA hm hK₀ hd hw hm').trans
      (mul_le_mul_of_nonneg_left hJ (NNReal.coe_nonneg (sliceBound P K₀)))
    rw [hD] at h1
    refine (norm_add_le_of_le hθ h1).trans_eq' (congrArg norm ?_)
    abel
  · obtain ⟨u, hu⟩ := exists_hasValueOn ht hB hm' hK₀ hd hC h.isLinearization hK
    rw [h.eq_derivForm hK hu]
    exact hψ.norm_deriv_sub_le hw h0 hm' hJ hv h.isLinearization hK hu ξ

/-- **The relative sign of the linearised problems** at solutions near two connections `A` and `A'`
is the product of the signs of the problems with the weight. -/
theorem IsConjugateNear.relSign_eq_mul [FiniteDimensional ℂ Φ] {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hP : P.IsTermOver τ) {A' : Fin 4 → M → ℍ[ℝ]}
    (hA' : IsConnection I q A') (hm' : MemLp (deformationPotential he A') ∞ (frameVolume e))
    (hn : IsNear e A' A)
    (hF : IsFredholm (sliceDeriv P ht hA hm hK₀ hd 0))
    (hi : (sliceDeriv P ht hA hm hK₀ hd 0).toLinearMap.index =
      (finrank ℝ (ι → ℍ[ℝ] × Φ) : ℤ) - finrank ℝ (ι → ℍ[ℝ])) {c θ : ℝ} (hc : 0 < c)
    (hθ : 2 * (c * θ) ≤ 1)
    {T T' : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)}
    {l' l₁ l₂ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
    {m' m₁ m₂ : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ}
    (hT : weightedProblem l m ht hA hm hτ hτG hδ = T)
    (hT' : weightedProblem l' m' ht hA' hm' hτ hτG hδ = T')
    (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖) (hTc' : ∀ y, ‖T'.symm y‖ ≤ c * ‖y‖)
    {D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (h : IsConjugateNear (sliceDeriv P ht hA hm hK₀ hd 0) (weightedDeformation ht hA hm hτ hτG δ)
      (expJets ht he hτ hτG hδ) (expLp q hτ hτG hδ) (weightTerm ht he hτ hτG (-δ) ∘L
        twistedValue (twistForm q) imaginaryForms he) l m θ D l₁ m₁)
    (h' : IsConjugateNear (sliceDeriv P ht hA' hm' hK₀ hd 0)
      (weightedDeformation ht hA' hm' hτ hτG δ) (expJets ht he hτ hτG hδ) (expLp q hτ hτG hδ)
      (weightTerm ht he hτ hτG (-δ) ∘L twistedValue (twistForm q) imaginaryForms he) l' m' θ D' l₂
      m₂) :
    relSign (border D l₁ m₁) (border D' l₂ m₂) = weightedSign l m ht hA hm hτ hτG hδ hs *
      weightedSign l' m' ht hA' hm' hτ hτG hδ hs := by
  have := FiniteDimensional.complexToReal Φ
  rw [weightedProblem] at hT hT'
  rw [weightedSign, weightedSign, weightedProblem, weightedProblem]
  have h1 : weightedDeformation ht hA' hm' hτ hτG δ - weightedDeformation ht hA hm hτ hτG δ ∈
      approximable _ _ := by
    rw [weightedDeformation, weightedDeformation, add_sub_add_right_eq_sub]
    exact hn.deformationOperator_sub_mem_approximable ht hA' hA hm' hm hK₀
  have h2 := border_sub_mem_approximable h1 (l ∘L expJets ht he hτ hτG hδ)
    (l' ∘L expJets ht he hτ hτG hδ) m m'
  have hJ := prodMap_comp_self (leftJets_comp_self (he := he) ht hs) (pointLeft_comp_self ι)
  have hJ' := prodMap_comp_self (leftLp_comp_self q hs) (valueLeft_comp_self ι Φ)
  have h3 := (isAlmostComplex_weightedDeformation (δ := δ) ht hA hm hτ hτG hs).border (pointLeft ι)
    (valueLeft ι Φ) (l ∘L expJets ht he hτ hτG hδ) m
  have h4 := complexSign_mul_relSign hJ hJ' ⟨T, hT.symm⟩ ⟨T', hT'.symm⟩ h3 h2
  rw [h.relSign_border_eq (injective_expJets (he := he) ht hτ hτG hδ)
    (denseRange_expLp (q := q) hτ hτG hδ) hF hi hc hθ hT hTc
    (denseRange_expJets (he := he) ht hτ hτG hδ) hT' hTc'
    (h'.of_mem ⟨hP.sliceDeriv_sub_mem_approximable hn ht hA' hA hm' hm hK₀ hd hτ hτG,
      (sliceDeriv_mem_weightedOperators ht hA' hm' hK₀ hd hP hτ hτG hδ 0).2⟩) h1,
    ← h4, ← mul_assoc, ← hT, ← hT']
  rcases complexSign_eq_one_or hJ hJ' ⟨T, hT.symm⟩ h3 with h5 | h5 <;> simp [h5]

/-- **Solutions with insertions near one which is regular with a weight.** -/
theorem exists_isConditionChart_of_weight [FiniteDimensional ℂ Φ]
    (hA0 : ∀ y i, selfDualCurvature he A i y = 0)
    (hC : C.IsAdmissible (0 : Perturbation (I := I) e q))
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hx : ∀ i, x i ∈ C.domain i) (hAx : C.value q A x = 0)
    (hl : IsInsertionLinearization 0 C A x (deformationOperator ht hA hm) l)
    (hT : (weightedProblem l (C.derivPoints q A x) ht hA hm hτ hτG hδ).IsInvertible) (b : ℝ≥0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ η : ℝ≥0, 0 < η → η ≤ r → ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ P : Perturbation (I := I) e q, C.IsAdmissible P → P.IsTermOver τ → P.majorant.bound ≤ b →
      ‖perturbationDeriv P hA hK₀ ht hd 0‖ ≤ r → IsFredholm (sliceDeriv P ht hA hm hK₀ hd 0) →
      (sliceDeriv P ht hA hm hK₀ hd 0).toLinearMap.index =
        (finrank ℝ (ι → ℍ[ℝ] × Φ) : ℤ) - finrank ℝ (ι → ℍ[ℝ]) →
      IsConditionChart he P C A (fun v i => frameShift e (x i) (v i)) l (C.derivPoints q A x) η ∧
      ∀ hF : MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e),
        (∀ J, ‖J‖ ≤ η → sliceMap P ht hA hm hK₀ hd J = -errorForm ht hA hF →
          ∃ w, IsSmoothJet J w) →
        eLpNorm (fun y => Real.exp (δ * τ y) •
          selfDualForm (selfDualCurvature he A + P.toFun A) y) 2 (frameVolume e) ≤ ε →
        ∃ z : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]), ‖z‖ ≤ η ∧
          sliceMap P ht hA hm hK₀ hd z.1 = -errorForm ht hA hF ∧
          (∀ w, IsSmoothJet z.1 w →
            C.value q (A + components w) (fun i => frameShift e (x i) (z.2 i)) = 0) ∧
          ∀ z' : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]), ‖z'‖ ≤ η →
            sliceMap P ht hA hm hK₀ hd z'.1 = -errorForm ht hA hF →
            (∀ w, IsSmoothJet z'.1 w →
              C.value q (A + components w) (fun i => frameShift e (x i) (z'.2 i)) = 0) →
            z' = z := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨T, hT⟩ := hT
  rw [weightedProblem] at hT
  set v := expJets ht he hτ hτG hδ
  set u := expLp q hτ hτG hδ
  set R := weightTerm ht he hτ hτG (-δ) ∘L twistedValue (twistForm q) imaginaryForms he
  set D₁ := weightedDeformation ht hA hm hτ hτG δ
  set ψ : (ι → ℍ[ℝ]) → ι → M := fun v i => frameShift e (x i) (v i) with hψ
  have hψ0 : ψ 0 = x := funext fun i => frameShift_zero
  -- the conditions near the solution
  set z := v.prodMap (.id ℝ (ι → ℍ[ℝ])) ∘L T.symm.toContinuousLinearMap ∘L
    .inr ℝ (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) (ι → ℍ[ℝ] × Φ) with hz
  obtain ⟨δ₀, hδ₀, hmod⟩ := hl.exists_isConditionModel hC hrun ht hA hm hK₀ hd (z := z)
    (fun y => by
      have h1 : border D₁ (l ∘L v) (C.derivPoints q A x) (T.symm (0, y)) = (0, y) := by
        rw [← hT, ContinuousLinearEquiv.coe_coe, T.apply_symm_apply]
      have h2 : D₁ (T.symm (0, y)).1 = 0 := congrArg Prod.fst h1
      refine Prod.ext ?_ (show l (v _) + C.derivPoints q A x _ = y from congrArg Prod.snd h1)
      show deformationOperator ht hA hm (v (T.symm (0, y)).1) = 0
      rw [deformationOperator_expJets ht hA hm hK₀ hd hτ hτG hδ, h2, map_zero])
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hdom : ∀ᶠ v in 𝓝 (0 : ι → ℍ[ℝ]), ∀ i, ψ v i ∈ C.domain i := by
    refine eventually_all.2 fun i => ?_
    have h1 := (eventually_contMDiffAt_frameShift (e := e) (x := x i)).self_of_nhds.continuousAt
    have h2 : Tendsto (fun v : ι → ℍ[ℝ] => ψ v i) (𝓝 0) (𝓝 (x i)) := by
      have h3 := h1.tendsto.comp ((continuous_apply i).tendsto (0 : ι → ℍ[ℝ]))
      rwa [frameShift_zero] at h3
    exact h2.eventually ((hC.isOpen_domain i).mem_nhds (hx i))
  obtain ⟨δ₁, hδ₁, hdom⟩ := Metric.eventually_nhds_iff_ball.1 hdom
  obtain ⟨δ', hδ', hδ₀', hδ₁'⟩ : ∃ δ' : ℝ≥0, 0 < δ' ∧ δ' ≤ δ₀ ∧ δ' < δ₁ :=
    ⟨⟨min δ₀ (δ₁ / 2), (lt_min hδ₀ (half_pos hδ₁)).le⟩, lt_min hδ₀ (half_pos hδ₁),
      min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self hδ₁)⟩
  -- the constants
  set c : ℝ := ‖T.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by positivity
  have hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖ := fun y =>
    (T.symm.toContinuousLinearMap.le_opNorm y).trans (by gcongr; linarith)
  set n : ℝ := ‖v‖ + 1 with hn
  have hn0 : 0 < n := by positivity
  set β : ℝ := 32 * K₀ ^ 2 + (4 * b + (4 * b * K₀) ^ 2)
  have hβ0 : 0 ≤ β := by positivity
  have hlim : ∀ {f : ℝ≥0 → ℝ} {b : ℝ}, Continuous f → f 0 = 0 → 0 < b →
      ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), f r ≤ b := fun hf h0 hb =>
    ((hf.tendsto' 0 0 h0).eventually_le_const hb).filter_mono nhdsWithin_le_nhds
  have hδ0 : (0 : ℝ) < δ' := NNReal.coe_pos.2 hδ'
  obtain ⟨r, ⟨⟨hr2, hr3⟩, hr4⟩, hr0⟩ := (((hlim (f := (↑)) (by fun_prop) rfl hδ0).and
    (hlim (f := fun r => 8 * (c * ((1 + β) * r))) (by fun_prop) (by simp) one_pos)).and
    (hlim (f := fun r => 2 * (c ^ 2 * ((1 + β) * r)) * n) (by fun_prop) (by simp) hδ0)).and
      self_mem_nhdsWithin |>.exists
  refine ⟨r, hr0, fun η hη hηr => ?_⟩
  have hη0 : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  obtain ⟨ε, ⟨hε1, hε2⟩, hε0⟩ := ((hlim (f := fun ε => 4 * (c * ε) * n) (by fun_prop) (by simp)
    hη0).and (hlim (f := fun ε => 8 * (c * (1 / 4 * (n * (4 * (c * ε)) / δ'))) * n)
      (by fun_prop) (by simp) hη0)).and self_mem_nhdsWithin |>.exists
  refine ⟨ε, hε0, fun P hCP hP hPb hPr hF hi => ?_⟩
  have hθ : ‖sliceDeriv P ht hA hm hK₀ hd 0 + R - D₁‖ ≤ r :=
    (congrArg norm (sliceDeriv_add_sub_weightedDeformation ht hA hm hK₀ hd hτ hτG)).trans_le hPr
  have hb : sliceBound P K₀ ≤ β := sliceBound_le hPb
  have hbη : r + sliceBound P K₀ * η ≤ (1 + β) * r := by
    rw [add_mul, one_mul]
    gcongr
  have hw := sliceDeriv_mem_weightedOperators ht hA hm hK₀ hd hP hτ hτG hδ
  have hv := injective_expJets (he := he) ht hτ hτG hδ
  have hu := denseRange_expLp (q := q) hτ hτG hδ
  have h8 : 8 * (c * (r + sliceBound P K₀ * η)) ≤ 1 := le_trans (by gcongr) hr3
  have h9 : 0 ≤ c * (r + sliceBound P K₀ * η) := by positivity
  have hch : IsConditionChart he P C A ψ l (C.derivPoints q A (ψ 0)) η := by
    refine isConditionChart_of_weight (δ := δ') hCP ht hA hm hK₀ hd (fun x _ i => hA0 x i)
      (fun v hv => hdom v (mem_ball_zero_iff.2 (hv.trans_lt hδ₁'))) hw
      (fun hJ hm' => sliceDeriv_add_mem_weightedOperators ht hA hm hK₀ hd hP hτ hτG hδ hJ hm') hv hu
      hF hi (hψ0.symm ▸ hT.symm) hc hTc hθ (hmod.mono hδ₀') (hηr.trans (by exact_mod_cast hr2))
      (by linarith) (le_trans (by gcongr) hr4)
  refine ⟨hψ0 ▸ hch, fun hE hsm hEε => ?_⟩
  -- the solution in the slice
  obtain ⟨a, ha, haε⟩ := exists_expLp_eq hτ hτG hδ (-errorForm ht hA hE) (κ := ε) (by
    refine (eLpNorm_congr_norm_ae ?_).trans_le hEε
    filter_upwards [Lp.coeFn_neg hE.toLp, hE.coeFn_toLp] with y h1 h2
    have h3 : (-errorForm ht hA hE).1 y = -selfDualForm (selfDualCurvature he A + P.toFun A) y := by
      rw [← h2]
      exact h1
    rw [h3, smul_neg, norm_neg])
  choose! w hww using hsm
  have hO : Disjoint (⋃ i, C.region i) P.support := disjoint_iUnion_left.2 hCP.disjoint_support
  have hsol : ∀ {J}, ‖J‖ ≤ η → sliceMap P ht hA hm hK₀ hd J = u a → IsSmoothJet J (w J) ∧
      sliceEquation he P A (w J) = 0 := fun {J} hJ h =>
    have h1 := hww J hJ (h.trans ha)
    ⟨h1, h1.sliceEquation_eq_zero ht hA hm hK₀ hd hE (h.trans ha)⟩
  obtain ⟨y, b, hyb, hyS, hy0, hyu⟩ := exists_weighted_solution
    (g := fun z => C.value q (A + components (w z.1)) (ψ z.2))
    (hasFDerivAt_sliceMap (P := P) ht hA hm hK₀ hd) (NNReal.coe_nonneg (sliceBound P K₀))
    (norm_sliceDeriv_sub_le ht hA hm hK₀ hd) (by simp [sliceMap, perturbationMap_zero]) hw hv
    (injective_expLp hτ hτG hδ) hu hF hi hT.symm hc hTc hθ h8 (le_trans (by gcongr) hε1)
    (by
      intro z z' hz hz' h h'
      obtain ⟨h1, h2⟩ := hsol ((norm_fst_le z).trans hz) h
      obtain ⟨h1', h2'⟩ := hsol ((norm_fst_le z').trans hz') h'
      have h3 := hch.norm_value_sub_le h1 h1' h2 h2' ((norm_fst_le z).trans hz)
        ((norm_fst_le z').trans hz') ((norm_snd_le z).trans hz) ((norm_snd_le z').trans hz')
      rwa [hψ0] at h3)
    (by
      intro y b hyb h
      have h1 : ‖(v y, b)‖ ≤ n * (4 * (c * ε)) :=
        (norm_map_fst_le v (y, b)).trans (by gcongr; exact hyb.trans (by gcongr))
      have h2 := h1.trans (by linarith : _ ≤ (η : ℝ))
      obtain ⟨h3, h4⟩ := hsol ((norm_fst_le (v y, b)).trans h2) h
      have hε0' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε0
      have hr2' : (η : ℝ) ≤ δ' := (NNReal.coe_le_coe.2 hηr).trans hr2
      have h5 := (hmod.mono hδ₀').norm_value_sub_le (v := b) (v' := 0) (y := 0) (F := v y)
        (r := n * (4 * (c * ε)) / δ') h3 (.zero _ _ he)
        (isLocalSolution_of_sliceEquation hA h3.contMDiff (fun x _ j => h3.isCarried.mem x j)
          (fun x _ => congrFun h4 x) hO fun x _ i => hA0 x i) isLocalSolution_zero
        ((norm_fst_le (v y, b)).trans (h2.trans hr2')) (by rw [norm_zero]; exact hδ0.le)
        ((norm_snd_le (v y, b)).trans (h2.trans hr2')) (by rw [norm_zero]; exact hδ0.le)
        (by positivity) (by rw [norm_zero]; positivity)
        (by rw [mul_div_cancel₀ _ hδ0.ne']; exact (norm_fst_le (v y, b)).trans h1)
        (by
          rw [map_zero, Prod.fst_zero, sub_zero, sub_zero, sub_self]
          exact zero_mem _)
        (by
          rw [map_zero, Prod.snd_zero, sub_zero, sub_zero, mul_div_cancel₀ _ hδ0.ne']
          exact (norm_snd_le (v y, b)).trans h1)
      have h6 : C.value q (A + components (0 : M → FormSpace)) (ψ 0) = 0 := by
        rw [hψ0]
        exact (congrArg (C.value q · x) (add_zero A)).trans hAx
      have h7 : ‖C.value q (A + components (w (v y))) (ψ b)‖ ≤
          1 / 4 * (n * (4 * (c * ε)) / δ') := by
        rw [sub_zero] at h5
        rwa [← sub_zero (C.value q _ (ψ b)), ← h6]
      exact le_trans (by gcongr) hε2)
  refine ⟨(v y, b), hyb, hyS.trans ha, fun w' hw' => ?_, fun z' hz' h h0 => hyu z' hz'
    (h.trans ha.symm) (h0 _ (hsol ((norm_fst_le z').trans hz') (h.trans ha.symm)).1)⟩
  rw [hw'.eq (hsol ((norm_fst_le (v y, b)).trans hyb) hyS).1]
  exact hy0

end FurtherProofs.PropertyP
