/-
Inverses and signs of the linearised equation for two frames which are close.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Operator

/-!
# Inverses and signs for two frames

If the linearised equation of anti-self-duality for a frame is an isomorphism, then so is that for a
frame which is close, and both have the same sign.

## Main results

* `FurtherProofs.PropertyP.IsFrameNear.exists_equiv_linearization`: the inverse and the sign.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Abstract

variable {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] [CompleteSpace X]

/-- Operators which are close after changes of the source and the target are isomorphisms
together. -/
theorem exists_equiv_of_norm_comp_sub_le (T : X ≃L[ℝ] X') (S : Y ≃L[ℝ] Y') (D : X ≃L[ℝ] Y)
    {D' : X' →L[ℝ] Y'} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hT : ∀ x, ‖T x‖ ≤ a * ‖x‖) (hS : ∀ y, ‖S.symm y‖ ≤ b * ‖y‖) (hD : ∀ y, ‖D.symm y‖ ≤ c * ‖y‖)
    (h : ‖D' ∘L T.toContinuousLinearMap - S.toContinuousLinearMap ∘L D.toContinuousLinearMap‖ ≤
      (2 * (b * c))⁻¹) :
    (∀ x, (b * c)⁻¹ * ‖x‖ ≤ ‖S (D x)‖) ∧ ∃ D'' : X' ≃L[ℝ] Y', D' = D''.toContinuousLinearMap ∧
      ∀ y, ‖D''.symm y‖ ≤ 2 * (a * (b * c)) * ‖y‖ := by
  set R := D' ∘L T.toContinuousLinearMap - S.toContinuousLinearMap ∘L D.toContinuousLinearMap
  have h1 : ∀ x, (b * c)⁻¹ * ‖x‖ ≤ ‖S (D x)‖ := fun x => by
    rw [inv_mul_le_iff₀ (by positivity)]
    have h2 := hD (D x)
    have h3 := hS (S (D x))
    rw [D.symm_apply_apply] at h2
    rw [S.symm_apply_apply] at h3
    exact (h2.trans (mul_le_mul_of_nonneg_left h3 hc.le)).trans_eq (by ring)
  have h2 : (2 * (b * c))⁻¹ < (b * c)⁻¹ := by
    rw [mul_inv]
    have : 0 < (b * c)⁻¹ := by positivity
    linarith
  obtain ⟨Q, hQ⟩ := isInvertible_of_norm_sub_lt (S := S.toContinuousLinearMap ∘L
    D.toContinuousLinearMap) (T := D' ∘L T.toContinuousLinearMap) ⟨D.trans S, rfl⟩ h1
    (h.trans_lt h2)
  have h3 : ∀ x, D' x = Q (T.symm x) := fun x => by
    have h4 := DFunLike.congr_fun hQ (T.symm x)
    simpa using h4.symm
  refine ⟨h1, T.symm.trans Q, ContinuousLinearMap.ext h3, fun y => ?_⟩
  set x := Q.symm y
  have h4 : D' (T x) = y := by simp [h3, x]
  have h5 : ‖x‖ ≤ 2 * (b * c) * ‖y‖ := by
    have h6 := (h1 x).trans (norm_le_norm_add_norm_sub (D' (T x)) (S (D x)))
    have h7 : ‖D' (T x) - S (D x)‖ ≤ (2 * (b * c))⁻¹ * ‖x‖ := R.le_of_opNorm_le h x
    rw [h4] at h6 h7
    have h8 : (b * c)⁻¹ * ‖x‖ = 2 * ((2 * (b * c))⁻¹ * ‖x‖) := by
      field_simp
    rw [h8] at h6
    rw [← inv_mul_le_iff₀ (by positivity)]
    linarith
  calc ‖(T.symm.trans Q).symm y‖ = ‖T x‖ := rfl
    _ ≤ a * (2 * (b * c) * ‖y‖) := (hT x).trans (mul_le_mul_of_nonneg_left h5 ha.le)
    _ = 2 * (a * (b * c)) * ‖y‖ := by ring

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e f : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {s : M → ℍ[ℝ]}
  [BoundarylessManifold I M] [T2Space M]

/-- The change of the frame respects the complex structures of twisted forms of class `L²_1`. -/
theorem isComplexIso_changeJets (ht : IsTwist e q) (ht' : IsTwist f q)
    (hs : IsComplexField he G s) (hs' : IsComplexField hf G s) (hac : frameVolume f ≪ frameVolume e)
    {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
      TwistedJets (twistForm q) imaginaryForms hf}
    (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x =>
      jetTurn FormSpace (frameMatrix he f x) (J.1.1 x)) :
    IsComplexIso (leftJets ht hs) (leftJets ht' hs') T.toContinuousLinearMap := by
  refine ⟨⟨T, rfl⟩, ContinuousLinearMap.ext fun J => Subtype.ext (Subtype.ext (Lp.ext ?_))⟩
  filter_upwards [hT (leftJets ht hs J), hT J,
    hac.ae_le (coeFn_twistedJetMul he ht hs.isBoundedField (hs.isTwistedField q) J),
    coeFn_twistedJetMul hf ht' hs'.isBoundedField (hs'.isTwistedField q) (T J)] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [leftJets, h3, h2, jetTurn_apply, jetTurn_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [frameDeriv_eq_sum_frameMatrix_smul he f i, smul_add, Finset.sum_add_distrib, map_sum,
    map_smul, sum_apply, smul_apply]

omit [BoundarylessManifold I M] [T2Space M] in
/-- The change of the measure respects the complex structures of twisted forms of class `L²`. -/
theorem isComplexIso_changeLp (hs : IsComplexField he G s) (hs' : IsComplexField hf G s)
    (hac : frameVolume f ≪ frameVolume e)
    {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hS : ∀ F, (S F).1 =ᵐ[frameVolume f] F.1) :
    IsComplexIso (leftLp q hs) (leftLp q hs') S.toContinuousLinearMap := by
  refine ⟨⟨S, rfl⟩, ContinuousLinearMap.ext fun F => Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [hS (leftLp q hs F), hS F,
    hac.ae_le (coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q) F),
    coeFn_twistedField hs'.isBoundedField.memLp_top (hs'.isTwistedField q) (S F)] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [leftLp, h3, h2]

variable [SigmaCompactSpace M] [Nonempty M] {K : Set M} {δ N L : ℝ} {A : Fin 4 → M → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}

/-- **The linearised equation for a frame close to `e`** is an isomorphism, with a uniform bound of
the inverse and the same sign. -/
theorem IsFrameNear.exists_equiv_linearization (h : IsFrameNear he f K δ) (hδ : δ ≤ 1 / 8)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hPP' : IsSameTerm he P P')
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hL : ∀ i x, ‖A i x‖ ≤ L)
    (hA : IsConnection I q A) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {D : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : IsLinearization he P A D.toContinuousLinearMap)
    {D' : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hD' : IsLinearization hf P' (formIn he f A) D') {c : ℝ} (hc : 0 < c)
    (hDc : ∀ w, ‖D.symm w‖ ≤ c * ‖w‖) (hsmall : 128 * c * (frameConstant P N L * δ) ≤ 1) :
    ∃ D'' : TwistedJets (twistForm q) imaginaryForms hf ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f),
      D' = D''.toContinuousLinearMap ∧ (∀ w, ‖D''.symm w‖ ≤ 2 ^ 16 * c * ‖w‖) ∧
      ∀ {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hs' : IsComplexField hf G s),
        IsAlmostComplex (leftJets ht hs) (leftLp q hs) D.toContinuousLinearMap →
        IsAlmostComplex (leftJets ht' hs') (leftLp q hs') D' →
        complexSign (leftJets ht' hs') (leftLp q hs') D' =
          complexSign (leftJets ht hs) (leftLp q hs) D.toContinuousLinearMap := by
  obtain ⟨T, hT1, hT2, hT3⟩ := h.exists_equivJets (r := twistForm q) (V₀ := imaginaryForms) hδ ht
    ht' hf
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_equivLp (s := twistForm q) (W₀ := imaginaryForms)
    (h.frameVolume_le hf hδ) (h.frameVolume_ge hf hδ) (by norm_num)
  have h1 := h.norm_linearization_sub_le hδ ht ht' hPP' hN hL hA hd hD hD'
    (T := T.toContinuousLinearMap) hT3 (S := S.toContinuousLinearMap) hS3
  have h2 : frameConstant P N L * δ ≤ (2 * (((64 : ℝ≥0) : ℝ) * c))⁻¹ := by
    rw [← one_div, le_div_iff₀' (by positivity)]
    refine le_trans (le_of_eq ?_) hsmall
    push_cast
    ring
  obtain ⟨h3, D'', hD'', hDb⟩ := exists_equiv_of_norm_comp_sub_le T S D (a := 512) (by norm_num)
    (by norm_num) hc hT1 hS2 hDc (h1.trans h2)
  refine ⟨D'', hD'', fun w => (hDb w).trans_eq ?_, fun hs hs' hDs hDs' => ?_⟩
  · push_cast
    ring
  · have hac := h.absolutelyContinuous hf hδ
    refine complexSign_eq_of_norm_comp_sub_lt (leftJets_comp_self ht hs) (leftLp_comp_self q hs)
      (leftJets_comp_self ht' hs') (leftLp_comp_self q hs')
      (isComplexIso_changeJets ht ht' hs hs' hac hT3) (isComplexIso_changeLp hs hs' hac hS3)
      ⟨D, rfl⟩ hDs ⟨D'', hD''.symm⟩ hDs' h3 ((h1.trans h2).trans_lt ?_)
    rw [mul_inv]
    have : 0 < (((64 : ℝ≥0) : ℝ) * c)⁻¹ := by positivity
    linarith

end FurtherProofs.PropertyP
