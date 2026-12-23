/-
The signs of operators for two complex structures on forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.OuterTransform

/-!
# Signs for two complex structures on forms

Outside a compact set a function `w` carries the connection `A` to `B`, and near the zeros of `w` a
third complex structure interchanges the structures `s` and `s'` on forms.  Then the signs of the
linearised equations at `A` for `s` and `s'` have the same quotient as those at `B`.  For there is
an isomorphism on pairs of forms which is the conjugation by `w` far out, and the third structure
near the zeros of `w`.

## Main results

* `FurtherProofs.PropertyP.complexSign_mul_eq_of_isOuterTransform`: the quotients of the signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Points

variable {M : Type*} {s s' v w : M → ℍ[ℝ]} {γ σ : M → ℝ} {x : M}

/-- The conjugation and the complex structure `v`, both cut off, are an interchange. -/
theorem isInterchange_formLeft (h1 : σ x ^ 2 + γ x ^ 2 = 1) (hw : σ x ≠ 0 → w x ≠ 0)
    (hv : v x * v x = -1) : IsInterchange (formLeft (γ x • v x)) (formLeft (γ x • v x))
      (conjField σ w x) (conjField σ (fun y => (w y)⁻¹) x) := by
  have h2 : ∀ a, formLeft (γ x • v x) (formLeft (γ x • v x) a) = -(γ x ^ 2 • a) := fun a => by
    rw [formLeft_formLeft, smul_mul_smul_comm, hv, isBoundedLinearMap_formLeft.map_smul,
      smul_apply, formLeft_neg_one, smul_neg, sq]
  have h3 : ∀ (u : M → ℍ[ℝ]) a, conjField σ u x (formLeft (γ x • v x) a) =
      formLeft (γ x • v x) (conjField σ u x a) := fun u a => mapForm_formLeft _ _ _
  have h4 : ∀ u u' : M → ℍ[ℝ], (σ x ≠ 0 → u x * u' x = 1 ∧ (u' x)⁻¹ * (u x)⁻¹ = 1) → ∀ a,
      conjField σ u x (conjField σ u' x a) = σ x ^ 2 • a := fun u u' hu a => by
    rw [conjField_apply, conjField_apply, map_smul, smul_smul, ← sq]
    by_cases h5 : σ x = 0
    · simp [h5]
    obtain ⟨h6, h7⟩ := hu h5
    congr 1
    ext i : 1
    rw [twistForm_apply, twistForm_apply, ← mul_assoc, ← mul_assoc, h6, one_mul, mul_assoc, h7,
      mul_one]
  have h5 : ∀ a : FormSpace, σ x ^ 2 • a + γ x ^ 2 • a = a := fun a => by
    rw [← add_smul, h1, one_smul]
  refine ⟨ContinuousLinearMap.ext fun a => ?_, ContinuousLinearMap.ext fun a => ?_,
    ContinuousLinearMap.ext fun a => (h3 _ a).symm, ContinuousLinearMap.ext fun a => (h3 _ a).symm⟩
  all_goals
    simp only [sub_apply, ContinuousLinearMap.comp_apply, h2, sub_neg_eq_add]
    rw [h4 _ _ fun h6 => by simp [hw h6]]
    exact h5 a

/-- It exchanges complex structures which `v` interchanges. -/
theorem exchanges_formLeft (h : γ x ≠ 0 → v x * s x = s' x * v x ∧ v x * s' x = s x * v x)
    (u : M → ℍ[ℝ]) : Exchanges (formLeft (γ x • v x)) (formLeft (γ x • v x)) (conjField σ w x)
      (conjField σ u x) (formLeft (s x)) (formLeft (s' x)) (formLeft (s x)) (formLeft (s' x)) := by
  have h1 : γ x • v x * s x = s' x * γ x • v x ∧ γ x • v x * s' x = s x * γ x • v x := by
    by_cases h2 : γ x = 0
    · simp [h2]
    · simp only [smul_mul_assoc, mul_smul_comm, (h h2).1, (h h2).2, and_self]
  refine ⟨ContinuousLinearMap.ext fun a => ?_, ContinuousLinearMap.ext fun a => ?_,
    ContinuousLinearMap.ext fun a => mapForm_formLeft _ _ _,
    ContinuousLinearMap.ext fun a => mapForm_formLeft _ _ _⟩
  · simp only [ContinuousLinearMap.comp_apply, formLeft_formLeft, h1.1]
  · simp only [ContinuousLinearMap.comp_apply, formLeft_formLeft, h1.2]

end Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]}

section Cutoff

variable {S : M → FormSpace →L[ℝ] FormSpace} {K : Set M} (hK : IsCompact K)
  (h0 : ∀ x ∉ K, S x = 0)
include hK h0

omit [IsManifold I ∞ M] in
private theorem frameDeriv_eq_zero_of_eq_zero {x : M} (hx : x ∉ K) (i : Fin 4) :
    frameDeriv e i S x = 0 := by
  have h1 : S =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h0 y hy
  rw [← frameDeriv_fun_const e i (0 : FormSpace →L[ℝ] FormSpace) x]
  simp only [frameDeriv, h1.mfderiv_eq]
  rfl

variable (hS : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ S)
include hS

/-- Smooth fields which vanish outside a compact set are bounded. -/
theorem isBoundedField_of_eq_zero (he : IsLocalFrameOn I E ∞ e univ) : IsBoundedField e S := by
  have hd : ∀ i, Continuous (frameDeriv e i S) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hS (by simp)
  have hF : Continuous fun x => ‖S x‖ + ∑ i, ‖frameDeriv e i S x‖ :=
    (Continuous.norm (E := FormSpace →L[ℝ] FormSpace) hS.continuous).add
      (continuous_finsetSum _ fun i _ => Continuous.norm (E := FormSpace →L[ℝ] FormSpace) (hd i))
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have h1 : ∀ x i, 0 ≤ ‖frameDeriv e i S x‖ := fun x i => norm_nonneg (frameDeriv e i S x)
  refine ⟨hS, max D 0, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h2 := (Real.le_norm_self _).trans ((hD x hx).trans (le_max_left D 0))
    exact ⟨(le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h1 x i)).trans h2, fun i =>
      (Finset.single_le_sum (fun i _ => h1 x i) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_left (norm_nonneg (S x))).trans h2)⟩
  · refine ⟨?_, fun i => ?_⟩
    · rw [h0 x hx, norm_zero]
      exact le_max_right _ _
    · rw [frameDeriv_eq_zero_of_eq_zero hK h0 hx, norm_zero]
      exact le_max_right _ _

theorem memLp_deformationCommutator_of_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] (hA : ∀ i, Continuous (A i))
    (hB : ∀ i, Continuous (B i)) : MemLp (deformationCommutator he A B S) 4 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine memLp_of_compl (V := FormSpace →L[ℝ] FormSpace) (continuous_deformationCommutator hA hB hS)
    hK (fun x hx => ?_) MemLp.zero
  simp only [deformationCommutator, frameDeriv_eq_zero_of_eq_zero hK h0 hx, h0 x hx]
  simp

end Cutoff

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

section Values

variable (he q) in
/-- The values of twisted jets. -/
private def jetForm : TwistedJets (twistForm q) imaginaryForms he →ₗ[ℝ]
    Lp FormSpace 2 (frameVolume e) :=
  (SeibergWitten.jetValue he FormSpace ∘L
    (twistedJets (twistForm q) imaginaryForms he).subtypeL).toLinearMap

private theorem injective_jetForm [SigmaCompactSpace M] :
    Function.Injective (jetForm he q) := fun J K h => by
  refine Subtype.ext (sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_))
  have h1 : SeibergWitten.jetValue he FormSpace (J.1 - K.1) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 h
  filter_upwards [SeibergWitten.coeFn_jetValue he (J.1 - K.1),
    Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h2 h3
  rw [← h2, h1, h3]
  rfl

variable {S : M → FormSpace →L[ℝ] FormSpace}
  (h : IsTwistedField S (twistForm q) imaginaryForms (twistForm q) imaginaryForms)

private theorem actsBy_twistedJetMul (ht : IsTwist e q) (hS : IsBoundedField e S) :
    ActsBy (jetForm he q) (twistedJetMul he ht hS h) S := fun J => by
  filter_upwards [SeibergWitten.coeFn_jetValue he (twistedJetMul he ht hS h J).1,
    SeibergWitten.coeFn_jetValue he J.1, coeFn_twistedJetMul he ht hS h J] with x h1 h2 h3
  refine h1.trans ?_
  rw [h3]
  exact congrArg (S x) h2.symm

omit [T2Space M] [BoundarylessManifold I M] in
private theorem actsBy_twistedField (hS : MemLp S ∞ (frameVolume e)) :
    ActsBy (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)).subtype
      (twistedField _ _ hS h) S :=
  coeFn_twistedField hS h

end Values

variable [SigmaCompactSpace M] {s s' v w : M → ℍ[ℝ]} {L : Set M} {f : M → ℝ}

/-- **The quotient of the signs for two complex structures** is the same at two connections, if a
function `w` carries one to the other outside a compact set, and a third complex structure `v`
interchanges the two near the zeros of `w`. -/
theorem complexSign_mul_eq_of_isOuterTransform (ht : IsTwist e q) {C : ℝ≥0}
    (hC : IsEmbedded he q C) (hs : IsComplexField he G s) (hs' : IsComplexField he G s')
    (hv : IsComplexField he G v) (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hw : IsOuterTransform e q A B w L) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfG : ∀ (g : G) x, f (g • x) = f x) (hfL : ∀ x, 0 ≤ f x → x ∈ L) (hfw : ∀ x, w x = 0 → 1 < f x)
    (hfv : ∀ x, 0 ≤ f x → v x * s x = s' x * v x ∧ v x * s' x = s x * v x)
    {D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : HasDeformationPart A D)
    (hD' : HasDeformationPart B D') {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {N : V →L[ℝ] V} {K : W →L[ℝ] W} {N' : V' →L[ℝ] V'}
    {K' : W' →L[ℝ] W'} (hN : N ∘L N = -.id ℝ V) (hK : K ∘L K = -.id ℝ W)
    (hN' : N' ∘L N' = -.id ℝ V') (hK' : K' ∘L K' = -.id ℝ W')
    {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] V} {m : W →L[ℝ] V}
    {l' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] V'} {m' : W' →L[ℝ] V'}
    (hinv : (border D l m).IsInvertible) (hinv' : (border D' l' m').IsInvertible) :
    complexSign ((leftJets ht hs).prodMap K) ((leftLp q hs).prodMap N) (border D l m) *
        complexSign ((leftJets ht hs').prodMap K) ((leftLp q hs').prodMap N) (border D l m) =
      complexSign ((leftJets ht hs).prodMap K') ((leftLp q hs).prodMap N') (border D' l' m') *
        complexSign ((leftJets ht hs').prodMap K') ((leftLp q hs').prodMap N')
          (border D' l' m') := by
  set ρ : M → ℝ := fun x => Real.pi / 2 * Real.smoothTransition (f x) with hρ
  have hρs : ContMDiff I 𝓘(ℝ) ∞ ρ :=
    contMDiff_const.mul (Real.smoothTransition.contDiff.comp_contMDiff hf)
  set γ : M → ℝ := fun x => Real.sin (ρ x) with hγ
  set σ : M → ℝ := fun x => Real.cos (ρ x) with hσ
  have hγs : ContMDiff I 𝓘(ℝ) ∞ γ := Real.contDiff_sin.comp_contMDiff hρs
  have hσs : ContMDiff I 𝓘(ℝ) ∞ σ := Real.contDiff_cos.comp_contMDiff hρs
  have hρ0 : ∀ x, ¬0 ≤ f x → ρ x = 0 := fun x hx => by
    simp only [hρ, Real.smoothTransition.zero_of_nonpos (not_le.1 hx).le, mul_zero]
  have hσ1 : ∀ x ∉ L, σ x = 1 := fun x hx => by
    simp only [hσ, hρ0 x fun h => hx (hfL x h), Real.cos_zero]
  have hγ0 : ∀ x, γ x ≠ 0 → 0 ≤ f x := fun x hx => by
    by_contra h
    exact hx (by simp only [hγ, hρ0 x h, Real.sin_zero])
  have hσw : ∀ x ∈ tsupport σ, w x ≠ 0 := fun x hx h0 => by
    have h1 : tsupport σ ⊆ {x | f x ≤ 1} :=
      closure_minimal (fun y hy => by
        by_contra h
        refine hy ?_
        simp only [hσ, hρ, Real.smoothTransition.one_of_one_le (not_le.1 h).le, mul_one,
          Real.cos_pi_div_two]) (isClosed_le hf.continuous continuous_const)
    exact (hfw x h0).not_ge (h1 hx)
  have hσG : ∀ (g : G) x, σ (g • x) = σ x := fun g x => by simp only [hσ, hρ, hfG]
  -- the fields
  have hw' := hw.inv
  have hσw' : ∀ x ∈ tsupport σ, (w x)⁻¹ ≠ 0 := fun x hx => inv_ne_zero (hσw x hx)
  have hS := hw.isBoundedField he hσs hσ1 hσw
  have hS' := hw'.isBoundedField he hσs hσ1 hσw'
  have hSq := isTwistedField_conjField hσG hw.isTwisted ht.ne_zero fun x hx =>
    hσw x (subset_tsupport σ hx)
  have hSq' := isTwistedField_conjField hσG hw'.isTwisted ht.ne_zero fun x hx =>
    hσw' x (subset_tsupport σ hx)
  set c : M → FormSpace →L[ℝ] FormSpace := fun x => formLeft (γ x • v x) with hc
  have hcs : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ c := by
    have h1 : ContDiff ℝ ∞ formLeft := isBoundedLinearMap_formLeft.contDiff
    exact (h1.comp_contMDiff (hγs.smul hv.contMDiff) :)
  have hc0 : ∀ x ∉ L, c x = 0 := fun x hx => by
    have h1 : γ x = 0 := by
      by_contra h
      exact hx (hfL x (hγ0 x h))
    simp only [hc, h1, zero_smul, isBoundedLinearMap_formLeft.map_zero]
  have hcb := isBoundedField_of_eq_zero hw.isCompact hc0 hcs he
  have hcq : IsTwistedField c (twistForm q) imaginaryForms (twistForm q) imaginaryForms :=
    ⟨fun x _ => formLeft_mem_imaginaryForms _, fun g x a => by
      simp only [hc, hγ, hρ, hfG, hv.smul, twistForm, mapForm_formLeft]⟩
  have hσγ : ∀ x, σ x ^ 2 + γ x ^ 2 = 1 := fun x => Real.cos_sq_add_sin_sq _
  have h1 : ∀ x, IsInterchange (c x) (c x) (conjField σ w x) (conjField σ (fun y => (w y)⁻¹) x) :=
    fun x => isInterchange_formLeft (hσγ x) (fun hx => hσw x (subset_tsupport σ hx)) (hv.mul_self x)
  have h2 : ∀ x, Exchanges (c x) (c x) (conjField σ w x) (conjField σ (fun y => (w y)⁻¹) x)
      (formLeft (s x)) (formLeft (s' x)) (formLeft (s x)) (formLeft (s' x)) := fun x =>
    exchanges_formLeft (fun hx => hfv x (hγ0 x hx)) _
  have h3 : ∀ x, Exchanges (c x) (c x) (conjField σ w x) (conjField σ (fun y => (w y)⁻¹) x)
      (formLeft (v x)) (formLeft (v x)) (formLeft (v x)) (formLeft (v x)) := fun x =>
    exchanges_formLeft (fun _ => ⟨rfl, rfl⟩) _
  have a1 := actsBy_twistedJetMul (he := he) hcq ht hcb
  have a2 := actsBy_twistedJetMul (he := he) hSq ht hS
  have a3 := actsBy_twistedJetMul (he := he) hSq' ht hS'
  have b1 := actsBy_twistedField hcq hcb.memLp_top
  have b2 := actsBy_twistedField hSq hS.memLp_top
  have b3 := actsBy_twistedField hSq' hS'.memLp_top
  have aJ : ∀ {t : M → ℍ[ℝ]} (h : IsComplexField he G t), ActsBy (jetForm he q) (leftJets ht h)
      fun x => formLeft (t x) := fun h => actsBy_twistedJetMul (h.isTwistedField q) ht _
  have bJ : ∀ {t : M → ℍ[ℝ]} (h : IsComplexField he G t), ActsBy (twistedLp (twistForm q)
      imaginaryForms 2 (frameVolume e)).subtype (leftLp q h) fun x => formLeft (t x) := fun h =>
    actsBy_twistedField (h.isTwistedField q) _
  have hi := injective_jetForm (he := he) (q := q)
  have hi' : Function.Injective
      (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)).subtype := Subtype.val_injective
  have hcomm : ∀ {A B : Fin 4 → M → ℍ[ℝ]} {D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} {w : M → ℍ[ℝ]}
      (hS : IsBoundedField e (conjField σ w)) (hSq : IsTwistedField (conjField σ w) (twistForm q)
        imaginaryForms (twistForm q) imaginaryForms), HasDeformationPart A D →
      HasDeformationPart B D' → (∀ i, Continuous (A i)) → (∀ i, Continuous (B i)) →
      (∀ x ∈ tsupport σ, w x ≠ 0) → IsOuterTransform e q A B w L →
      D ∘L twistedJetMul he ht hS hSq - twistedField _ _ hS.memLp_top hSq ∘L D' ∈
        approximable _ _ := fun hS hSq hD hD' hA hB hσw hw =>
    hD.comp_twistedJetMul_sub_mem ht hD' hS hSq (fun x k a => deformationSymbol_mapForm _ k a) hA hB
      hC (hw.memLp_deformationCommutator he hA hB hσs hσ1 hσw)
  have hcc : ∀ {A : Fin 4 → M → ℍ[ℝ]} {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}, HasDeformationPart A D →
      (∀ i, Continuous (A i)) → D ∘L twistedJetMul he ht hcb hcq -
        twistedField _ _ hcb.memLp_top hcq ∘L D ∈ approximable _ _ := fun hD hA =>
    hD.comp_twistedJetMul_sub_mem ht hD hcb hcq (fun x k a => deformationSymbol_formLeft _ k a) hA
      hA hC (memLp_deformationCommutator_of_eq_zero hw.isCompact hc0 hcs hA hA)
  exact complexSign_border_mul_eq (isInterchange_of_actsBy hi a1 a2 a3 h1)
    (isInterchange_of_actsBy hi' b1 b2 b3 h1) (exchanges_of_actsBy hi a1 a2 a3 (aJ hs) (aJ hs') h2)
    (exchanges_of_actsBy hi' b1 b2 b3 (bJ hs) (bJ hs') h2)
    (exchanges_of_actsBy hi a1 a2 a3 (aJ hv) (aJ hv) h3)
    (exchanges_of_actsBy hi' b1 b2 b3 (bJ hv) (bJ hv) h3) (leftJets_comp_self ht hs)
    (leftJets_comp_self ht hs') (leftJets_comp_self ht hv) (leftLp_comp_self q hs)
    (leftLp_comp_self q hs') (leftLp_comp_self q hv) hK hK' hN hN' hinv hinv' (hcc hD hA)
    (hcomm hS hSq hD hD' hA hB hσw hw) (hcomm hS' hSq' hD' hD hB hA hσw' hw') (hcc hD' hB)
    (hD.isAlmostComplex ht hA hs) (hD.isAlmostComplex ht hA hs') (hD.isAlmostComplex ht hA hv)
    (hD'.isAlmostComplex ht hB hs) (hD'.isAlmostComplex ht hB hs') (hD'.isAlmostComplex ht hB hv)

end FurtherProofs.PropertyP
