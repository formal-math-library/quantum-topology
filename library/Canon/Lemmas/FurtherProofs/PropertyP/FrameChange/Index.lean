/-
The index of the linearised equation does not depend on the frame.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.Model
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LaterEnd
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.BoundedFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.CoordinateDuality
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Path
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndFredholm

/-!
# The index and the frame

On a manifold with torus ends let the metric of a second frame be the same far out.  Then the
linearised equations of anti-self-duality at a connection have the same index for both frames.

## Main results

* `FurtherProofs.PropertyP.IsLinearization.exists_index_eq`: frames which are close.
* `FurtherProofs.PropertyP.IsFramePath.index_eq`: paths of frames.
* `FurtherProofs.PropertyP.IsEndSystem.index_eq_of_frames`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Nonempty M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Nonempty M] in
/-- The components in a third frame. -/
theorem formIn_comp {f f' : Fin 4 → (x : M) → TangentSpace I x} {hf : IsLocalFrameOn I E ∞ f univ} :
    formIn hf f' (formIn he f A) = formIn he f' A := by
  funext i x
  simp only [formIn, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, frameMatrix_mul]

/-- **The index for frames close to `e`** is the same. -/
theorem IsLinearization.exists_index_eq (ht : IsTwist e q) {N L : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hL : ∀ i x, ‖A i x‖ ≤ L)
    (hA : IsConnection I q A) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : IsLinearization he P A D) (hD' : IsFredholm D) :
    ∃ δ > 0, ∀ {f : Fin 4 → (x : M) → TangentSpace I x} (hf : IsLocalFrameOn I E ∞ f univ),
      IsTwist f q → ∀ {K : Set M}, IsFrameNear he f K δ → ∀ {P' : Perturbation (I := I) f q},
      IsSameTerm he P P' → ∀ {D' : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)},
      IsLinearization hf P' (formIn he f A) D' →
        D'.toLinearMap.index = D.toLinearMap.index := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (FloerAnalysis.eventually_isFredholm_index_eq
    hD')
  set C := frameConstant P N L
  refine ⟨min (1 / 8) (ε / (64 * (|C| + 1)) / 2), by positivity, fun {f} hf ht' {K} h {P'} hPP'
    {D'} hD'' => ?_⟩
  have hδ := min_le_left (1 / 8) (ε / (64 * (|C| + 1)) / 2)
  obtain ⟨T, -, -, hT3⟩ := h.exists_equivJets (r := twistForm q) (V₀ := imaginaryForms) hδ ht
    ht' hf
  obtain ⟨S, -, hS2, hS3⟩ := exists_equivLp (s := twistForm q) (W₀ := imaginaryForms)
    (h.frameVolume_le hf hδ) (h.frameVolume_ge hf hδ) (by norm_num)
  have h2 := h.norm_linearization_sub_le hδ ht ht' hPP' hN hL hA hd hD hD''
    (T := T.toContinuousLinearMap) hT3 (S := S.toContinuousLinearMap) hS3
  set D₁ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
      S.symm.toContinuousLinearMap ∘L D' ∘L T.toContinuousLinearMap
  have h3 : ‖D₁ - D‖ < ε := by
    have h4 : ∀ J, ‖(D₁ - D) J‖ ≤
        64 * (C * min (1 / 8) (ε / (64 * (|C| + 1)) / 2)) * ‖J‖ := fun J => by
      have h5 : (D₁ - D) J = S.symm (D' (T J) - S (D J)) := by simp [D₁]
      rw [h5, mul_assoc]
      exact (hS2 _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ h2 J)
        (by positivity))
    have h5 := norm_nonneg (D' ∘L T.toContinuousLinearMap - S.toContinuousLinearMap ∘L D)
    refine (ContinuousLinearMap.opNorm_le_bound _ (by linarith) h4).trans_lt ?_
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    calc _ ≤ 64 * ((|C| + 1) * (ε / (64 * (|C| + 1)) / 2)) := by
          gcongr
          · exact (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
          · exact min_le_right _ _
      _ = ε / 2 := by field_simp
  obtain ⟨h4, h5⟩ := h1 (y := D₁) (by rwa [dist_eq_norm])
  have h6 := EllipticFredholm.isFredholm_conj h4 T S
  have h7 : S.toContinuousLinearMap ∘L D₁ ∘L T.symm.toContinuousLinearMap = D' := by
    ext J : 1
    simp [D₁]
  rw [← h5]
  have h8 := h6.2.1
  rwa [h7] at h8

section Ends

variable {f : Fin 4 → (x : M) → TangentSpace I x} {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}
  {K : Set M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [Nonempty M] in
/-- **A frame which is equal to `e` far out** has the same torus ends. -/
theorem IsEndSystem.exists_inFrame (h : IsEndSystem τ Φ) (hK : IsCompact K)
    (hf : ∀ x ∉ K, ∀ i, f i x = e i x) :
    ∃ (c : ℝ) (Ψ : κ → TorusEnd f G), IsEndSystem (fun x => τ x - c) Ψ := by
  obtain ⟨b, hb⟩ := (hK.image h.contMDiff.continuous).bddAbove
  set c := max b 0
  have hc : 0 ≤ c := le_max_right _ _
  have h1 : ∀ k t x, 0 < t → ∀ i, f i ((Φ k).after hc |>.toFun (t, x)) =
      e i ((Φ k).after hc |>.toFun (t, x)) := fun k t x ht => by
    refine hf _ fun hx => ?_
    have h2 := hb (mem_image_of_mem τ hx)
    have h3 : τ (((Φ k).after hc).toFun (t, x)) = t + c :=
      h.height k (t + c) x (add_pos_of_pos_of_nonneg ht hc)
    linarith [le_max_left b 0]
  refine ⟨c, fun k => { (Φ k).after hc with
    mfderiv_toFun := fun t x i ht => by
      simp only [h1 k t x ht]
      exact ((Φ k).after hc).mfderiv_toFun t x i ht }, ?_⟩
  exact
  { contMDiff := h.contMDiff.sub contMDiff_const
    smul := fun g x => by rw [h.smul]
    height := fun k t x ht =>
      sub_eq_of_eq_add (h.height k (t + c) x (add_pos_of_pos_of_nonneg ht hc))
    exists_eq := fun x hx => by
      obtain ⟨k, y, hy⟩ := h.exists_eq x (hc.trans_lt (sub_pos.1 hx))
      refine ⟨k, y, ?_⟩
      show (Φ k).toFun (τ x - c + c, y) = x
      rw [sub_add_cancel, hy]
    disjoint := fun k l t x y ht hk =>
      h.disjoint k l (t + c) x y (add_pos_of_pos_of_nonneg ht hc) hk
    isCompact_le := fun R => by
      simpa only [sub_le_iff_le_add] using h.isCompact_le (R + c) }

variable [Fintype G] [Finite κ]

omit [Nonempty M] in
/-- The linearised equation for a frame which is equal to `e` far out is Fredholm. -/
theorem IsEndSystem.exists_isFredholm (h : IsEndSystem τ Φ) (ht : IsTwist e q) {g g' : G}
    (hgg : q g * q g' = -(q g' * q g)) (hA : IsConnection I q A) (hb : ∃ L, ∀ i x, ‖A i x‖ ≤ L)
    (hF : ∀ ε > 0, ∃ R, ∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ ε)
    (hf : IsLocalFrameOn I E ∞ f univ) (ht' : IsTwist f q) (hK : IsCompact K)
    (hKf : ∀ x ∉ K, ∀ i, f i x = e i x) :
    (∃ N, ∀ x i j k, |structureFunction hf i j k x| ≤ N) ∧
      DenseRange (smoothJet (twistForm q) imaginaryForms hf) ∧
      (∃ L, ∀ i x, ‖formIn he f A i x‖ ≤ L) ∧
      ∃ D, IsLinearization hf (0 : Perturbation (I := I) f q) (formIn he f A) D ∧ IsFredholm D := by
  obtain ⟨c, Ψ, hΨ⟩ := h.exists_inFrame hK hKf
  obtain ⟨N, hN⟩ := (hΨ.hasTranslations hf).exists_structureFunction_le hf (hΨ.isCompact_le 1)
  have h1 : ∀ x ∉ K, frameMatrix he f x = 1 := fun x hx =>
    frameMatrix_eq he fun i => by simp [Matrix.one_apply, hKf x hx i]
  have h2 : ∀ x ∉ K, ∀ i, formIn he f A i x = A i x := fun x hx i => by
    simp [formIn, h1 x hx, Matrix.one_apply]
  have hA' := hA.formIn ht ht' he hf
  obtain ⟨L, hL⟩ := hb
  have hb' : ∃ L, ∀ i x, ‖formIn he f A i x‖ ≤ L := by
    have h3 : ∀ i, ∃ C, ∀ x ∈ K, ‖formIn he f A i x‖ ≤ C := fun i =>
      hK.exists_bound_of_continuousOn (hA' i).1.continuous.continuousOn
    choose C hC using h3
    refine ⟨max L (∑ i, |C i|), fun i x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hC i x hx).trans (((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
          (le_max_right _ _))
    · exact (h2 x hx i ▸ hL i x).trans (le_max_left _ _)
  have hm : MemLp (deformationPotential hf (formIn he f A)) ∞ (frameVolume f) := by
    obtain ⟨L', hL'⟩ := hb'
    exact memLp_top_deformationPotential (fun i => (hA' i).1.continuous) hN hL'
  refine ⟨⟨N, hN⟩, denseRange_smoothJet ht' ht'.isIsometricAction_twistForm.isTwistedProjection
    (hΨ.isExhaustion hf), hb', deformationOperator ht' hA' hm, ?_,
      (hΨ.isFredholm_deformationOperator ht' hgg hN hA' hm fun ε hε => ?_).1⟩
  · intro J w hJ
    filter_upwards [coeFn_deformationOperator ht' hA' hm J, hJ.ae_eq] with x h4 h5
    have h6 : (0 : Perturbation (I := I) f q).deriv (formIn he f A) (components w) = 0 := rfl
    rw [h4, h5, h6, selfDualForm_zero, add_zero]
  · obtain ⟨R, hR⟩ := hF ε hε
    obtain ⟨b, hb⟩ := (hK.image h.contMDiff.continuous).bddAbove
    refine ⟨max R b - c, fun x hx i j => ?_⟩
    have hx' : max R b < τ x := by linarith
    have h3 : x ∉ K := fun h4 =>
      (hb (mem_image_of_mem τ h4)).not_gt ((le_max_right R b).trans_lt hx')
    rw [curvature_formIn fun i => (hA i).1.mdifferentiableAt (by simp), h1 x h3, rotated_one]
    exact hR x ((le_max_left R b).trans_lt hx') i j

/-- **The index is constant along a path of frames** which are equal to `e` far out. -/
theorem IsFramePath.index_eq {p : ℝ → Fin 4 → (x : M) → TangentSpace I x} (hp : IsFramePath he p K)
    (h : IsEndSystem τ Φ) (ht : IsTwist e q) {g g' : G} (hgg : q g * q g' = -(q g' * q g))
    (hA : IsConnection I q A) (hb : ∃ L, ∀ i x, ‖A i x‖ ≤ L)
    (hF : ∀ ε > 0, ∃ R, ∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ ε) (hK : IsCompact K)
    (hpt : ∀ t, IsTwist (p t) q) (t t' : ℝ)
    {D : TwistedJets (twistForm q) imaginaryForms (hp.isLocalFrameOn t) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (p t))}
    (hD : IsLinearization (hp.isLocalFrameOn t) (0 : Perturbation (I := I) (p t) q)
      (formIn he (p t) A) D)
    {D' : TwistedJets (twistForm q) imaginaryForms (hp.isLocalFrameOn t') →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (p t'))}
    (hD' : IsLinearization (hp.isLocalFrameOn t') (0 : Perturbation (I := I) (p t') q)
      (formIn he (p t') A) D') : D'.toLinearMap.index = D.toLinearMap.index := by
  have h1 := fun t => h.exists_isFredholm ht hgg hA hb hF (hp.isLocalFrameOn t) (hpt t) hK
    fun x hx i => hp.eq_of_notMem t i hx
  choose hN hd hL T hT hT' using h1
  have h2 : IsLocallyConstant fun t => (T t).toLinearMap.index := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨N, hN⟩ := hN t₀
    obtain ⟨L, hL⟩ := hL t₀
    obtain ⟨δ, hδ, h3⟩ := (hT t₀).exists_index_eq (hpt t₀) hN hL
      (hA.formIn ht (hpt t₀) he (hp.isLocalFrameOn t₀)) (hd t₀) (hT' t₀)
    filter_upwards [hp.eventually_isFrameNear hK t₀ hδ] with t h4
    refine h3 (hp.isLocalFrameOn t) (hpt t) h4 (P' := 0) ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_
    rw [formIn_comp]
    exact hT t
  have h3 := h2.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t') (mem_univ t)
  rw [hD.eq (hd t) (hT t), hD'.eq (hd t') (hT t')]
  exact h3

/-- **The index does not depend on the frame** of a manifold with torus ends, as long as the metric
is not changed far out. -/
theorem IsEndSystem.index_eq_of_frames (h : IsEndSystem τ Φ) {κ' : Type*} {τ' : M → ℝ}
    {Φ' : κ' → TorusEnd f G} (h' : IsEndSystem τ' Φ') {hf : IsLocalFrameOn I E ∞ f univ}
    (ht : IsTwist e q) (ht' : IsTwist f q) {g g' : G} (hgg : q g * q g' = -(q g' * q g))
    (hK : IsCompact K)
    (hO : ∀ x ∉ K, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hdet : ∀ x, 0 < (frameMatrix he f x).det)
    (hA : IsConnection I q A) (hb : ∃ L, ∀ i x, ‖A i x‖ ≤ L)
    (hF : ∀ ε > 0, ∃ R, ∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ ε)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : IsLinearization he (0 : Perturbation (I := I) e q) A D)
    {D' : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hD' : IsLinearization hf (0 : Perturbation (I := I) f q) (formIn he f A) D') :
    D'.toLinearMap.index = D.toLinearMap.index := by
  obtain ⟨p, hp, hp0, hpt, hp1⟩ := exists_isFramePath he hf hO hdet ht ht'
  replace hp0 : p 0 = e := funext fun i => funext fun x => hp0 i x
  have hp1' := hp.isLocalFrameOn 1
  obtain ⟨-, hd, -, D₁, hD₁, hD₁'⟩ := h.exists_isFredholm ht hgg hA hb hF hp1' (hpt 1) hK
    fun x hx i => hp.eq_of_notMem 1 i hx
  have h1 : D₁.toLinearMap.index = D.toLinearMap.index := by
    subst hp0
    have h2 : formIn he (p 0) A = A := by
      have h3 : ∀ x, frameMatrix he (p 0) x = 1 := fun x =>
        frameMatrix_eq he fun i => by simp [Matrix.one_apply]
      funext i x
      simp [formIn, h3, Matrix.one_apply]
    exact hp.index_eq h ht hgg hA hb hF hK hpt 0 1 (h2.symm ▸ hD) hD₁
  have h2 : IsIsometry G hp1' f f (Diffeomorph.refl I M ∞) :=
    ⟨⟨fun _ _ => rfl, fun x i => DFunLike.congr_fun (mfderiv_id (I := I)) (f i x)⟩, hp1 hp1'⟩
  have hR : ∀ i j, IsBoundedFunction (p 1) fun x => frameMatrix hp1' f x i j := by
    obtain ⟨c, Ψ, hΨ⟩ := h.exists_inFrame hK fun x hx i => hp.eq_of_notMem 1 i hx
    refine isBoundedFunction_frameMatrix (hf := hf)
      (fun x => (Matrix.mem_specialOrthogonalGroup_iff.1 (hp1 hp1' x)).1) (fun i j k =>
        (hΨ.hasTranslations hp1').isBoundedFunction hp1' (hΨ.isCompact_le 1)
          (contMDiff_structureFunction hp1' i j k) fun σ hσ x hx =>
            (hσ.structureFunction_eq hx i j k).symm) fun i j k =>
        (h'.hasTranslations hf).isBoundedFunction hf (h'.isCompact_le 1)
          (contMDiff_structureFunction hf i j k) fun σ hσ x hx =>
            (hσ.structureFunction_eq hx i j k).symm
  obtain ⟨S, hS⟩ := h2.exists_pushLp (hpt 1) ht' fun i j => isBoundedFunction_valueTurn hp1' hR i j
  obtain ⟨T, hT⟩ := h2.exists_pushJets hf (hpt 1) ht' hf hR
  have h3 : IsPushedTerm hp1' f (Diffeomorph.refl I M ∞) (0 : Perturbation (I := I) (p 1) q)
      (0 : Perturbation (I := I) f q) :=
    ⟨fun i x _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm,
      fun i x _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm⟩
  have h4 := (h2.isLinearization_push_iff hf h3 (hpt 1) ht' hT hS
    (hA.formIn ht (hpt 1) he hp1')).2 hD₁
  have h5 : pushForm hp1' f (Diffeomorph.refl I M ∞) (formIn he (p 1) A) = formIn he f A :=
    formIn_comp
  rw [h5] at h4
  rw [← h1, hD'.eq (denseRange_smoothJet ht' ht'.isIsometricAction_twistForm.isTwistedProjection
    (h'.isExhaustion hf)) h4]
  exact (EllipticFredholm.isFredholm_conj hD₁' T S).2.1

end Ends

end FurtherProofs.PropertyP
