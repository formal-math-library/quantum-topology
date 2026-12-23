/-
Complex structures on a product end and the index.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.EvenIndex

/-!
# Complex structures on a product end

Left multiplication of the form part by a field `s` of imaginary unit quaternions is a complex
structure on the values of forms.  If it does not depend on the time on a product end, its
commutator with the deformation operator there is that of a field `c` on the slices with the
operator on the slices.  So if a term of order zero on the slices makes the latter vanish, the index
of the deformation operator with a corresponding term is even.

## Main results

* `FurtherProofs.PropertyP.even_index_of_leftCommutator`: complex linear outside a compact set.
* `FurtherProofs.PropertyP.IsProductEnd.formTurn_leftCommutator`: the commutator.
* `FurtherProofs.PropertyP.IsProductEnd.exists_hasSliceLimit_even_index`: the index.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Rotations of the frame carry different quaternions to different ones. -/
theorem quaternionTurn_injective {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) : Function.Injective (quaternionTurn R) :=
  fun s t hst => by
    have h1 := congrArg (Rᵀ * ·) ((mul_leftMatrix hR s).trans (hst ▸ (mul_leftMatrix hR t).symm))
    simp only [← mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1, one_mul] at h1
    have h2 (i) := congrFun (congrFun h1 i) 0
    exact Quaternion.ext _ _ (h2 0) (h2 1) (h2 2) (h2 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {s : M → ℍ[ℝ]} {c : N → ℍ[ℝ]}

section Even

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [Fintype G] {he : IsLocalFrameOn I E ∞ e univ}
  (ht : IsTwist e q) {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)} {A : M → FormSpace →L[ℝ] FormSpace}

/-- **The index is even** if the deformation operator with a further field is complex linear outside
a compact set. -/
theorem even_index_of_leftCommutator (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs2 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x)
    (hsC : ∃ C, ∀ i x, ‖frameDeriv e i s x‖ ≤ C) (hA : Continuous A)
    (hAm : MemLp A ∞ (frameVolume e))
    (hAr : IsTwistedField A (twistForm q) imaginaryForms (twistForm q) imaginaryForms) {K : Set M}
    (hK : IsCompact K) (hKA : ∀ x ∉ K, ∀ v,
      leftCommutator he s x v + (A x (formLeft (s x) v) - formLeft (s x) (A x v)) = 0)
    (hT : IsFredholm (deformationOperator ht h0 hm + twistedField (frameVolume e) A hAm hAr ∘L
      twistedValue (twistForm q) imaginaryForms he)) :
    Even (deformationOperator ht h0 hm + twistedField (frameVolume e) A hAm hAr ∘L
      twistedValue (twistForm q) imaginaryForms he).toLinearMap.index := by
  have hd : ∀ i x, frameDeriv e i (fun x => formLeft (s x)) x = formLeft (frameDeriv e i s x) :=
    fun i x => frameDeriv_clm_apply (W := FormSpace →L[ℝ] FormSpace) e i
      isBoundedLinearMap_formLeft.toContinuousLinearMap (hs.mdifferentiableAt (by simp))
  have hn : ∀ x, ‖s x‖ = 1 := fun x => by
    have h1 := congrArg norm (hs2 x)
    rw [norm_mul, norm_neg, norm_one] at h1
    exact (mul_self_eq_one_iff.1 h1).resolve_right fun h2 => by linarith [norm_nonneg (s x)]
  have hSb : IsBoundedField e fun x => formLeft (s x) := by
    obtain ⟨C, hC⟩ := hsC
    have h1 : ContDiff ℝ ∞ formLeft := isBoundedLinearMap_formLeft.contDiff
    refine ⟨(h1.comp_contMDiff hs :), max 1 C, fun x =>
      ⟨(norm_formLeft_le _).trans ((hn x).le.trans (le_max_left _ _)), fun i => ?_⟩⟩
    rw [hd]
    exact (norm_formLeft_le _).trans ((hC i x).trans (le_max_right _ _))
  have hSr := isTwistedField_formLeft hsG q
  have hSS : ∀ x v, formLeft (s x) (formLeft (s x) v) = -v := fun x v => by
    rw [formLeft_formLeft, hs2, formLeft_neg_one]
  set σ : (Fin 4 → FormSpace) →L[ℝ] FormSpace := ∑ k, (deformationSymbol k).comp (.proj k)
  have hσ : ∀ v, σ v = ∑ k, deformationSymbol k (v k) := fun v => by simp [σ]
  have hP : Continuous (deformationPotential he 0) :=
    continuous_deformationPotential he fun _ => continuous_const
  have hB : Continuous fun x => deformationPotential he 0 x + A x := continuous_clm_apply.2 fun v =>
    (hP.clm_apply continuous_const).add (hA.clm_apply continuous_const)
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  refine (isAlmostComplex_of_local ht (σ := σ) hB (fun J => ?_) hSb hSr hSb hSr (fun x v => ?_) hK
    fun x hx v => ?_).even_index (twistedJetMul_comp_self he ht hSb hSr hSS)
      (twistedField_comp_self _ hSr hSS) hT
  · filter_upwards [Lp.coeFn_add (deformationOperator ht h0 hm J).1 (twistedField (frameVolume e) A
        hAm hAr (twistedValue (twistForm q) imaginaryForms he J)).1,
      coeFn_deformationOperator ht h0 hm J,
      coeFn_twistedField hAm hAr (twistedValue (twistForm q) imaginaryForms he J),
      SeibergWitten.coeFn_jetValue he J.1] with x h1 h2 h3 h4
    have h5 : (twistedValue (twistForm q) imaginaryForms he J).1 x = (J.1.1 x).1 := h4
    refine h1.trans ?_
    rw [Pi.add_apply, h2, h3, h5, hσ, add_assoc]
    rfl
  · simp only [hσ, deformationSymbol_formLeft, map_sum]
  · have h1 := hKA x hx v
    simp only [leftCommutator, add_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply,
      ContinuousLinearMap.comp_apply] at h1
    simp only [hσ, hd, add_apply, map_add]
    rw [← sub_eq_zero, ← h1]
    abel

end Even

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ)
include h

/-- **The commutator on a product end** with left multiplication by a function which does not depend
on the time. -/
theorem formTurn_leftCommutator (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hsc : ∀ t y, 0 < t → quaternionTurn (R y) (s (j (t, y))) = c y) {p : ℝ × N} (hp : 0 < p.1)
    (v : FormSpace) : formTurn (valueTurn (R p.2)) (leftCommutator he s (j p) v) =
      ∑ k, sliceSymbol k (formLeft (frameDeriv f k c p.2) (formTurn (R p.2) v)) +
        (sliceField hf p.2 (formLeft (c p.2) (formTurn (R p.2) v)) -
          formLeft (c p.2) (sliceField hf p.2 (formTurn (R p.2) v))) := by
  have hw₁ : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => formLeft (s x) v :=
    (isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply contMDiff_const
  have hw₀ : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun _ : M => v := contMDiff_const
  have hW : ContMDiff J 𝓘(ℝ, FormSpace) ∞ fun y => formTurn (R y) v :=
    (contMDiff_formTurn h.contMDiff_turn).clm_apply contMDiff_const
  have h1 := h.formTurn_deformation hf he hp 0 hw₁
  have h0 := h.formTurn_deformation hf he hp 0 hw₀
  rw [← deformationAt_eq (hw₁.mdifferentiableAt (by simp))] at h1
  rw [← deformationAt_eq (hw₀.mdifferentiableAt (by simp))] at h0
  have h2 : ∀ t y, 0 < t → formTurn (R y) (formLeft (s (j (t, y))) v) =
      formLeft (c y) (formTurn (R y) v) := fun t y ht => by
    rw [formTurn_formLeft (h.turn_mem y), hsc t y ht]
  have h3 : deriv (fun t => formTurn (R p.2) (formLeft (s (j (t, p.2))) v)) p.1 = 0 := by
    have h4 : (fun t => formTurn (R p.2) (formLeft (s (j (t, p.2))) v)) =ᶠ[𝓝 p.1]
        fun _ => formLeft (c p.2) (formTurn (R p.2) v) := by
      filter_upwards [lt_mem_nhds hp] with t ht using h2 t p.2 ht
    rw [h4.deriv_eq, deriv_const]
  have h4 : ∀ k, frameDeriv f k (fun y => formLeft (c y) (formTurn (R y) v)) p.2 =
      formLeft (frameDeriv f k c p.2) (formTurn (R p.2) v) +
        formLeft (c p.2) (frameDeriv f k (fun y => formTurn (R y) v) p.2) := fun k =>
    frameDeriv_fun_bilin f k isBoundedLinearMap_formLeft.toContinuousLinearMap
      (hc.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  have h5 : leftCommutator he s (j p) v = deformationAt he 0 (fun x => formLeft (s x) v) (j p) -
      formLeft (s (j p)) (deformationAt he 0 (fun _ => v) (j p)) := by
    have h6 : ∀ k, frameDeriv e k (fun x => formLeft (s x) v) (j p) =
        formLeft (frameDeriv e k s (j p)) v := fun k =>
      frameDeriv_clm_apply e k (isBoundedLinearMap_formLeft.toContinuousLinearMap.flip v)
        (hs.mdifferentiableAt (by simp))
    simp [deformationAt, h6, leftCommutator, frameDeriv_fun_const, add_sub_assoc]
  rw [h5, map_sub, valueTurn_formLeft (h.turn_mem p.2), hsc p.1 p.2 hp, h1, h0, h3]
  have h6 : ∀ k w, sliceSymbol k (formLeft (c p.2) w) = formLeft (c p.2) (sliceSymbol k w) :=
    fun k w => deformationSymbol_formLeft (c p.2) k.succ w
  have h7 : halfField hf sliceSymbol p.2 (formLeft (c p.2) (formTurn (R p.2) v)) =
      formLeft (c p.2) (halfField hf sliceSymbol p.2 (formTurn (R p.2) v)) := by
    simp [halfField, h6]
  have h8 : (WithLp.toLp 2 fun i => (0 : Fin 4 → M → ℍ[ℝ]) i (j p)) = (0 : FormSpace) := rfl
  simp only [h2 _ _ hp, h4, h8, map_zero, add_zero, deriv_const, zero_add, map_add, map_sum, h6,
    add_apply, h7, Finset.sum_add_distrib]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
include he in
/-- Functions which do not depend on the time on a product end have bounded derivatives. -/
theorem exists_forall_norm_frameDeriv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hτ : IsExhaustion e τ) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hwt : ∀ t y, 0 < t → w (j (t, y)) = w (j (1, y))) :
    ∃ C, ∀ i x, ‖frameDeriv e i w x‖ ≤ C := by
  have hd : ∀ i, Continuous (frameDeriv e i w) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp)
  obtain ⟨C, hC⟩ := (hτ.isCompact_le 1).exists_bound_of_continuousOn
    (continuous_pi hd).continuousOn
  have hle : ∀ i x, τ x ≤ 1 → ‖frameDeriv e i w x‖ ≤ C := fun i x hx =>
    (norm_le_pi_norm (fun i => frameDeriv e i w x) i).trans (hC x hx)
  refine ⟨C, fun i x => ?_⟩
  rcases le_or_gt (τ x) 1 with hx | hx
  · exact hle i x hx
  · obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × N, 0 < p.1 ∧ j p = x := by
      have h1 : x ∈ j.target := h.target_eq ▸ one_pos.trans hx
      exact ⟨j.symm x, (h.source_eq ▸ j.map_target h1 : j.symm x ∈ Ioi 0 ×ˢ univ).1, j.right_inv h1⟩
    have hg : ContMDiff J 𝓘(ℝ, V) ∞ fun y => w (j (1, y)) := fun y =>
      (hw _).comp y ((h.contMDiffAt (p := (1, y)) one_pos).comp y
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt)
    have h1 : ∀ t : ℝ, 0 < t → frameDeriv e i w (j (t, p.2)) =
        mfderiv J 𝓘(ℝ, V) (fun y => w (j (1, y))) p.2 (turnedFrame f R i (1, p.2)).2 :=
      fun t ht => by
        have h2 : (fun p => w (j p)) =ᶠ[𝓝 (t, p.2)] (fun y => w (j (1, y))) ∘ Prod.snd := by
          filter_upwards [(continuous_fst.tendsto (t, p.2)).eventually (lt_mem_nhds ht)] with p hp
          exact hwt p.1 p.2 hp
        rw [← h.frameDeriv_comp (p := (t, p.2)) ht (hw.mdifferentiableAt (by simp)) i,
          frameDeriv, h2.mfderiv_eq, mfderiv_comp (t, p.2) (hg.mdifferentiableAt (by simp))
          mdifferentiableAt_snd, mfderiv_snd]
        rfl
    rw [← Prod.mk.eta (p := p), h1 p.1 hp, ← h1 1 one_pos]
    exact hle i _ (h.height (1, p.2) one_pos).le

/-- The commutator on the end with a further field vanishes if it does on the slices. -/
theorem leftCommutator_add_eq_zero (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hsc : ∀ t y, 0 < t → quaternionTurn (R y) (s (j (t, y))) = c y)
    {k : N → FormSpace →L[ℝ] FormSpace}
    (hkc : ∀ y v, ∑ l, sliceSymbol l (formLeft (frameDeriv f l c y) v) +
      (sliceField hf y (formLeft (c y) v) - formLeft (c y) (sliceField hf y v)) +
        (k y (formLeft (c y) v) - formLeft (c y) (k y v)) = 0)
    {A : FormSpace →L[ℝ] FormSpace} {x : M} (hx : 0 < τ x)
    (hA : ∀ v, formTurn (valueTurn (R (j.symm x).2)) (A v) =
      k (j.symm x).2 (formTurn (R (j.symm x).2) v)) (v : FormSpace) :
    leftCommutator he s x v + (A (formLeft (s x) v) - formLeft (s x) (A v)) = 0 := by
  have hx0 : x ∈ j.target := h.target_eq ▸ hx
  have hp : 0 < (j.symm x).1 := (h.source_eq ▸ j.map_target hx0 : j.symm x ∈ Ioi 0 ×ˢ univ).1
  have hR := h.turn_mem (j.symm x).2
  have hcx : quaternionTurn (R (j.symm x).2) (s x) = c (j.symm x).2 := by
    rw [← hsc _ (j.symm x).2 hp, Prod.mk.eta, j.right_inv hx0]
  have h1 := h.formTurn_leftCommutator hf he hs hc hsc hp v
  rw [j.right_inv hx0] at h1
  have h2 := hkc (j.symm x).2 (formTurn (R (j.symm x).2) v)
  rw [← h1, ← hcx, ← formTurn_formLeft hR, ← hA, ← hA, ← valueTurn_formLeft hR, ← map_sub,
    ← map_add] at h2
  rw [← norm_eq_zero, ← norm_formTurn_valueTurn hR, h2, norm_zero]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] (ht : IsTwist e q)
  (ht' : IsTwist f q) {k : N → FormSpace →L[ℝ] FormSpace}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] in
include he ht ht' in
/-- A field on the manifold which is the field `k` on each slice. -/
theorem exists_field (hτ : Continuous τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hk : Continuous k)
    (hkr : IsTwistedField k (twistForm q) imaginaryForms (twistForm q) imaginaryForms) :
    ∃ A : M → FormSpace →L[ℝ] FormSpace, Continuous A ∧ MemLp A ∞ (frameVolume e) ∧
      IsTwistedField A (twistForm q) imaginaryForms (twistForm q) imaginaryForms ∧
      (∀ x, τ x ≤ 0 → A x = 0) ∧ ∀ x, 1 < τ x → ∀ v,
        formTurn (valueTurn (R (j.symm x).2)) (A x v) =
          k (j.symm x).2 (formTurn (R (j.symm x).2) v) := by
  obtain ⟨hS, -, -⟩ := h.isTurnField he ht ht'
  obtain ⟨hS', hS1', -⟩ := h.isTurnField_value he ht ht'
  set F := endField τ j (fun y => formTurn (R y)ᵀ) (fun y => formTurn (valueTurn (R y))ᵀ) k
  set θ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  set A : M → FormSpace →L[ℝ] FormSpace := fun x => θ (τ x) • F x
  have hθ : Continuous θ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hF : ContinuousOn F {x | 0 < τ x} := by
    have h1 : Continuous fun y => formTurn (valueTurn (R y))ᵀ ∘L k y ∘L
        ContinuousLinearMap.adjoint (formTurn (R y)ᵀ) :=
      hS'.contMDiff.continuous.clm_comp (hk.clm_comp
        (ContinuousLinearMap.adjoint.continuous.comp hS.contMDiff.continuous))
    exact (h1.comp_continuousOn (continuous_snd.comp_continuousOn
      (h.target_eq ▸ j.continuousOn_symm))).congr fun x hx => endField_of_pos hx
  have hA : Continuous A := by
    refine continuous_clm_apply.2 fun v => continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : 0 < τ x
    · have h1 : ContinuousAt F x := hF.continuousAt
        ((isOpen_lt continuous_const hτ).mem_nhds hx)
      exact (hθ.comp hτ).continuousAt.smul (h1.clm_apply continuousAt_const)
    · refine (continuousAt_const (y := (0 : FormSpace))).congr ?_
      filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds
        (show τ x < 1 / 2 by linarith [not_lt.1 hx])] with y hy
      have h1 : θ (τ y) = 0 := Real.smoothTransition.zero_of_nonpos (by
        have h2 : τ y < 1 / 2 := hy
        linarith)
      show 0 = θ (τ y) • F y v
      rw [h1, zero_smul]
  refine ⟨A, hA, ?_, ?_, fun x hx => ?_, fun x hx v => ?_⟩
  · refine MemLp.mono (f := A) (h.memLp_top_endField (e := e) hS hS' hk) hA.aestronglyMeasurable
      (ae_of_all _ fun x => (A x).opNorm_le_bound (norm_nonneg (F x)) fun v => ?_)
    show ‖θ (τ x) • F x v‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      ((F x).le_opNorm v)
  · have h1 := h.isTwistedField_endField hS hS' hkr
    refine ⟨fun x v hv => imaginaryForms.smul_mem _ (h1.mem x v hv), fun g x v => ?_⟩
    show θ (τ (g • x)) • F (g • x) (twistForm q g v) = twistForm q g (θ (τ x) • F x v)
    rw [hτG, h1.smul, map_smul]
  · have h1 : F x = 0 := endField_of_nonpos hx.not_gt
    refine ContinuousLinearMap.ext fun v => ?_
    show θ (τ x) • F x v = 0
    rw [h1, _root_.zero_apply, smul_zero]
  · have h1 : θ (τ x) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : F x = _ := endField_of_pos (one_pos.trans hx)
    show formTurn _ (θ (τ x) • F x v) = _
    rw [h1, one_smul, h2, adjoint_formTurn, Matrix.transpose_transpose]
    exact hS1' _ _

variable [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [Fintype G]
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}

/-- **The index is even** if the operator on the slices commutes with the complex structure. -/
theorem exists_hasSliceLimit_even_index (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs2 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x)
    (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hsc : ∀ t y, 0 < t → quaternionTurn (R y) (s (j (t, y))) = c y) (hk : Continuous k)
    (hkm : MemLp k ∞ (frameVolume f))
    (hkr : IsTwistedField k (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
    (hks : ∀ y v w, ⟪k y v, w⟫ = ⟪v, k y w⟫)
    (hkc : ∀ y v, ∑ l, sliceSymbol l (formLeft (frameDeriv f l c y) v) +
      (sliceField hf y (formLeft (c y) v) - formLeft (c y) (sliceField hf y v)) +
        (k y (formLeft (c y) v) - formLeft (c y) (k y v)) = 0) :
    ∃ B, h.HasSliceLimit hf he ht ht' B (twistedField (frameVolume f) k hkm hkr) ∧
      (IsFredholm (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he) →
          Even (deformationOperator ht h0 hm +
            B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index) := by
  obtain ⟨A, hA, hAm, hAr, -, hAx⟩ := h.exists_field he ht ht' hτ.contMDiff.continuous hτG hk hkr
  refine ⟨twistedField (frameVolume e) A hAm hAr, h.hasSliceLimit_twistedField hf he ht ht' hAm hAr
    hk hkm hkr hks fun ε hε => ⟨1, fun x hx => ?_⟩, fun hT => ?_⟩
  · refine (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_).trans hε.le
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, hAx x hx, zero_mul, norm_le_zero_iff]
    exact sub_self _
  · exact even_index_of_leftCommutator ht hs hs2 hsG (h.exists_forall_norm_frameDeriv_le he hτ hs
      fun t y ht => quaternionTurn_injective (h.turn_mem y) ((hsc t y ht).trans
        (hsc 1 y one_pos).symm)) hA hAm hAr (hτ.isCompact_le 1) (fun x hx =>
          have hx1 : 1 < τ x := not_le.1 hx
          h.leftCommutator_add_eq_zero hf he hs hc hsc hkc (one_pos.trans hx1) (hAx x hx1)) hT

end IsProductEnd

end FurtherProofs.PropertyP
