/-
The halves of glued problems are cylindrical on the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck

/-!
# The halves of glued problems

Let problems on manifolds whose necks get longer and longer be glued from two given ones.  A point
of the neck of the left half is as far out on the right half as one likes, and there the metric does
not depend on the parameter.  So the left half is a cylinder from the beginning of the neck on.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfProblem.term_congr`: the perturbation on the left
  half depends on the slices of the neck only.
* `FurtherProofs.InstantonKnot.LongNeck.isSlicewise_of_isGluedProblem`: the same for the problem.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace lateTime hasDerivAt_lateTime lateTime_of_nonpos
  lateTime_of_ge lateTime_pos_iff contDiff_lateTime)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The late time is negative before the time `2`. -/
private theorem two_le_of_lateTime_nonneg {t : ℝ} (h : 0 ≤ lateTime t) : 2 ≤ t := by
  by_contra! h2
  rcases le_or_gt t 0 with h0 | h0
  · rw [lateTime_of_nonpos h0] at h
    linarith
  · have h3 : StrictMonoOn lateTime (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_lateTime.continuous.continuousOn
        fun u hu => by
          rw [interior_Ici, mem_Ioi] at hu
          rw [(hasDerivAt_lateTime u).deriv]
          exact Real.smoothTransition.pos_of_pos (half_pos hu)
    have h4 := h3 (mem_Ici.2 h0.le) (mem_Ici.2 zero_le_two) h2
    rw [lateTime_of_ge le_rfl, sub_self] at h4
    exact h.not_gt h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The points where a metric is the given one are a closed set. -/
theorem MetricFrame.Stretch.isClosed_eq_one {n : ℕ} {T : MetricFrame I M n} (G : T.Stretch) :
    IsClosed {x | G.toFun x = 1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨k, hk⟩ := T.exists_mem_source x
  have hy {y : M} : T.turn k y * G.toFun y * (T.turn k y)ᵀ = 1 ↔ G.toFun y = 1 := by
    have h1 := T.transpose_mul_turn k y
    refine ⟨fun h => ?_, fun h => by rw [h, mul_one, T.turn_mul_transpose k y]⟩
    calc G.toFun y = ((T.turn k y)ᵀ * T.turn k y) * G.toFun y * ((T.turn k y)ᵀ * T.turn k y) := by
          rw [h1, one_mul, mul_one]
      _ = (T.turn k y)ᵀ * (T.turn k y * G.toFun y * (T.turn k y)ᵀ) * T.turn k y := by
          simp only [mul_assoc]
      _ = 1 := by rw [h, mul_one, h1]
  have h3 : ContinuousOn (fun y => T.turn k y * G.toFun y * (T.turn k y)ᵀ) (T.source k) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (G.contMDiffOn k i j).continuousOn
  filter_upwards [(h3.continuousAt ((T.isOpen_source k).mem_nhds hk)).eventually_ne
    fun h => hx (hy.1 h)] with y h4 h5
  exact h4 (hy.2 h5)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {s : L → ℝ}

/-- Near each point where the time on some ends is not negative it is positive somewhere. -/
theorem IsEndTime.mem_closure {n : ℕ} {T : MetricFrame I₁ L (n + 1)} {K : Type*} {Φ : K → T.End J}
    (h : IsEndTime Φ s) {x : L} (hx : 0 ≤ s x) : x ∈ closure {y | 0 < s y} := by
  by_cases hxΦ : x ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hxΦ
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
      ⟨_, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩
    rw [h.apply_map k p hp] at hx
    have h2 := two_le_of_lateTime_nonneg hx
    have h3 : Tendsto (fun δ : ℝ => (p.1 + (Φ k).sign * δ, p.2)) (𝓝[>] 0) (𝓝 p) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto (((Φ k).map.continuousAt hp).tendsto.comp h3) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h4 : (Φ k).sign * (p.1 + (Φ k).sign * δ) = (Φ k).sign * p.1 + δ := by
      rw [mul_add, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
    have h5 : 0 < δ := hδ
    change 0 < s ((Φ k).map (p.1 + (Φ k).sign * δ, p.2))
    rw [h.apply_map k _ (((Φ k).mem_source_map _).2 ?_), h4, lateTime_pos_iff]
    · linarith
    · rw [h4]
      linarith
  · rw [h.eq_neg_one x hxΦ] at hx
    norm_num at hx

namespace LongNeck

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s' : R → ℝ} {F' : QuaternionBundle T'}

section Half

variable {T : MetricFrame I M 4} {r : ℝ} {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ' Φ'}
  {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}

/-- **The perturbation on the left half** depends on the slices of the neck only. -/
theorem IsHalfProblem.term_congr [T2Space M] [SigmaCompactSpace M] (h : X.IsHalfProblem P P' π ϖ)
    (l : Λ) {A B : L → FormSpace} {x : L} (hA : F'.IsConnection A) (hB : F'.IsConnection B)
    (hx : s x < 2 * r) (hAB : ∀ y, max 0 (s y) = max 0 (s x) → A y = B y) :
    P'.term (π l) A x = P'.term (π l) B x := by
  have hb : max 0 (s x) < 2 * r := max_lt (mul_pos two_pos X.pos) hx
  obtain ⟨C, hC, hCA⟩ := QuaternionBundle.exists_isConnection_comp h.isIdentification.symm hA
    (C := {y | X.time y ≤ max 0 (s x) - r})
    (isClosed_le X.isNeckTime.contMDiff.continuous continuous_const) fun y hy => by
      rw [OpenPartialHomeomorph.symm_source, X.isNeckHalf_left.target_eq]
      exact (show X.time y ≤ _ from hy).trans_lt (by linarith)
  have h1 (y : L) (hy : max 0 (s y) = max 0 (s x)) : C (X.left y) = A y := by
    have h2 : s y ≤ max 0 (s x) := hy ▸ le_max_right 0 (s y)
    have h3 : s y < 2 * r := h2.trans_lt hb
    have h4 := (hCA (X.left y) (by
      change X.time (X.left y) ≤ _
      rw [X.isNeckHalf_left.apply_eq y h3]
      linarith)).self_of_nhds
    rw [h4, Function.comp_apply, X.left.left_inv]
    rw [X.isNeckHalf_left.source_eq]
    exact h3
  rw [← h.term_eq l hC hA hx h1, h.term_eq l hC hB hx fun y hy => (h1 y hy).trans (hAB y hy)]

end Half

section Half

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {P : ∀ i, Problem (F i).theory Λ Φ} {P' : Problem F'.theory Λ' Φ'}
  {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {κ : Type*} {Ξ : κ → T'.End J}

/-- The left half of a problem depends on the slices of the neck only, if the necks get longer and
longer and the metrics do not change far out on the right half. -/
private theorem isSlicewise_of_isHalfProblem [l.NeBot] (hr : Tendsto r l atTop)
    (hP : ∀ i, (X i).IsHalfProblem (P i) P' π ϖ) (hπ : Function.Surjective π)
    (hs : IsEndTime Ξ s) (C : ℝ) (hC : ∀ i m x, C < s' x → s' x < 2 * r i →
      ((P i).metric m).toFun ((X i).right x) = 1) : P'.IsSlicewise s where
  metric_eq_one l' x hx := by
    obtain ⟨m, rfl⟩ := hπ l'
    refine closure_minimal (fun y hy => ?_) (P'.metric (π m)).isClosed_eq_one (hs.mem_closure hx)
    obtain ⟨i, hi, hi'⟩ := ((hr.eventually_gt_atTop (s y)).and
      (hr.eventually_gt_atTop ((s y + C) / 2))).exists
    have h0 : 0 < s y := hy
    have h2 : s y < 2 * r i := by linarith
    have h3 := (X i).isNeckHalf_left.apply_eq y h2
    have h4 : (X i).left y ∈ (X i).right.target := by
      rw [(X i).isNeckHalf_right.target_eq]
      exact show -(X i).time _ < _ by linarith
    have h5 := (X i).right.map_target h4
    rw [(X i).isNeckHalf_right.source_eq] at h5
    have h6 := (X i).isNeckHalf_right.apply_eq _ h5
    rw [(X i).right.right_inv h4, h3] at h6
    refine ((hP i).metric_eq m h2).symm.trans ?_
    rw [← (X i).right.right_inv h4]
    exact hC i m _ (by linarith) h5
  term_eq l' A B x hA hB hAB := by
    obtain ⟨m, rfl⟩ := hπ l'
    obtain ⟨i, hi, hi'⟩ := ((hr.eventually_gt_atTop (s x)).and (hr.eventually_gt_atTop 0)).exists
    exact (hP i).term_congr m hA hB (by linarith) hAB

end Half

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace R] [BorelSpace R] {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Q' : Family F' Λ'}
  {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **The halves of glued problems** depend on the slices of the neck only, if the necks get longer
and longer. -/
theorem isSlicewise_of_isGluedProblem [l.NeBot]
    (hQ : ∀ i, (X i).IsGluedProblem ((Q i).problem (c i)) (Q'.problem c') (Q''.problem c''))
    (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') :
    (Q'.problem c').IsSlicewise s ∧ (Q''.problem c'').IsSlicewise s' := by
  obtain ⟨i₀⟩ : Nonempty ι := l.nonempty_of_neBot
  obtain ⟨C', hC'⟩ := (Q'.isCompact_core.image
    (X i₀).isNeckTime_left.contMDiff.continuous).bddAbove
  obtain ⟨C'', hC''⟩ := (Q''.isCompact_core.image
    (X i₀).isNeckTime_right.contMDiff.continuous).bddAbove
  refine ⟨isSlicewise_of_isHalfProblem hr (fun i => (hQ i).left) Prod.fst_surjective
    (hX i₀).isEndTime_left C'' fun i m x hx hxr => ?_, isSlicewise_of_isHalfProblem
      (X := fun i => (X i).swap) hr (fun i => (hQ i).right) Prod.snd_surjective
        (hX i₀).isEndTime_right C' fun i m x hx hxr => ?_⟩
  · exact ((hQ i).right.metric_eq m hxr).trans (Q''.metric_eq_one _ fun hxQ =>
      hx.not_ge (hC'' (mem_image_of_mem s' hxQ)))
  · exact ((hQ i).left.metric_eq m hxr).trans (Q'.metric_eq_one _ fun hxQ =>
      hx.not_ge (hC' (mem_image_of_mem s hxQ)))

end LongNeck

end FurtherProofs.InstantonKnot
