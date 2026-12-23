/-
The spectral flow from a small number to small loops in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.SmallLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.MovedLevel

/-!
# Small loops in another frame

On the neck of genus two let the weights of the loops be small and not positive.  Then also in
another frame the flow from a small positive number to a critical point is given by the number of
its negative signs, up to a multiple of four.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.exists_norm_operator_moved_sq_le`: the size of the second
  derivative in another frame.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_forall_boundedFlow_moved_eq`: the flow.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame chernSimons matForm l2Inner)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

private theorem norm_sq_le_mul_inner_of_le {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] {v w : 𝓗} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ‖w‖ ^ 2 ≤ a * ⟪w, v⟫) : ‖w‖ ^ 2 ≤ b * ⟪w, v⟫ := by
  rcases le_or_gt 0 ⟪w, v⟫ with h0 | h0
  · exact h.trans (mul_le_mul_of_nonneg_right hab h0)
  · have h1 : w = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((h.trans (mul_nonpos_of_nonneg_of_nonpos ha h0.le)).antisymm (sq_nonneg _)))
    simp [h1]

/-- A flow which is given by a level. -/
private theorem eq_of_sub_eq {F n : ℤ} {m : ℕ} {c : ℝ} (h : F - c = ((0 - m : ℤ) : ℝ))
    (hc : c = 4 * n) : F = 4 * n - m := by
  rw [hc, sub_eq_iff_eq_add] at h
  have h1 : F = 0 - m + 4 * n := by exact_mod_cast h
  omega

omit [T2Space N] in
/-- The mean square of the components in another frame. -/
theorem exists_integral_matForm_cofactorField_le (e f : OrientedFrame o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Form N, (∀ i, Continuous (V i)) →
      ∫ y, ∑ i, ‖matForm (cofactorField e f) V i y‖ ^ 2 ∂frameVolume f.toFun ≤
        C * ∫ y, ∑ i, ‖V i y‖ ^ 2 ∂frameVolume e.toFun := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨C₁, hC₁, h1⟩ := exists_sum_norm_sq_matForm_le (T := cofactorField e f) fun a b =>
    (contMDiff_cofactorField e f a b).continuous
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_frameVolume_le e f
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun V hV => ?_⟩
  have hi : ∀ {F : N → ℝ}, Continuous F → Integrable F (frameVolume e.toFun) := fun hF =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : Continuous fun y => ∑ i, ‖matForm (cofactorField e f) V i y‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
      (contMDiff_cofactorField e f i j).continuous.smul (hV j)).norm.pow 2
  have h4 : Continuous fun y => ∑ i, ‖V i y‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hV i).norm.pow 2
  refine (h2 _ h3 fun y => Finset.sum_nonneg fun i _ => sq_nonneg _).trans ?_
  rw [mul_assoc, ← integral_const_mul C₁]
  exact mul_le_mul_of_nonneg_left (integral_mono (hi h3) (hi (continuous_const.mul h4))
    fun y => h1 _ y) hC₂

namespace SliceTerm

variable {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {S : SliceTerm e.isFrame q}

/-- The size of the derivative at a smooth form. -/
theorem norm_operator_smoothForm_sq {A : Form N} (ht : IsTwist e.toFun q)
    (hA : IsConnection (𝓡 3) q A) (w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    ‖S.operator hA (smoothForm e.isFrame q w)‖ ^ 2 =
      ∫ y, ∑ i, ‖S.deriv A (fun i => components w.1 i.succ) i y‖ ^ 2 ∂frameVolume e.toFun := by
  rw [← real_inner_self_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_operator (S := S) ht hA w.2 (coeFn_smoothForm w)] with y h1
  refine (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h1 h1).trans ?_
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [formDeriv, selfDualForm]

/-- **The size of the derivative** at the trivial connection in another frame. -/
theorem exists_norm_operator_moved_sq_le (ht : IsTwist e.toFun q) (ht' : IsTwist f.toFun q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SliceTerm e.isFrame q) (ε : ℝ),
      (∀ v, ‖S.operator (isConnection_zero _) v‖ ^ 2 ≤
        ε * ⟪S.operator (isConnection_zero _) v, v⟫) →
      ∀ v, ‖(S.moved ht ht').operator (isConnection_zero _) v‖ ^ 2 ≤
        C * ε * ⟪(S.moved ht ht').operator (isConnection_zero _) v, v⟫ := by
  obtain ⟨C, hC, h1⟩ := exists_integral_matForm_cofactorField_le e f
  refine ⟨C, hC, fun S ε h v => ?_⟩
  have hc : IsConnection (𝓡 3) q (0 : Form N) := isConnection_zero _
  set K := (S.moved ht ht').operator (isConnection_zero _)
  refine (denseRange_smoothForm (he := f.isFrame) ht').induction_on v
    (isClosed_le (K.continuous.norm.pow 2)
      (continuous_const.mul (K.continuous.inner continuous_id))) fun w => ?_
  have hb := (isConnection_succ w.2).matForm (contMDiff_transition f e) (ht'.transition_smul ht)
  obtain ⟨u, hu⟩ := exists_components_eq ht hb
  have h2 := h (smoothForm e.isFrame q u)
  rw [inner_operator_eq_l2Inner ht, norm_operator_smoothForm_sq ht, hu] at h2
  rw [inner_operator_eq_l2Inner ht', norm_operator_smoothForm_sq ht', moved_deriv,
    matForm_zero_right, l2Inner_matForm_cofactorField, mul_assoc]
  exact (h1 _ fun i => (S.isConnection_deriv hc hb i).1.continuous).trans
    (mul_le_mul_of_nonneg_left h2 hC)

end SliceTerm

variable [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low) {hκ : IsLoopProfile κ}
  {ht : IsTwist f.toFun pairTwist}

/-- The flow to the sum of the second derivatives with signs if the weights are not positive. -/
theorem boundedFlow_movedOperator_eq_sub (h0 : ∀ k t r, κ k t r ≤ 0) (hκ' : IsSmallProfile κ)
    {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK : K ∈ symmOps _) (s : Fin 3 → ℤˣ) :
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K (∑ k, loopSign s k • hN.movedOperator hκ ht k) =
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K (∑ k, hN.movedOperator hκ ht k) -
        Finset.card {k : Fin 2 | s (![1, 0] k) = -1} := by
  have h1 : ∀ s : Fin 3 → ℤˣ, ∑ k, loopSign s k • hN.movedOperator hκ ht k =
      ∑ k, loopSign (-s) k • hN.movedOperator (hκ.const_mul (-1)) ht k := fun s =>
    Finset.sum_congr rfl fun k _ => by
      rw [hN.movedOperator_const_mul (hκ := hκ), smul_smul]
      simp [loopSign]
  have h2 := hN.boundedFlow_movedOperator_eq_add (ht := ht) (hκ := hκ.const_mul (-1))
    (fun k t r => by simpa using h0 k t r) (hκ'.const_mul fun k => by simp) hK
  have h3 : ∑ k, hN.movedOperator hκ ht k = ∑ k, loopSign 1 k • hN.movedOperator hκ ht k :=
    Finset.sum_congr rfl fun k _ => by simp [loopSign]
  have h4 : Finset.card {k : Fin 2 | (-s) (![1, 0] k) = -1} +
      Finset.card {k : Fin 2 | s (![1, 0] k) = -1} =
        Finset.card {k : Fin 2 | (-1 : Fin 3 → ℤˣ) (![1, 0] k) = -1} := by
    revert s
    decide
  have h5 := (congrArg (boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
    (sliceOperator ht f.isFrame) K) (h1 s)).trans (h2 (-s))
  have h6 := (congrArg (boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
    (sliceOperator ht f.isFrame) K) (h3.trans (h1 1))).trans (h2 (-1))
  refine h5.trans (eq_sub_iff_add_eq.2 (Eq.trans ?_ h6.symm))
  rw [add_assoc]
  exact congrArg _ (by exact_mod_cast h4)

variable (ht) in
/-- There is no flow from a small positive number to small loops. -/
theorem exists_forall_boundedFlow_movedOperator_eq_zero : ∃ μ > 0, ∀ δ ∈ Ioc 0 μ,
    Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)) ∧
    ∀ (κ : Fin 2 → ℝ → ℝ → ℝ) (hκ : IsLoopProfile κ), IsSmallProfile κ →
      (∀ k t r, κ k t r ∈ Icc (-μ) 0) →
      boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
          (∑ k, hN.movedOperator hκ ht k) = 0 := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm pairTwist) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, h⟩ := exists_forall_boundedFlow_eq_zero
    (compactResolvent_sliceOperator ht f.isFrame)
  obtain ⟨C, hC, hm⟩ := SliceTerm.exists_norm_operator_moved_sq_le hN.isTwist ht
  refine ⟨μ / (4 * (C + 1)), by positivity, fun δ hδ => ?_⟩
  have hμC : μ / (4 * (C + 1)) ≤ μ := div_le_self hμ.le (by linarith)
  have hCμ : C * (2 * (μ / (4 * (C + 1)))) ≤ μ / 2 := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨h1, h2⟩ := h δ ⟨hδ.1, hδ.2.trans hμC⟩
  refine ⟨h1, fun κ hκ hκ' h0 => ?_⟩
  obtain ⟨h3, h4⟩ := norm_sum_le_of_norm_sq_le (K := fun k => hN.movedOperator hκ ht k)
    (ε := μ / 2) (by positivity) fun k v => norm_sq_le_mul_inner_of_le (by positivity) hCμ
      (hm ((hN.layer e.isFrame hκ k).sliceTerm hN.isTwist) (2 * (μ / (4 * (C + 1))))
        (fun v => hN.norm_loopOperator_sq_le (hκ := hκ) h0 k v) v)
  have h5 : ∑ k, (1 : Fin 2 → ℝ) k • hN.movedOperator hκ ht k = ∑ k, hN.movedOperator hκ ht k :=
    Finset.sum_congr rfl fun k _ => one_smul ℝ (hN.movedOperator hκ ht k)
  exact h2 _ (h5 ▸ hN.sum_smul_movedOperator_mem_symmOps ht 1) h3 (h4.trans_eq (by ring))
    (h5 ▸ hN.injective_movedOperator hκ' (fun _ => one_ne_zero) fun _ => by simp)

variable (ht) in
/-- **The flow from a small positive number** to a critical point in another frame is minus the
number of its negative signs, up to a multiple of four. -/
theorem exists_forall_boundedFlow_moved_eq : ∃ μ > 0, ∀ δ ∈ Ioc 0 μ,
    Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)) ∧
    ∀ (κ : Fin 2 → ℝ → ℝ → ℝ) (hκ : IsLoopProfile κ), IsSmallProfile κ →
      (∀ k t r, κ k t r ∈ Icc (-μ) 0) → ∀ (A : Form N) (s : Fin 3 → ℤˣ) (g g' : ℝ × ℂ → ℍ[ℝ]),
      IsNeckFrame f.isFrame pairTwist d d' up low A s g g' →
      ∀ hA : IsConnection (𝓡 3) pairTwist A,
      ∃ n : ℤ, boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
          (connectionTerm ht f.isFrame hA +
            ((hN.term e.isFrame hκ).moved hN.isTwist ht).operator hA) =
            4 * n - Finset.card {k : Fin 2 | s (![1, 0] k) = -1} := by
  obtain ⟨μ, hμ, h⟩ := hN.exists_forall_boundedFlow_movedOperator_eq_zero ht
  refine ⟨μ, hμ, fun δ hδ => ?_⟩
  obtain ⟨h1, h2⟩ := h δ hδ
  refine ⟨h1, fun κ hκ hκ' h0 A s g g' hs hA' => ?_⟩
  have hA := hA'.matForm (contMDiff_transition f e) (ht.transition_smul hN.isTwist)
  replace hs := hs.matForm e
  obtain ⟨B, rfl⟩ : ∃ B, A = matForm (e.transition f) B := ⟨_, (matForm_transition_symm f e A).symm⟩
  rw [matForm_transition_symm] at hA hs
  have hK := smul_id_mem_symmOps
    (𝓗 := ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))) δ
  have h3 := hN.boundedFlow_movedOperator_eq_sub (hκ := hκ) (ht := ht) (fun k t r => (h0 k t r).2)
    hκ' hK s
  have h4 := hN.level_moved_eq_boundedFlow (ht := ht) hA hA' hs (hκ := hκ) hK
  obtain ⟨n, hn, -⟩ := hs.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist hA
  rw [IsKleinFour.card_four, Nat.cast_ofNat,
    ← chernSimons_matForm e f fun i => ⟨(hA i).1, (hA i).2.1⟩] at hn
  exact ⟨n, eq_of_sub_eq (h4.trans (congrArg Int.cast (h3.trans
    (congrArg (· - _) (h2 κ hκ hκ' h0))))) hn⟩

end IsFramedNeck

end FurtherProofs.PropertyP
