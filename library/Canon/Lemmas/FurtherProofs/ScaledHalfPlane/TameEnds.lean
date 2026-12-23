/-
Ends in other real coordinates, turned about, and given by families of tame paths.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CentredEnd
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Homotopy
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Index
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TameInvertible

/-!
# Indices of ends given by tame paths

The index of an invertible end does not change under a constant real change of coordinates or in a
family of tame paths.  Turning the half plane about, by `z ↦ -1 / z`, exchanges the two ends of an
operator, so that the indices of an end and of the end turned about have the same sum for all ends.

## Main results

* `ScaledHalfPlane.isInvertibleEnd_conj`: constant real changes of coordinates.
* `ScaledHalfPlane.IsInvertibleEnd.reverse`: the end turned about.
* `ScaledHalfPlane.endIndex_twistTerm_eq`: families of tame paths.
-/

open MeasureTheory Set
open scoped ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {T T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {S : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The index of an operator at an end, for an isomorphic operator. -/
theorem index_eq_of_equiv {V V' W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (M : V ≃L[ℝ] V') (N : W ≃L[ℝ] W') {u : V →L[ℝ] W}
    {u' : V' →L[ℝ] W'} (h : ∀ x, u' (M x) = N (u x)) :
    u'.toLinearMap.index = u.toLinearMap.index := by
  have h1 : u.ker.map M.toLinearEquiv.toLinearMap = u'.ker := by
    ext y
    obtain ⟨x, rfl⟩ := M.surjective y
    simp [h]
  have h2 : u.range.map N.toLinearEquiv.toLinearMap = u'.range := by
    ext y
    simp [h, M.surjective.exists, N.eq_symm_apply]
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (M.toLinearEquiv.ofSubmodules _ _ h1).finrank_eq,
    (Submodule.Quotient.equiv _ _ N.toLinearEquiv h2).finrank_eq]

/-- A constant real change of coordinates, on sections and on right-hand sides. -/
theorem exists_constEquiv {X : Finset ℂ} (hX : IsMarking X) {P Q : (Fin d → ℂ) →L[ℂ] Fin d → ℂ}
    (hPQ : ∀ v, P (Q v) = v) (hQP : ∀ v, Q (P v) = v)
    (hP : ∀ a ∈ CR.realSubspace d, P a ∈ CR.realSubspace d)
    (hQ : ∀ a ∈ CR.realSubspace d, Q a ∈ CR.realSubspace d) :
    ∃ (M : sections X (fun _ => 1) (realBoundary d) ≃L[ℝ] sections X (fun _ => 1) (realBoundary d))
      (N : Lp (Fin d → ℂ) 4 (area X fun _ => 1) ≃L[ℝ] Lp (Fin d → ℂ) 4 (area X fun _ => 1)),
      ∀ B B', IsTerm X B → IsTerm X B' → (∀ z v, B' z (P v) = P (B z v)) → ∀ ξ,
        operator X (fun _ => 1) (realBoundary d) B' (M ξ) =
          N (operator X (fun _ => 1) (realBoundary d) B ξ) := by
  obtain ⟨M, hM, h⟩ := exists_constMap hX isWeight_one (P.restrictScalars ℝ) (P.map_smul _)
    (F := realBoundary d) (F' := realBoundary d) fun _ => hP
  obtain ⟨M', hM', -⟩ := exists_constMap hX isWeight_one (Q.restrictScalars ℝ) (Q.map_smul _)
    (F := realBoundary d) (F' := realBoundary d) fun _ => hQ
  refine ⟨.equivOfInverse M M' (fun ξ => Subtype.ext ?_) fun ξ => Subtype.ext ?_,
    .equivOfInverse ((P.restrictScalars ℝ).compLpL 4 _) ((Q.restrictScalars ℝ).compLpL 4 _)
      (fun f => ?_) fun f => ?_, fun B B' hB hB' hBB => h B B' hB hB' fun z _ => hBB z⟩
  · rw [hM', hM, compLp_compLp]
    exact compLp_eq_self (fun v => Prod.ext (hQP _) (Prod.ext (hQP _) (hQP _))) _
  · rw [hM, hM', compLp_compLp]
    exact compLp_eq_self (fun v => Prod.ext (hPQ _) (Prod.ext (hPQ _) (hPQ _))) _
  · exact (compLp_compLp _ _ f).trans (compLp_eq_self hQP f)
  · exact (compLp_compLp _ _ f).trans (compLp_eq_self hPQ f)

/-- A constant real change of coordinates. -/
theorem isInvertibleEnd_conj {P Q : (Fin d → ℂ) →L[ℂ] Fin d → ℂ} (hPQ : ∀ v, P (Q v) = v)
    (hQP : ∀ v, Q (P v) = v) (hP : ∀ a ∈ CR.realSubspace d, P a ∈ CR.realSubspace d)
    (hQ : ∀ a ∈ CR.realSubspace d, Q a ∈ CR.realSubspace d) (hT : IsInvertibleEnd T) :
    IsInvertibleEnd (fun θ => (P.restrictScalars ℝ).comp ((T θ).comp (Q.restrictScalars ℝ))) ∧
      endIndex (fun θ => (P.restrictScalars ℝ).comp ((T θ).comp (Q.restrictScalars ℝ))) =
        endIndex T := by
  have hc : ContinuousOn (fun θ => (P.restrictScalars ℝ).comp ((T θ).comp (Q.restrictScalars ℝ)))
      (Icc 0 Real.pi) := continuousOn_const.clm_comp (hT.1.clm_comp continuousOn_const)
  have h (z v) : endTerm (fun θ => (P.restrictScalars ℝ).comp ((T θ).comp (Q.restrictScalars ℝ)))
      z (P v) = P (endTerm T z v) := by
    simp [endTerm, hQP]
  have ht {S : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hS : ContinuousOn S (Icc 0 Real.pi)) :
      IsTerm {0} (endTerm S) := by
    simpa using (hasLimits_endTerm hS (a := 0) le_rfl).isTerm (isMarking_singleton le_rfl)
  have hI : IsMarking {-Complex.I} := isMarking_singleton (by simp)
  refine ⟨⟨hc, ?_⟩, ?_⟩
  · obtain ⟨M, N, hMN⟩ := exists_constEquiv (isMarking_singleton (a := 0) le_rfl) hPQ hQP hP hQ
    rw [← M.bijective.of_comp_iff]
    exact (funext (hMN _ _ (ht hT.1) (ht hc) h) : _ ∘ M = N ∘ _) ▸ N.bijective.comp hT.2
  · obtain ⟨M, N, hMN⟩ := exists_constEquiv hI hPQ hQP hP hQ
    exact index_eq_of_equiv M N (hMN _ _ ((hasLimits_endIndex hT.1).isTerm hI)
      ((hasLimits_endIndex hc).isTerm hI) fun z v => by
        rw [smul_apply, h, smul_apply, P.map_smul_of_tower])

/-- Terms that are translation invariant near the two ends. -/
theorem hasLimits_of_eq (hS : ContinuousOn S (upperHalf \ {0}))
    (hT : ContinuousOn T (Icc 0 Real.pi)) (hT' : ContinuousOn T' (Icc 0 Real.pi)) {r R : ℝ}
    (hr : 0 < r)
    (h0 : ∀ z ∈ upperHalf \ {0}, ‖z‖ ≤ r → S z = T z.arg)
    (h1 : ∀ z ∈ upperHalf \ {0}, R ≤ ‖z‖ → S z = T' z.arg) :
    HasLimits {0} (fun z => ((starRingEnd ℂ) z)⁻¹ • S z) (fun _ => T) T' := by
  have h (z : ℂ) (hz : z ≠ 0) : (starRingEnd ℂ) z • ((starRingEnd ℂ) z)⁻¹ • S z = S z :=
    smul_inv_smul₀ (by simpa using hz) _
  refine ⟨?_, fun a ha _ => ⟨hT, fun ε hε => ⟨r, hr, fun z hz hz0 hzr => ?_⟩⟩,
    hT', fun ε hε => ⟨max R 1, fun z hz hzR => ?_⟩⟩
  · rw [Finset.coe_singleton]
    exact (Complex.continuous_conj.continuousOn.inv₀ fun z hz => by simpa using hz.2).smul hS
  · obtain rfl := Finset.mem_singleton.1 ha
    rw [sub_zero] at hzr ⊢
    rw [h z hz0, h0 z ⟨hz, hz0⟩ hzr, sub_self, norm_zero]
    exact hε.le
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le ((le_max_right _ _).trans hzR))
    rw [h z hz0, h1 z ⟨hz, hz0⟩ ((le_max_left _ _).trans hzR), sub_self, norm_zero]
    exact hε.le

theorem continuousOn_reverse (hT : ContinuousOn T (Icc 0 Real.pi)) :
    ContinuousOn (fun θ => -T (Real.pi - θ)) (Icc 0 Real.pi) :=
  (hT.comp (by fun_prop) fun θ hθ => ⟨sub_nonneg.2 hθ.2, sub_le_self _ hθ.1⟩).neg

/-- A term that is translation invariant near the two ends, turned about. -/
theorem hasLimits_turn (hS : ContinuousOn S (upperHalf \ {0}))
    (hT : ContinuousOn T (Icc 0 Real.pi)) (hT' : ContinuousOn T' (Icc 0 Real.pi)) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (h0 : ∀ z ∈ upperHalf \ {0}, ‖z‖ ≤ r → S z = T z.arg)
    (h1 : ∀ z ∈ upperHalf \ {0}, R ≤ ‖z‖ → S z = T' z.arg) :
    HasLimits {0} (fun z => ((starRingEnd ℂ) z)⁻¹ • -S (-z⁻¹)) (fun _ θ => -T' (Real.pi - θ))
      fun θ => -T (Real.pi - θ) := by
  refine hasLimits_of_eq (r := R⁻¹) (R := r⁻¹) (hS.comp (continuousOn_id.inv₀ fun _ hz => hz.2).neg
    fun _ hz => neg_inv_mem hz).neg (continuousOn_reverse hT') (continuousOn_reverse hT)
    (inv_pos.2 hR) (fun z hz h => ?_) fun z hz h => ?_
  · rw [h1 _ (neg_inv_mem hz), arg_neg_inv hz]
    rw [norm_neg, norm_inv]
    exact (le_inv_comm₀ (norm_pos_iff.2 hz.2) hR).1 h
  · rw [h0 _ (neg_inv_mem hz), arg_neg_inv hz]
    rw [norm_neg, norm_inv]
    exact (inv_le_comm₀ hr (norm_pos_iff.2 hz.2)).1 h

/-- The end turned about is invertible. -/
theorem IsInvertibleEnd.isInvertibleEnd_reverse (hT : IsInvertibleEnd T) :
    IsInvertibleEnd fun θ => -T (Real.pi - θ) := by
  refine ⟨continuousOn_reverse hT.1, ?_⟩
  have h0 : IsMarking {0} := isMarking_singleton le_rfl
  obtain ⟨M, N, h⟩ := exists_turnEquiv d
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuousOn hT.1
  have h1 := h (fun z => T z.arg) C (continuousOn_comp_arg hT.1) fun z hz => hC z hz.1
  have h2 := hasLimits_turn (continuousOn_comp_arg hT.1) hT.1 hT.1 one_pos one_pos
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  rw [operator_eq_of_eqOn h0 isWeight_one
    (B' := fun z => ((starRingEnd ℂ) z)⁻¹ • -T (-z⁻¹).arg) ?_ (h2.isTerm h0) fun z hz => ?_, ← M.bijective.of_comp_iff]
  · exact (funext h1 : _ ∘ M = N ∘ _) ▸ N.bijective.comp hT.2
  · simpa using! (hasLimits_endTerm (continuousOn_reverse hT.1) (a := 0) le_rfl).isTerm h0
  · exact congrArg (fun θ => ((starRingEnd ℂ) z)⁻¹ • -T θ) (arg_neg_inv (by simpa using hz)).symm

/-- The index of an end and that of the end turned about have the same sum for all ends. -/
theorem endIndex_add_endIndex_reverse (hT : IsInvertibleEnd T) (hT' : IsInvertibleEnd T') :
    endIndex T + endIndex (fun θ => -T (Real.pi - θ)) =
      endIndex T' + endIndex fun θ => -T' (Real.pi - θ) := by
  have h0 : IsMarking {0} := isMarking_singleton le_rfl
  let χ (z : ℂ) : ℝ := Real.smoothTransition (‖z‖ - 1)
  have hχ : Continuous χ := Real.smoothTransition.continuous.comp (by fun_prop)
  let S (z : ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := (1 - χ z) • T z.arg + χ z • T' z.arg
  have hS : ContinuousOn S (upperHalf \ {0}) :=
    ((continuous_const.sub hχ).continuousOn.smul (continuousOn_comp_arg hT.1)).add
      (hχ.continuousOn.smul (continuousOn_comp_arg hT'.1))
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuousOn hT.1
  obtain ⟨C', hC'⟩ := exists_norm_le_of_continuousOn hT'.1
  have hSC (z) (hz : z ∈ upperHalf \ {0}) : ‖S z‖ ≤ C + C' := by
    have h1 := Real.smoothTransition.nonneg (‖z‖ - 1)
    have h2 := Real.smoothTransition.le_one (‖z‖ - 1)
    refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul, Real.norm_of_nonneg (by simpa [χ])]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h1)).trans (hC z hz.1)
    · exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (hC' z hz.1)
  have h1 (z) (_ : z ∈ upperHalf \ {0}) (hz : ‖z‖ ≤ 1) : S z = T z.arg := by
    have : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [S, this, sub_zero]
    rw [one_smul ℝ (T z.arg), zero_smul ℝ (T' z.arg), add_zero]
  have h2 (z) (_ : z ∈ upperHalf \ {0}) (hz : 2 ≤ ‖z‖) : S z = T' z.arg := by
    have : χ z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [S, this, sub_self]
    rw [zero_smul ℝ (T z.arg), one_smul ℝ (T' z.arg), zero_add]
  obtain ⟨M, N, h⟩ := exists_turnEquiv d
  have h3 := index_eq_of_equiv M N (h S _ hS hSC)
  have h4 := (isFredholm_index h0 (hasLimits_of_eq hS hT.1 hT'.1 one_pos h1 h2) (fun _ _ _ => hT)
    hT').2
  have h5 := (isFredholm_index h0 (hasLimits_turn hS hT.1 hT'.1 one_pos two_pos h1 h2)
    (fun _ _ _ => hT'.isInvertibleEnd_reverse) hT.isInvertibleEnd_reverse).2
  simp only [Finset.filter_singleton, Complex.zero_im, if_true, Finset.sum_singleton] at h4 h5
  linarith

theorem neg_consTerm (c : ℝ) (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :
    (fun θ => -consTerm c T (Real.pi - θ)) = consTerm (-c) fun θ => -T (Real.pi - θ) := by
  ext θ v k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [consTerm]

private theorem exists_isInvertibleEnd (d : ℕ) : ∃ T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ,
    IsInvertibleEnd T ∧ endIndex T + endIndex (fun θ => -T (Real.pi - θ)) = d := by
  induction d with
  | zero =>
    have h1 (X : Finset ℂ) (B : ℂ → (Fin 0 → ℂ) →L[ℝ] Fin 0 → ℂ) :
        Function.Bijective (operator X (fun _ => 1) (realBoundary 0) B) :=
      ⟨fun ξ ξ' _ => Subtype.ext (Lp.ext (.of_forall fun z => Subsingleton.elim _ _)),
        fun f => ⟨0, Lp.ext (.of_forall fun z => Subsingleton.elim _ _)⟩⟩
    refine ⟨0, ⟨continuousOn_const, h1 _ _⟩, ?_⟩
    rw [endIndex, endIndex, (isFredholm_index_of_bijective (h1 _ _)).2,
      (isFredholm_index_of_bijective (h1 _ _)).2]
    rfl
  | succ d ih =>
    obtain ⟨T, hT, h⟩ := ih
    have hc : ∀ n : ℤ, (1 / 2 : ℝ) ≠ n := fun n h => by
      have : (2 * n : ℝ) = 1 := by linarith
      norm_cast at this
      omega
    have hc' : ∀ n : ℤ, -(1 / 2 : ℝ) ≠ n := fun n h => hc (-n) (by push_cast; linarith)
    refine ⟨consTerm (1 / 2) T, (endIndex_consTerm hc hT).1, ?_⟩
    rw [neg_consTerm, (endIndex_consTerm hc hT).2,
      (endIndex_consTerm hc' hT.isInvertibleEnd_reverse).2]
    have h1 : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
    have h2 : ⌊-(1 / 2 : ℝ)⌋ = -1 := by norm_num
    rw [h1, h2]
    push_cast
    linarith

/-- The end turned about. -/
theorem IsInvertibleEnd.reverse (hT : IsInvertibleEnd T) :
    IsInvertibleEnd (fun θ => -T (Real.pi - θ)) ∧
      endIndex (fun θ => -T (Real.pi - θ)) = d - endIndex T := by
  obtain ⟨T', hT', h⟩ := exists_isInvertibleEnd d
  exact ⟨hT.isInvertibleEnd_reverse, by linarith [endIndex_add_endIndex_reverse hT hT']⟩

/-- The index is constant in families of tame paths. -/
theorem endIndex_twistTerm_eq {E : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hE : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => E x.1 x.2) (Icc 0 1 ×ˢ Icc 0 Real.pi))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsTamePath (E s)) :
    endIndex (twistTerm (E 0)) = endIndex (twistTerm (E 1)) := by
  refine endIndex_eq_of_homotopy (T := fun s => twistTerm (E s)) ?_ fun s hs =>
    (h s hs).isInvertibleEnd
  have h1 : ContinuousOn (fun x : ℝ × ℝ => (E x.1 x.2).inverse) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
    fun x hx => by
    obtain ⟨e, he⟩ := (h _ hx.1).exists_equiv hx.2
    have h2 : ContinuousAt ContinuousLinearMap.inverse (E x.1 x.2) :=
      he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact h2.comp_continuousWithinAt (f := fun x : ℝ × ℝ => E x.1 x.2) (hE.continuousOn x hx)
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi, derivWithin (E x.1) (Icc 0 Real.pi) x.2 =
      fderivWithin ℝ (fun x : ℝ × ℝ => E x.1 x.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) x (0, 1) :=
    fun x hx => by
    have h3 := (hE.differentiableOn (by simp) x hx).hasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun θ => (x.1, θ)) x.2 ((hasDerivWithinAt_const x.2 (Icc 0 Real.pi) x.1).prodMk
        (hasDerivWithinAt_id x.2 _)) fun θ hθ => ⟨hx.1, hθ⟩
    exact h3.derivWithin (uniqueDiffOn_Icc Real.pi_pos x.2 hx.2)
  exact (h1.clm_comp (((hE.continuousOn_fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod
    (uniqueDiffOn_Icc Real.pi_pos)) (by simp)).clm_apply continuousOn_const).congr h2)).const_smul
      Complex.I

end ScaledHalfPlane

end
