/-
Bordered operators with near added equations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmoothZero
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Near added equations

An invertible bordered operator stays invertible when its added equations change by little, relative
to the weight.

## Main results

* `ScaledHalfPlane.BorderedOperator.IsAdmissible.of_form`,
  `ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_form`.
-/

open MeasureTheory Set
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

/-- Near added equations are admissible. -/
theorem IsAdmissible.of_form {d N : ℕ} {C η : ℝ} {U Q : Type*} {P : BorderedOperator d U Q}
    (hP : P.IsAdmissible N C) {f : Q → ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i - P.form i).support, z ∈ upperHalf \ P.marks) (hη₀ : 0 ≤ η)
    (hη : ∀ i, ((f i - P.form i).sum fun z ℓ => ‖ℓ‖ / P.weight z) ≤ η) :
    IsAdmissible { P with form := f } N (C + η) := by
  have hsub (i) : (f i).support ⊆ (f i - P.form i).support ∪ (P.form i).support := by
    conv_lhs => rw [← sub_add_cancel (f i) (P.form i)]
    exact Finsupp.support_add
  have hmem (i) (z) (hz : z ∈ (f i - P.form i).support ∪ (P.form i).support) :
      z ∈ upperHalf \ P.marks :=
    (Finset.mem_union.1 hz).elim (hf i z) (hP.form_mem i z)
  refine { hP.mono le_rfl (le_add_of_nonneg_right hη₀) with
    form_mem i z hz := hmem i z (hsub i hz)
    sum_form_le i := ?_ }
  have h1 := hη i
  have h2 := hP.sum_form_le i
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp] at h1
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => by simp] at h2
  rw [Finsupp.sum_of_support_subset _ (hsub i) _ fun _ _ => by simp]
  refine le_trans ?_ (add_le_add h2 h1)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  have hw := hP.isWeight.pos z (hmem i z hz)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hw.le
  rw [add_comm]
  exact norm_le_norm_sub_add _ _

/-- A small change of an invertible map. -/
private theorem exists_equiv_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {M κ : ℝ}
    (hM : ‖(e.symm : F →L[ℝ] E)‖ ≤ M) (B : E →L[ℝ] F) (hκ : 0 ≤ κ) (hB : ∀ x, ‖B x‖ ≤ κ * ‖x‖)
    (hMκ : M * κ ≤ 1 / 2) :
    ∃ e' : E ≃L[ℝ] F, ‖(e'.symm : F →L[ℝ] E)‖ ≤ 2 * M ∧ ∀ x, e' x = e x + B x := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  obtain ⟨e', he'⟩ := e.exists_eq_of_norm_sub_lt (A := e + B) (by
    rw [add_sub_cancel_left]
    exact ((mul_le_mul hM (B.opNorm_le_bound hκ hB) (norm_nonneg _) hM0).trans hMκ).trans_lt
      (by norm_num))
  have he'x (x) : e' x = e x + B x := DFunLike.congr_fun he' x
  refine ⟨e', ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_, he'x⟩
  obtain ⟨x, rfl⟩ := e'.surjective y
  have h1 : ‖x‖ ≤ M * ‖e x‖ := by
    have h2 := (e.symm : F →L[ℝ] E).le_of_opNorm_le hM (e x)
    rwa [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h2
  have h2 : ‖e x‖ ≤ ‖e' x‖ + κ * ‖x‖ := by
    rw [eq_sub_of_add_eq (he'x x).symm]
    exact (norm_sub_le _ _).trans (add_le_add_right (hB x) _)
  rw [ContinuousLinearEquiv.coe_coe, e'.symm_apply_apply]
  nlinarith [norm_nonneg x]

/-- **Small changes of the added equations** keep an operator invertible. -/
theorem exists_isInvertible_of_form (d N : ℕ) (C M : ℝ) : ∃ η > 0, ∀ {U Q : Type*} [Fintype U]
    [Fintype Q] (P : BorderedOperator d U Q) (f : Q → ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)),
    P.IsAdmissible N C → P.IsInvertible M →
    (∀ i, ∀ z ∈ (f i - P.form i).support, z ∈ upperHalf \ P.marks) →
    (∀ i, ((f i - P.form i).sum fun z ℓ => ‖ℓ‖ / P.weight z) ≤ η) →
    IsInvertible { P with form := f } (2 * M) := by
  obtain ⟨c, hc0, hc⟩ := exists_evaluation d N C
  refine ⟨(2 * (c + 1) * (|M| + 1))⁻¹, by positivity, fun {U Q} _ _ P f hP hinv hf hη => ?_⟩
  obtain ⟨e, heM, he₁, he₂⟩ := hinv
  set η := (2 * (c + 1) * (|M| + 1))⁻¹ with hηdef
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans heM
  have hev (z : ℂ) : ∃ E : sections P.marks P.weight P.boundary →L[ℝ] Fin d → ℂ,
      z ∈ upperHalf \ P.marks → P.weight z * ‖E‖ ≤ c ∧
        ∀ (ξ : sections P.marks P.weight P.boundary) (v : ℂ → Fin d → ℂ),
          ContinuousOn v (upperHalf \ P.marks) →
            (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v → E ξ = v z := by
    by_cases hz : z ∈ upperHalf \ P.marks
    · obtain ⟨E, hE⟩ := hc _ _ hP.isMarking hP.card_le hP.isWeight P.boundary z hz
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose E hE using hev
  let K : sections P.marks P.weight P.boundary →L[ℝ] (Q → ℝ) :=
    .pi fun i => (f i - P.form i).sum fun z ℓ => ℓ.comp (E z)
  have hK0 (ξ i) : K ξ i = ∑ z ∈ (f i - P.form i).support, (f i - P.form i) z (E z ξ) := by
    simp only [K, ContinuousLinearMap.pi_apply, Finsupp.sum, sum_apply]
    rfl
  have hK (ξ) : ‖K ξ‖ ≤ c * η * ‖ξ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [hK0]
    refine (norm_sum_le _ _).trans ?_
    have h2 : c * η * ‖ξ‖ ≥ ∑ z ∈ (f i - P.form i).support,
        ‖(f i - P.form i) z‖ / P.weight z * (c * ‖ξ‖) := by
      rw [← Finset.sum_mul, mul_comm c, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hη i) (by positivity)
    refine (Finset.sum_le_sum fun z hz => ?_).trans h2
    have hw := hP.isWeight.pos z (hf i z hz)
    have h3 := (hE z (hf i z hz)).1
    calc ‖(f i - P.form i) z (E z ξ)‖ ≤ ‖(f i - P.form i) z‖ * (‖E z‖ * ‖ξ‖) :=
          ((f i - P.form i) z).le_opNorm_of_le ((E z).le_opNorm ξ)
      _ = ‖(f i - P.form i) z‖ / P.weight z * (P.weight z * ‖E z‖ * ‖ξ‖) := by
          field_simp
      _ ≤ _ := by gcongr
  have hKη : M * (c * η) ≤ 1 / 2 := by
    have h1 : M * c ≤ (|M| + 1) * (c + 1) :=
      mul_le_mul (by linarith [le_abs_self M]) (by linarith) hc0 (by positivity)
    calc M * (c * η) = M * c * η := (mul_assoc _ _ _).symm
      _ ≤ (|M| + 1) * (c + 1) * η := by gcongr
      _ = 1 / 2 := by rw [hηdef]; field_simp
  have : CompleteSpace (sections P.marks P.weight P.boundary) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let B : sections P.marks P.weight P.boundary × (U → ℝ) →L[ℝ]
      Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ) :=
    (ContinuousLinearMap.inr ℝ _ _).comp (K.comp (.fst ℝ _ _))
  obtain ⟨e', he', he'x⟩ := exists_equiv_add e heM B (by positivity) (fun x =>
    (max_le (norm_zero.trans_le (by positivity)) ((hK x.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity))))) hKη
  refine ⟨e', he', fun x => ?_, fun v hv ξ hξ y i => ?_⟩
  · have h1 : (e' x).1 = (e x).1 := (congrArg Prod.fst (he'x x)).trans (add_zero _)
    rw [h1]
    exact he₁ x
  · have h1 : (e' (ξ, y)).2 i = (e (ξ, y)).2 i + K ξ i := by rw [he'x]; rfl
    have h2 : K ξ i = (f i - P.form i).sum fun z ℓ => ℓ (v z) :=
      (hK0 ξ i).trans (Finset.sum_congr rfl fun z hz => by
        rw [(hE z (hf i z hz)).2 ξ v (hv.contDiffOn.continuousOn.mono sdiff_subset)
          (hξ.mono fun z hz => congrArg Prod.fst hz)])
    rw [h1, he₂ v hv ξ hξ, h2, Finsupp.sum_sub_index fun _ _ _ => rfl, add_sub_cancel]

end ScaledHalfPlane.BorderedOperator

end
