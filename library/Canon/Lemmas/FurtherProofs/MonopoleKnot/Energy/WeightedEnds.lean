/-
The functional and the energies on the ends of a four-manifold, for perturbations with weights.
-/
import Canon.Lemmas.MonopoleFloer.Limits.HillFamily
import Canon.Lemmas.MonopoleFloer.Limits.NearHills
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Perturbed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Weighted

/-!
# Energies on ends with weights

On the ends of a four-manifold the perturbations are sums of constant one-forms and of perturbations
with weights, which vanish near the compact part and are constant far out.  The values of the
functional at slices of the ends have a bound on one side, which does not depend on the lengths.  If
they have one on the other side, too, then the energies are bounded.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.End.perturb`: an end with another perturbation.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.exists_perturbedValue_add_le`: the functional along
  an end.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_energy_le_of_weights`: **values and energies** on
  a manifold with ends.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Manifold MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Weights that change only for a bounded time. -/
private theorem exists_abs_deriv_le {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ}
    (hZ : IsCompact Z) {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {t₀ t₁ : ℝ}
    (h0 : ∀ l ∈ Z, ∀ t ≤ t₀, β (l, t) = 0) (h1 : ∀ l ∈ Z, ∀ t ≥ t₁, β (l, t) = β (l, t₁)) :
    ∃ b, ∀ l ∈ Z, (∀ t, |deriv (fun t => β (l, t)) t| ≤ b) ∧
      ∀ s t, s ≤ t → ∫ τ in s..t, |deriv (fun t => β (l, t)) τ| ≤ b := by
  have h2 (l : Λ) (t : ℝ) : deriv (fun t => β (l, t)) t = fderiv ℝ β (l, t) (0, 1) := by
    have h3 : HasDerivAt (fun t : ℝ => (l, t)) ((0 : Λ), (1 : ℝ)) t :=
      (hasDerivAt_const t l).prodMk (hasDerivAt_id t)
    exact (((hβ.differentiable (by simp)) (l, t)).hasFDerivAt.comp_hasDerivAt t h3).deriv
  have h3 : Continuous fun z : Λ × ℝ => fderiv ℝ β z (0, 1) :=
    (hβ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨b, hb⟩ := (hZ.prod (isCompact_Icc (a := t₀) (b := t₁))).exists_bound_of_continuousOn
    h3.continuousOn
  set B := max b 0
  have h4 (l : Λ) (hl : l ∈ Z) (t : ℝ) :
      |deriv (fun t => β (l, t)) t| ≤ (Icc t₀ t₁).indicator (fun _ => B) t := by
    by_cases ht : t ∈ Icc t₀ t₁
    · rw [indicator_of_mem ht, h2]
      exact (hb (l, t) ⟨hl, ht⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem ht]
      have h5 : ∃ a, (fun t => β (l, t)) =ᶠ[𝓝 t] fun _ => a := by
        rcases lt_or_ge t t₀ with h6 | h6
        · exact ⟨0, eventually_of_mem (Iio_mem_nhds h6) fun s hs => h0 l hl s hs.le⟩
        · exact ⟨_, eventually_of_mem (Ioi_mem_nhds (not_le.1 fun h7 => ht ⟨h6, h7⟩)) fun s hs =>
            h1 l hl s hs.le⟩
      obtain ⟨a, ha⟩ := h5
      rw [ha.deriv_eq]
      simp
  refine ⟨max B (B * volume.real (Icc t₀ t₁)), fun l hl => ⟨fun t => ?_, fun s t hst => ?_⟩⟩
  · refine (h4 l hl t).trans (le_trans ?_ (le_max_left _ _))
    exact indicator_le_self' (fun _ _ => le_max_right _ _) t
  · refine le_trans ?_ (le_max_right _ _)
    have h5 : IntegrableOn (fun _ : ℝ => B) (Icc t₀ t₁) := integrableOn_const (by simp)
    rw [intervalIntegral.integral_of_le hst]
    refine (setIntegral_mono (Continuous.integrableOn_Ioc ?_)
      (h5.integrable_indicator measurableSet_Icc).integrableOn fun τ => h4 l hl τ).trans ?_
    · simp only [h2]
      exact (h3.comp (by fun_prop : Continuous fun τ : ℝ => (l, τ))).abs
    · refine (setIntegral_le_integral (h5.integrable_indicator measurableSet_Icc)
        (ae_of_all _ fun τ => indicator_nonneg (fun _ _ => le_max_right _ _) τ)).trans ?_
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : SpincBundle T}

/-- The end with another perturbation of the slices. -/
def SpincBundle.End.perturb (N : S.End)
    {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q) : S.End where
  toNeck := N.toNeck.perturb hq
  sign := N.sign
  sign_mul_self := N.sign_mul_self
  mem_times := N.mem_times

/-- The functional along an end with a weight. -/
theorem SpincBundle.End.exists_perturbedValue_add_le (N : S.End) {c : N.datum.Slice → Fin 3 → ℝ}
    (hc : IsTame N.datum.isLocalFrameOn N.datum.field fun _ => (c, 0)) (B b : ℝ) : ∃ C, 0 < C ∧
    ∀ q, IsTame N.datum.isLocalFrameOn N.datum.field q → IsLinearlyBounded N.datum.frame B q →
      ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ t, β t ∈ Icc 0 1) → (∀ t, |deriv β t| ≤ b) →
        ∀ (v : M → PairSpace) (s t : ℝ), S.pairs.IsSmooth v → 0 < s → s ≤ t →
          N.SolvesOn (fun τ => (fun _ => (c, 0)) + β (N.sign * τ) • q)
            {τ | N.sign * τ ∈ Icc s t} v →
          let f (τ : ℝ) := N.sign * perturbedValue N.datum.isLocalFrameOn N.datum.field
            ((fun _ => (c, 0)) + β τ • q) (N.slice v (N.sign * τ))
          f t + C⁻¹ * ∫ τ in s..t, fieldNorm N.datum.frame 0 (MonopoleFloer.gradient
              N.datum.isLocalFrameOn N.datum.field ((fun _ => (c, 0)) + β τ • q)
                (N.slice v (N.sign * τ))) ^ 2 ≤ f s + C * ∫ τ in s..t, |deriv β τ| := by
  obtain ⟨C, hC, h⟩ := N.toNeck.exists_perturbedValue_add_le hc B b
  refine ⟨C, hC, fun q hq hqB β hβ hβ1 hβb v s t hv hs hst hsol => ?_⟩
  rcases mul_self_eq_one_iff.1 N.sign_mul_self with h1 | h1
  · have h2 := h q hq hqB β hβ hβ1 hβb v s t hv hst (fun τ hτ => (N.mem_times τ).2 (by
      rw [h1, one_mul]
      exact hs.trans_le hτ.1)) (by simpa only [h1, one_mul, ofPred_mem_eq] using hsol)
    simpa only [h1, one_mul] using h2
  · simp only [h1, neg_mul, one_mul] at hsol ⊢
    have h2 := h q hq hqB (fun τ => β (-τ)) (hβ.comp contDiff_neg) (fun τ => hβ1 _)
      (fun τ => by rw [deriv_comp_neg, abs_neg]; exact hβb _) v (-t) (-s) hv (neg_le_neg hst)
      (fun τ hτ => (N.mem_times τ).2 (by rw [h1]; linarith [hτ.2]))
      (hsol.mono fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    have h3 : ∫ τ in -t..-s, |deriv (fun τ => β (-τ)) τ| = ∫ τ in s..t, |deriv β τ| := by
      simp only [deriv_comp_neg, abs_neg]
      rw [intervalIntegral.integral_comp_neg fun τ => |deriv β τ|]
      simp
    have h4 := intervalIntegral.integral_comp_neg (a := s) (b := t)
      (fun τ => fieldNorm N.datum.frame 0 (MonopoleFloer.gradient N.datum.isLocalFrameOn
        N.datum.field ((fun _ => (c, 0)) + β (-τ) • q) (N.slice v τ)) ^ 2)
    simp only [neg_neg] at h4
    rw [h3] at h2
    simp only [neg_neg] at h2
    rw [h4]
    linarith

end Functional

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The energy before the weights begin. -/
theorem SpincBundle.exists_energy_le_of_form {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
    (hΦ : IsEndSystem τ fun k => (Φ k).toMetricEnd) {c : ∀ k, (Φ k).datum.Slice → Fin 3 → ℝ}
    (hc : ∀ k, IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field fun _ => (c k, 0))
    (P : S.Family Λ) {Z : Set Λ} (hZ : IsCompact Z) {r R : ℝ} (hr : 0 < r) (hR : r + 3 ≤ R)
    (hPr : ∀ l ∈ Z, ∀ x, r ≤ τ x → (P.metric l).toFun x = 1) :
    ∃ A > 0, ∃ C, ∀ l ∈ Z, ∀ η v : M → PairSpace, (∀ x, ‖η x‖ ≤ 1) → S.pairs.IsSmooth v →
      (∀ x, τ x ≤ R + 3 → S.theory.equation (P.metric l) v x + P.form l x + η x = 0) →
      (∀ k, (Φ k).SolvesOn (fun _ _ => (c k, 0)) {t | (Φ k).sign * t ∈ Icc (R - 1) (R + 3)} v) →
      ∫ x in {x | τ x ≤ R}, (S.energyDensity (fun x => (v x).fst) x + ‖(v x).snd‖ ^ 4) ∂T.volume ≤
        A * (C - ∑ k, (Φ k).sign * perturbedValue (Φ k).datum.isLocalFrameOn (Φ k).datum.field
          (fun _ => (c k, 0)) ((Φ k).slice v ((Φ k).sign * (R + 3)))) := by
  obtain ⟨F, hF⟩ := P.exists_norm_form_le hZ
  set Φ' : κ → S.End := fun k => (Φ k).perturb (hc k)
  have hΦ' : IsEndSystem τ fun k => (Φ' k).toMetricEnd := hΦ
  obtain ⟨A, hA, C, h⟩ := SpincBundle.exists_energy_le_until_of_form hΦ' P.isSmoothFamily_metric hZ
    (R := R) (by linarith) (fun l hl x hx => hPr l hl x (by linarith)) (F + 1)
  refine ⟨A, hA, C - ∑ k, (Φ' k).sign * (Φ' k).datum.functional 0, fun l hl η v hη hv hv₁ hv₂ => ?_⟩
  have h0 (k : κ) : perturbedValue (Φ k).datum.isLocalFrameOn (Φ k).datum.field
      (fun _ => (c k, 0)) ((Φ k).slice v ((Φ k).sign * (R + 3))) = (Φ' k).datum.functional
        ((Φ' k).slice v ((Φ' k).sign * (R + 3))) - (Φ' k).datum.functional 0 :=
    (Φ' k).datum.perturbedValue_perturbation (Neck.isSmoothField_slice hv (((Φ k).mem_times _).2 (by
      rw [← mul_assoc, (Φ k).sign_mul_self]; linarith)))
  simp only [h0]
  refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
    intervalIntegral.integral_nonneg (by linarith) fun s _ => fieldInner_self_nonneg _ _))
    ((h l hl v (fun x => P.form l x + η x) (fun _ => R + 3) hv (fun _ => by linarith)
      (fun x => (norm_add_le _ _).trans (add_le_add (hF l hl x) (hη x))) (fun x hx => ?_)
      fun k t y ht => ?_).trans_eq ?_)
  · rw [← add_assoc]
    refine hv₁ x ?_
    rcases le_or_gt (τ x) 0 with h1 | h1
    · linarith
    · obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq h1
      exact hx k ((Φ k).map.map_source hp)
  · have ht : (Φ k).sign * t ∈ Icc (R - 1) (R + 3) := ht
    have hy : (t, y) ∈ (Φ k).map.source := (Φ k).source_map ▸
      ⟨((Φ k).mem_times t).2 (by linarith [ht.1]), mem_univ _⟩
    have hx : τ ((Φ k).map (t, y)) = (Φ k).sign * t := hΦ.apply_map k (t, y) hy
    have h1 := hv₁ ((Φ k).map (t, y)) (hx.trans_le ht.2)
    have h2 := (Neck.solvesOn_iff (N := (Φ' k).toNeck) fun t ht =>
      ((Φ k).mem_times t).2 (by linarith [ht.1])).1 (hv₂ k) t ht y
    rw [S.theory_equation_eq hv, add_assoc] at h1
    · exact add_left_cancel (h1.trans h2.symm)
    · filter_upwards [hΦ.contMDiff.continuous.continuousAt.eventually
        (lt_mem_nhds (show r < τ ((Φ k).map (t, y)) by rw [hx]; linarith [ht.1]))] with z hz using
        hPr l hl z hz.le
  · have hs (k : κ) : (Φ' k).sign = (Φ k).sign := rfl
    simp only [hs, mul_sub, Finset.sum_sub_distrib]
    ring

/-- **Values and energies on a manifold with ends**: perturbations near tame ones act on the ends
with weights. -/
theorem SpincBundle.exists_energy_le_of_weights {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
    (hΦ : IsEndSystem τ fun k => (Φ k).toMetricEnd) {c : ∀ k, (Φ k).datum.Slice → Fin 3 → ℝ}
    (hc : ∀ k, IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field fun _ => (c k, 0))
    {q : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice → MonopoleFloer.Field (Φ k).datum.Slice}
    (hq : ∀ k, IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field (q k)) (P : S.Family Λ)
    {Z : Set Λ} (hZ : IsCompact Z) {r R : ℝ} (hr : 0 < r) (hR : r + 3 ≤ R)
    (hPr : ∀ l ∈ Z, ∀ x, r ≤ τ x → (P.metric l).toFun x = 1) {β : κ → Λ × ℝ → ℝ}
    (hβ : ∀ k, ContDiff ℝ ∞ (β k)) (hβ1 : ∀ k z, β k z ∈ Icc 0 1)
    (h0 : ∀ k, ∀ l ∈ Z, ∀ t ≤ R + 3, β k (l, t) = 0) {t₁ : ℝ}
    (h1 : ∀ k, ∀ l ∈ Z, ∀ t ≥ t₁, β k (l, t) = β k (l, t₁)) :
    ∃ C, ∀ E, ∃ A, ∀ᶠ p in Filter.pi fun k => nearHills (Φ k).datum.isLocalFrameOn
        (Φ k).datum.field (q k),
      ∀ l ∈ Z, ∀ η v : M → PairSpace, (∀ x, ‖η x‖ ≤ 1) → S.pairs.IsSmooth v →
        (∀ x, τ x ≤ R + 3 → S.theory.equation (P.metric l) v x + P.form l x + η x = 0) →
        ∀ b : κ → ℝ, (∀ k, R + 3 ≤ b k) →
          (∀ k, (Φ k).SolvesOn (fun t => (fun _ => (c k, 0)) + β k (l, (Φ k).sign * t) • p k)
            {t | (Φ k).sign * t ∈ Icc r (b k)} v) →
          let f k := (Φ k).sign * perturbedValue (Φ k).datum.isLocalFrameOn (Φ k).datum.field
            ((fun _ => (c k, 0)) + β k (l, b k) • p k) ((Φ k).slice v ((Φ k).sign * b k))
          ∑ k, f k ≤ C ∧ (-E ≤ ∑ k, f k →
            ∫ x in {x | τ x ≤ R}, (S.energyDensity (fun x => (v x).fst) x + ‖(v x).snd‖ ^ 4)
              ∂T.volume ≤ A ∧
            ∀ k, ∫ t in R + 3..b k, fieldNorm (Φ k).datum.frame 0 (MonopoleFloer.gradient
              (Φ k).datum.isLocalFrameOn (Φ k).datum.field ((fun _ => (c k, 0)) +
                β k (l, t) • p k) ((Φ k).slice v ((Φ k).sign * t))) ^ 2 ≤ A) := by
  obtain ⟨A₁, hA₁, C₁, hC₁⟩ := SpincBundle.exists_energy_le_of_form hΦ hc P hZ hr hR hPr
  choose B hB using fun k => exists_isLinearlyBounded (lp (fun _ : ℕ => ℝ) 1) (hq k)
  choose b' hb' using fun k => exists_abs_deriv_le hZ (hβ k) (h0 k) (h1 k)
  choose D hD hD' using fun k => (Φ k).exists_perturbedValue_add_le (hc k) (B k) (b' k)
  set K := ∑ k, D k * b' k
  refine ⟨C₁ + K, fun E => ⟨max (A₁ * (C₁ + E + K)) (∑ k, |D k| * |C₁ + K + E|), ?_⟩⟩
  have h2 (k : κ) : ∀ᶠ p in nearHills (Φ k).datum.isLocalFrameOn (Φ k).datum.field (q k),
      IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field p ∧
        IsLinearlyBounded (Φ k).datum.frame (B k) p :=
    eventually_nearHills_iff.2 fun Q κ ε δ q' h => (hB k Q κ ε δ q' h).mono fun n hn =>
      ⟨(h.isTameFamily (Φ k).datum.contMDiff_field (Φ k).datum.field_ne_zero (hq k)).2 n, hn⟩
  filter_upwards [eventually_pi h2] with p hp l hl η v hη hv hv₁ b hb hv₂ f
  have h3 (k : κ) := hD' k (p k) (hp k).1 (hp k).2 (fun t => β k (l, t))
    ((hβ k).comp (contDiff_const.prodMk contDiff_id)) (fun t => hβ1 k _) (hb' k l hl).1 v (R + 3)
    (b k) hv (by linarith) (hb k) ((hv₂ k).mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  simp only [h0 _ l hl _ le_rfl, zero_smul, add_zero] at h3
  set g : κ → ℝ := fun k => ∫ t in R + 3..b k, fieldNorm (Φ k).datum.frame 0 (MonopoleFloer.gradient
    (Φ k).datum.isLocalFrameOn (Φ k).datum.field ((fun _ => (c k, 0)) + β k (l, t) • p k)
      ((Φ k).slice v ((Φ k).sign * t))) ^ 2
  have hg (k : κ) : 0 ≤ g k := intervalIntegral.integral_nonneg (hb k) fun t _ => sq_nonneg _
  have h5 := hC₁ l hl η v hη hv hv₁ fun k => ((hv₂ k).mono fun t ht => ⟨by linarith [ht.1],
    ht.2.trans (hb k)⟩).congr fun t ht => by rw [h0 k l hl _ ht.2, zero_smul, add_zero]
  set F := ∑ k, (Φ k).sign * perturbedValue (Φ k).datum.isLocalFrameOn (Φ k).datum.field
    (fun _ => (c k, 0)) ((Φ k).slice v ((Φ k).sign * (R + 3)))
  have h6 : ∑ k, f k + ∑ k, (D k)⁻¹ * g k ≤ F + K := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (h3 k).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hb' k l hl).2 _ _ (hb k)) (hD k).le))
  have h7 : 0 ≤ A₁ * (C₁ - F) := le_trans (integral_nonneg fun x => add_nonneg
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) h5
  have h8 : F ≤ C₁ := sub_nonneg.1 (nonneg_of_mul_nonneg_right h7 hA₁)
  have h9 (k : κ) : 0 ≤ (D k)⁻¹ * g k := mul_nonneg (inv_nonneg.2 (hD k).le) (hg k)
  have h10 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h9 k
  refine ⟨by linarith, fun hE => ⟨h5.trans (le_trans ?_ (le_max_left _ _)),
    fun k => le_trans ?_ (le_max_right _ _)⟩⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) hA₁.le
  · have h11 := Finset.single_le_sum (fun k _ => h9 k) (Finset.mem_univ k)
    have h12 : (D k)⁻¹ * g k ≤ C₁ + K + E := by linarith
    have h13 := (inv_mul_le_iff₀ (hD k)).1 h12
    refine h13.trans ((mul_le_mul (le_abs_self _) (le_abs_self _) ((h9 k).trans h12)
      (abs_nonneg _)).trans (Finset.single_le_sum (f := fun k => |D k| * |C₁ + K + E|)
        (fun k _ => by positivity) (Finset.mem_univ k)))

end FurtherProofs.MonopoleKnot
