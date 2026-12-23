/-
The iteration with complex gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.NormStep

/-!
# The iteration with complex gauge transformations

The self-dual curvature of a twisted connection is a multiple of the Kähler form with compact
support, and the Laplace equation has bounded solutions for all complex transforms of the
connection.  Finitely many hermitian steps make the self-dual curvature small.  Then pairs of a
hermitian and a unitary step give a sequence of transforms whose self-dual curvature and whose
divergence tend to zero, and the complex gauge transformations converge uniformly.

## Main results

* `FurtherProofs.PropertyP.exists_isComplexStep_le`: small self-dual curvature.
* `FurtherProofs.PropertyP.exists_double_step`: pairs of steps.
* `FurtherProofs.PropertyP.exists_seq_steps`: the sequence.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The sizes of the errors of a double step. -/
private theorem double_error_le {K n r : ℝ≥0} (hK : 1 ≤ K) (hrn : r ≤ n)
    (h : 2 ^ 12 * K ^ 2 * n ≤ 1) :
    2 ^ 9 * K ^ 2 * (1 * (r * (r + 1))) ≤ 1 ∧ 2 ^ 11 * K ^ 2 * (5 / 4 * r) ≤ 1 ∧
      r + 2 ^ 8 * K ^ 2 * (1 * r ^ 2) + 2 * (16 * (K * n) * (4 * (K * (1 * r)))) ≤ 5 / 4 * r ∧
      5 / 4 * r / 4 + 2 * ((16 * (K * n) + 4 * (K * (1 * r))) * (2 * (K * (5 / 4 * r)))) ≤
        r / 2 := by
  rw [← NNReal.coe_le_coe] at hK hrn h
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast at hK hrn h ⊢
  have hr := r.coe_nonneg
  have h1 : (K ^ 2 * n : ℝ) ≤ 1 / 4096 := by linarith
  have h2 : (K ^ 2 * r : ℝ) ≤ 1 / 4096 :=
    (mul_le_mul_of_nonneg_left hrn (sq_nonneg _)).trans h1
  have h3 := mul_le_mul_of_nonneg_left h1 hr
  have h4 := mul_le_mul_of_nonneg_left h2 hr
  have h5 : (r : ℝ) ≤ K ^ 2 * r := le_mul_of_one_le_left hr (one_le_pow₀ hK)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 4 → M → ℍ[ℝ]} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The divergence of a sum of forms. -/
theorem covDivergence_components_add (A : Fin 4 → M → ℍ[ℝ]) {w v : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v) (x : M) :
    covDivergence he A (components (w + v)) x = covDivergence he A (components w) x +
      covDivergence he (A + components w) (components v) x - ∑ i, ⁅w x i, v x i⁆ := by
  have hd : ∀ {a : M → FormSpace}, ContMDiff I 𝓘(ℝ, FormSpace) ∞ a → ∀ i,
      MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (components a i) x := fun ha i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff
      ha).mdifferentiableAt (by simp)
  have h1 : ∀ i, frameDeriv e i (components (w + v) i) x =
      frameDeriv e i (components w i) x + frameDeriv e i (components v i) x := fun i =>
    frameDeriv_fun_add e i (hd hw i) (hd hv i)
  rw [covDivergence, covDivergence, covDivergence, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : components (w + v) i x = w x i + v x i := rfl
  have h3 : components w i x = w x i := rfl
  have h4 : components v i x = v x i := rfl
  rw [h1, Pi.add_apply, Pi.add_apply, h2, h3, h4, smul_add]
  simp only [Ring.lie_def, mul_add, add_mul]
  abel

/-- The bracket in the divergence of a sum of forms. -/
theorem norm_sum_lie_le (w v : FormSpace) : ‖∑ i, ⁅w i, v i⁆‖ ≤ 2 * (‖w‖ * ‖v‖) := by
  refine (norm_sum_le_of_le _ fun i _ => norm_commutator_le (w i) (v i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_norm_mul_norm_le w v) zero_le_two

section Steps

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {X : Type*} {κ : X → Measure M} {K : ℝ≥0}
  {s : M → ℍ[ℝ]} (ht : IsTwist e q) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
  (hsG : ∀ (g : G) x, s (g • x) = s x) (h0 : ∀ x, leftCommutator he s x = 0)
  (hA : IsConnection I q A) (hF : HasCompactSupport (selfDualForm (selfDualCurvature he A)))
  (hK1 : 1 ≤ K) {n : ℝ≥0} (hK : ∀ w φ, IsTestForm I q w →
    HasKaehlerCurvature he s (A + components w) φ → sourceNorm (frameVolume e) κ φ ≤ n →
      HasLaplaceBound he κ q (A + components w) K)

include ht hs hs2 hsG hA hF in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The coefficient of the Kähler form is a test function. -/
theorem HasKaehlerCurvature.isTwistedTest {w : M → FormSpace} (hw : IsTestForm I q w)
    {φ : M → ℍ[ℝ]} (hφ : HasKaehlerCurvature he s (A + components w) φ) : IsTwistedTest I q φ :=
  isTwistedTest_of_formLeft hs hs2 hsG (funext hφ ▸ hw.selfDualForm ht hA hF)

include ht hs hs2 hsG h0 hA hF hK1 hK

/-- **Small self-dual curvature** after finitely many steps. -/
theorem exists_isComplexStep_le (hn : 0 < n) {φ₀ : M → ℍ[ℝ]} (hφ₀ : HasKaehlerCurvature he s A φ₀)
    (hφn : sourceNorm (frameVolume e) κ φ₀ ≤ n) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (w : M → FormSpace) (p t φ : M → ℍ[ℝ]), IsComplexStep e s q A w p t ∧
      (∃ R, ∀ x, ‖p x‖ ≤ R) ∧ HasKaehlerCurvature he s (A + components w) φ ∧
      sourceNorm (frameVolume e) κ φ ≤ ε := by
  obtain ⟨c, ρ, hc, hρ, hcn⟩ : ∃ c ρ : ℝ≥0, 0 < c ∧ ρ + c = 1 ∧
      2 ^ 9 * K ^ 2 * (c * (n * (n + 1))) ≤ 1 := by
    set m := 2 ^ 9 * K ^ 2 * (n * (n + 1))
    have h1 : (m + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ le_add_self
    refine ⟨(m + 1)⁻¹, 1 - (m + 1)⁻¹, by positivity, tsub_add_cancel_of_le h1, ?_⟩
    calc _ = (m + 1)⁻¹ * m := by ring
      _ ≤ _ := inv_mul_le_one_of_le₀ le_self_add zero_le
  have hδ : ρ + c / 2 < 1 := (add_lt_add_right (half_lt_self hc) ρ).trans_eq hρ
  have key : ∀ N : ℕ, ∃ (w : M → FormSpace) (p t φ : M → ℍ[ℝ]), IsComplexStep e s q A w p t ∧
      (∃ R, ∀ x, ‖p x‖ ≤ R) ∧ HasKaehlerCurvature he s (A + components w) φ ∧
      sourceNorm (frameVolume e) κ φ ≤ ((ρ + c / 2) ^ N * n : ℝ≥0) := by
    intro N
    induction N with
    | zero =>
      refine ⟨0, 1, 0, φ₀, isComplexStep_zero e s q ht.ne_zero A, ⟨1, fun x => by simp⟩, ?_,
        by simpa using hφn⟩
      have h1 : A + components (0 : M → FormSpace) = A := add_zero A
      rwa [h1]
    | succ N ih =>
      obtain ⟨w, p, t, φ, hw, ⟨R, hR⟩, hφ, hφN⟩ := ih
      have hle : (ρ + c / 2) ^ N * n ≤ n := mul_le_of_le_one_left' (pow_le_one₀ zero_le hδ.le)
      obtain ⟨w', p', t', φ', hw', hp', hφ', hφN', -, -⟩ := exists_hermitian_step ht hs hs2 hsG h0
        (hA.add hw.isTestForm.isConnection)
        (hK w φ hw.isTestForm hφ (hφN.trans (ENNReal.coe_le_coe.2 hle))) hK1 hφ
        (hφ.isTwistedTest ht hs hs2 hsG hA hF hw.isTestForm)
        (r := (ρ + c / 2) ^ N * n) (by positivity) hφN hc hρ
        (le_trans (by gcongr) hcn)
      refine ⟨w + w', _, _, φ', hw.trans hs2 ht hw', ?_, ?_, hφN'.trans_eq ?_⟩
      · exact ⟨_, fun x => norm_sub_le_of_le (norm_mul_le_of_le
          ((norm_le_norm_sub_add (p' x) 1).trans (add_le_add (hp' x).1 norm_one.le)) (hR x))
            (norm_mul_le_of_le (hp' x).2 ((hw.isComplexGauge.norm_right_le x).trans (hR x)))⟩
      · have h1 : A + components (w + w') = A + components w + components w' :=
          (add_assoc A (components w) (components w')).symm
        rwa [h1]
      · rw [pow_succ]
        ring_nf
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hn) hδ
  obtain ⟨w, p, t, φ, hw, hp, hφ, hφN⟩ := key N
  exact ⟨w, p, t, φ, hw, hp, hφ, hφN.trans (ENNReal.coe_le_coe.2
    ((mul_le_mul_left hN.le n).trans_eq (div_mul_cancel₀ ε hn.ne')))⟩

/-- **A hermitian and a unitary step** make the errors of a form in the slice smaller by half. -/
theorem exists_double_step (hKn : 2 ^ 12 * K ^ 2 * n ≤ 1) {r : ℝ≥0} (hr : 0 < r) (hrn : r ≤ n)
    {w : M → FormSpace} (hw : IsTestForm I q w) {φ : M → ℍ[ℝ]}
    (hφ : HasKaehlerCurvature he s (A + components w) φ)
    (hwn : fieldNorm (frameVolume e) κ w ≤ (16 * (K * n) : ℝ≥0))
    (hφr : sourceNorm (frameVolume e) κ φ ≤ r)
    (hγr : sourceNorm (frameVolume e) κ (covDivergence he A (components w)) ≤ r) :
    ∃ (v : M → FormSpace) (p t φ' : M → ℍ[ℝ]), IsComplexStep e s q (A + components w) v p t ∧
      (∀ x, ‖p x - 1‖ ≤ 4 * (K * r) ∧ ‖t x‖ ≤ 4 * (K * r)) ∧
      HasKaehlerCurvature he s (A + components (w + v)) φ' ∧
      fieldNorm (frameVolume e) κ v ≤ (8 * (K * r) : ℝ≥0) ∧
      sourceNorm (frameVolume e) κ φ' ≤ (r / 2 : ℝ≥0) ∧
      sourceNorm (frameVolume e) κ (covDivergence he A (components (w + v))) ≤ (r / 2 : ℝ≥0) := by
  obtain ⟨e1, e2, e3, e4⟩ := double_error_le hK1 hrn hKn
  obtain ⟨v, p, t, φ', hv, hp, hφ', hφr', hvr, hγv⟩ := exists_hermitian_step ht hs hs2 hsG h0
    (hA.add hw.isConnection) (hK w φ hw hφ (hφr.trans (ENNReal.coe_le_coe.2 hrn))) hK1 hφ
    (hφ.isTwistedTest ht hs hs2 hsG hA hF hw) hr hφr (c := 1) (ρ := 0) one_pos (zero_add 1) e1
  have hwv := hw.add hv.isTestForm
  have hrn' : (0 + 1 / 2) * r ≤ n :=
    (mul_le_of_le_one_left' (by rw [zero_add]; exact half_le_self zero_le)).trans hrn
  have h1 : ∀ a b : M → FormSpace, A + components (a + b) = A + components a + components b :=
    fun a b => (add_assoc A (components a) (components b)).symm
  have hdiv : ∀ {a b : M → FormSpace} {k l m : ℝ≥0}, IsTestForm I q a → IsTestForm I q b →
      fieldNorm (frameVolume e) κ a ≤ k → fieldNorm (frameVolume e) κ b ≤ l →
      sourceNorm (frameVolume e) κ (fun x => covDivergence he A (components a) x +
        covDivergence he (A + components a) (components b) x) ≤ m →
      sourceNorm (frameVolume e) κ (covDivergence he A (components (a + b))) ≤
        (m + 2 * (k * l) : ℝ≥0) := fun {a b k l m} ha hb hak hbl hm => by
    have h2 := covDivergence_components_add (he := he) A ha.contMDiff hb.contMDiff
    have h3 : Continuous fun x => covDivergence he A (components a) x +
        covDivergence he (A + components a) (components b) x :=
      (ha.covDivergence he ht hA).contMDiff.continuous.add
        (hb.covDivergence he ht (hA.add ha.isConnection)).contMDiff.continuous
    have h4 : Continuous fun x => -∑ i, ⁅a x i, b x i⁆ :=
      (((ha.add hb).covDivergence he ht hA).contMDiff.continuous.sub h3).congr fun x => by
        simp only [Pi.sub_apply, h2]
        abel
    have h5 : covDivergence he A (components (a + b)) =
        (fun x => covDivergence he A (components a) x +
          covDivergence he (A + components a) (components b) x) + fun x => -∑ i, ⁅a x i, b x i⁆ :=
      funext fun x => (h2 x).trans (sub_eq_add_neg _ _)
    rw [h5]
    refine (sourceNorm_add_le h3 h4).trans ((add_le_add hm ((sourceNorm_le_fieldNorm_mul (c := 2)
      ha.contMDiff.continuous hb.contMDiff.continuous fun x => ?_).trans (mul_le_mul_right
        (mul_le_mul' hak hbl) _))).trans_eq (by push_cast; rfl))
    rw [norm_neg]
    exact norm_sum_lie_le (a x) (b x)
  rw [← h1] at hφ'
  have hγr' : sourceNorm (frameVolume e) κ (covDivergence he A (components (w + v))) ≤
      (5 / 4 * r : ℝ≥0) := by
    refine (hdiv hw hv.isTestForm hwn hvr (m := r + 2 ^ 8 * K ^ 2 * (1 * r ^ 2)) ?_).trans
      (ENNReal.coe_le_coe.2 e3)
    exact (sourceNorm_add_le (hw.covDivergence he ht hA).contMDiff.continuous
      (hv.isTestForm.covDivergence he ht (hA.add hw.isConnection)).contMDiff.continuous).trans
        ((add_le_add hγr hγv).trans_eq (ENNReal.coe_add _ _).symm)
  obtain ⟨v', p', φ'', hv', hp', hφ'', hφr'', hvr', hγv'⟩ := exists_unitary_step ht hs hs2 hsG h0
    (hA.add hwv.isConnection) (hK _ φ' hwv hφ' (hφr'.trans (ENNReal.coe_le_coe.2 hrn'))) hK1 hφ'
      (r := 5 / 4 * r) (by positivity) (hwv.covDivergence he ht hA) hγr' e2
  rw [h1] at hv'
  have hp1 : ∀ x, ‖p' x‖ = 1 := fun x => (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((hv'.isComplexGauge.norm_sq_eq x).trans (by simp))
  refine ⟨v + v', _, _, φ'', hv.trans hs2 ht hv', fun x => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h2 : p' x * p x - (0 : M → ℍ[ℝ]) x * t x - 1 = p' x * (p x - 1) + (p' x - 1) := by
      rw [Pi.zero_apply]
      noncomm_ring
    have h3 := (hp x).1
    have h4 := hp' x
    push_cast at h3 h4
    rw [h2]
    refine (norm_add_le_of_le (norm_mul_le_of_le (hp1 x).le h3) h4).trans ?_
    nlinarith [mul_nonneg K.coe_nonneg r.coe_nonneg]
  · have h3 := (hp x).2
    push_cast at h3
    rw [Pi.zero_apply, zero_mul, add_zero, norm_mul, hp1, one_mul]
    nlinarith [mul_nonneg K.coe_nonneg r.coe_nonneg]
  · rwa [← add_assoc, h1]
  · refine (fieldNorm_add_le hv.isTestForm.contMDiff.continuous
      hv'.isTestForm.contMDiff.continuous).trans ((add_le_add hvr hvr').trans ?_)
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    nlinarith [mul_nonneg K.coe_nonneg r.coe_nonneg]
  · refine (sourceNorm_le_mul (c := 1) (g := φ') fun x => by simp [hφr'' x]).trans ?_
    refine (one_mul _).trans_le (hφr'.trans_eq ?_)
    rw [zero_add, one_div, ← div_eq_inv_mul]
  · rw [← add_assoc]
    refine (hdiv hwv hv'.isTestForm (k := 16 * (K * n) + 4 * (K * (1 * r))) ?_ hvr' hγv').trans
      (ENNReal.coe_le_coe.2 e4)
    exact (fieldNorm_add_le hw.contMDiff.continuous hv.isTestForm.contMDiff.continuous).trans
      ((add_le_add hwn hvr).trans_eq (ENNReal.coe_add _ _).symm)

/-- **The iteration**: complex gauge transformations to connections whose errors tend to zero. -/
theorem exists_seq_steps (hn : 0 < n) (hKn : 2 ^ 12 * K ^ 2 * n ≤ 1) {φ₀ : M → ℍ[ℝ]}
    (hφ₀ : HasKaehlerCurvature he s A φ₀) (hφn : sourceNorm (frameVolume e) κ φ₀ ≤ n) :
    ∃ (w : ℕ → M → FormSpace) (p t : ℕ → M → ℍ[ℝ]), ∀ k,
      IsComplexStep e s q A (w k) (p k) (t k) ∧ (∀ x, ‖p k x‖ ≤ 2) ∧
      (∀ x, ‖p (k + 1) x - p k x‖ ≤ (1 / 2) ^ k ∧ ‖t (k + 1) x - t k x‖ ≤ (1 / 2) ^ k) ∧
      fieldNorm (frameVolume e) κ (w k) ≤ (16 * (K * n) : ℝ≥0) ∧
      fieldNorm (frameVolume e) κ (w (k + 1) - w k) ≤ (8 * (K * (n / 2 ^ k)) : ℝ≥0) ∧
      sourceNorm (frameVolume e) κ (selfDualForm (selfDualCurvature he (A + components (w k)))) ≤
        (n / 2 ^ k : ℝ≥0) ∧
      sourceNorm (frameVolume e) κ (covDivergence he A (components (w k))) ≤ (n / 2 ^ k : ℝ≥0) := by
  set good : ℕ → (M → FormSpace) × (M → ℍ[ℝ]) × (M → ℍ[ℝ]) → Prop := fun k g =>
    IsComplexStep e s q A g.1 g.2.1 g.2.2 ∧ (∀ x, ‖g.2.1 x‖ + (1 / 2) ^ k ≤ 2) ∧
    fieldNorm (frameVolume e) κ g.1 + (16 * (K * (n / 2 ^ k)) : ℝ≥0) ≤ (16 * (K * n) : ℝ≥0) ∧
    (∃ φ, HasKaehlerCurvature he s (A + components g.1) φ ∧
      sourceNorm (frameVolume e) κ φ ≤ (n / 2 ^ k : ℝ≥0)) ∧
    sourceNorm (frameVolume e) κ (covDivergence he A (components g.1)) ≤ (n / 2 ^ k : ℝ≥0)
  have h00 : good 0 ⟨0, 1, 0⟩ := by
    have h1 : A + components (0 : M → FormSpace) = A := add_zero A
    have h2 : covDivergence he A (components (0 : M → FormSpace)) = 0 := funext fun x =>
      Finset.sum_eq_zero fun i _ => by
        have h3 : components (0 : M → FormSpace) i x = 0 := rfl
        have h4 : frameDeriv e i (components (0 : M → FormSpace) i) x = 0 :=
          frameDeriv_fun_const e i (0 : ℍ[ℝ]) x
        rw [h3, h4, smul_zero, Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero, add_zero]
    refine ⟨isComplexStep_zero e s q ht.ne_zero A, fun x => ?_, ?_, ⟨φ₀, by rwa [h1], ?_⟩, ?_⟩
    · show ‖(1 : ℍ[ℝ])‖ + (1 / 2) ^ 0 ≤ 2
      rw [norm_one]
      norm_num
    · simp [fieldNorm]
    · simpa using hφn
    · rw [h2]
      simp [sourceNorm]
  have hstep : ∀ k (g : {g // good k g}), ∃ g' : {g // good (k + 1) g},
      (∀ x, ‖g'.1.2.1 x - g.1.2.1 x‖ ≤ (1 / 2) ^ k ∧ ‖g'.1.2.2 x - g.1.2.2 x‖ ≤ (1 / 2) ^ k) ∧
      fieldNorm (frameVolume e) κ (g'.1.1 - g.1.1) ≤ (8 * (K * (n / 2 ^ k)) : ℝ≥0) := by
    rintro k ⟨⟨w, p, t⟩, hw, hp, hwn, ⟨φ, hφ, hφk⟩, hγk⟩
    obtain ⟨v, p', t', φ', hv, hp', hφ', hvk, hφk', hγk'⟩ := exists_double_step ht hs hs2 hsG h0 hA
      hF hK1 hK hKn (r := n / 2 ^ k) (by positivity) (div_le_self n.2 (one_le_pow₀ one_le_two))
        hw.isTestForm hφ (le_self_add.trans hwn) hφk hγk
    have h1 : 4 * (K * (n / 2 ^ k : ℝ≥0) : ℝ) * 2 + 4 * (K * (n / 2 ^ k : ℝ≥0)) * 2 ≤
        (1 / 2) ^ (k + 1) := by
      have h1 : K * n ≤ K ^ 2 * n := mul_le_mul_left (le_self_pow₀ hK1 two_ne_zero) n
      rw [← NNReal.coe_le_coe] at h1 hKn
      push_cast at h1 hKn ⊢
      have h2 : (16 * (K * n) : ℝ) ≤ 1 / 2 := by linarith
      refine Eq.trans_le ?_ ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
        (pow_succ' (1 / 2 : ℝ) k).symm)
      rw [div_pow, one_pow]
      ring
    have h2 : ∀ x, ‖p x‖ ≤ 2 := fun x => (le_add_of_nonneg_right (by positivity)).trans (hp x)
    have h3 : ∀ x, ‖t x‖ ≤ 2 := fun x => (hw.isComplexGauge.norm_right_le x).trans (h2 x)
    have h4 : ∀ x, ‖p' x * p x - t' x * t x - p x‖ ≤ (1 / 2) ^ (k + 1) := fun x => by
      have h5 : p' x * p x - t' x * t x - p x = (p' x - 1) * p x - t' x * t x := by noncomm_ring
      rw [h5]
      exact (norm_sub_le_of_le (norm_mul_le_of_le (hp' x).1 (h2 x)) (norm_mul_le_of_le (hp' x).2
        (h3 x))).trans h1
    have h5 : ∀ x, ‖p' x * t x + t' x * p x - t x‖ ≤ (1 / 2) ^ (k + 1) := fun x => by
      have h5 : p' x * t x + t' x * p x - t x = (p' x - 1) * t x + t' x * p x := by noncomm_ring
      rw [h5]
      exact (norm_add_le_of_le (norm_mul_le_of_le (hp' x).1 (h3 x)) (norm_mul_le_of_le (hp' x).2
        (h2 x))).trans h1
    have h6 : ((1 / 2) ^ (k + 1) : ℝ) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ
    have h7 : n / 2 ^ k = 2 * (n / 2 ^ (k + 1)) := by
      rw [pow_succ]
      field_simp
    have h8 : n / 2 ^ k / 2 = n / 2 ^ (k + 1) := by rw [pow_succ, div_div]
    rw [h8] at hφk' hγk'
    refine ⟨⟨⟨w + v, _, _⟩, hw.trans hs2 ht hv, fun x => ?_, ?_, ⟨φ', hφ', hφk'⟩, hγk'⟩,
      fun x => ⟨(h4 x).trans h6, (h5 x).trans h6⟩, ?_⟩
    · have h9 : ‖p x‖ + (1 / 2) ^ k ≤ 2 := hp x
      have h10 := norm_le_norm_sub_add (p' x * p x - t' x * t x) (p x)
      have h11 := h4 x
      have h12 : ((1 / 2) ^ k : ℝ) = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
      rw [h12] at h9
      show ‖p' x * p x - t' x * t x‖ + (1 / 2) ^ (k + 1) ≤ 2
      linarith
    · refine (add_le_add_left ((fieldNorm_add_le hw.isTestForm.contMDiff.continuous
        hv.isTestForm.contMDiff.continuous).trans (add_le_add_right hvk _)) _).trans
          (le_trans (le_of_eq ?_) hwn)
      rw [add_assoc, ← ENNReal.coe_add, h7]
      congr 2
      ring
    · rwa [add_sub_cancel_left]
  choose f hf using hstep
  set g : ∀ k, {g // good k g} := fun k => Nat.rec ⟨⟨0, 1, 0⟩, h00⟩ f k
  have hn' : ∀ φ : M → ℍ[ℝ], sourceNorm (frameVolume e) κ
      (fun x => formLeft (s x) (functionForm (φ x))) ≤ sourceNorm (frameVolume e) κ φ := fun φ =>
    (sourceNorm_le_mul (c := 1) fun x => by rw [norm_formLeft, norm_eq_one_of_mul_self (hs2 x),
      norm_functionForm, NNReal.coe_one]).trans_eq (one_mul _)
  refine ⟨fun k => (g k).1.1, fun k => (g k).1.2.1, fun k => (g k).1.2.2, fun k => ⟨(g k).2.1,
    fun x => (le_add_of_nonneg_right (by positivity)).trans ((g k).2.2.1 x), (hf k (g k)).1,
    le_self_add.trans (g k).2.2.2.1, (hf k (g k)).2, ?_, (g k).2.2.2.2.2⟩⟩
  obtain ⟨φ, hφ, hφk⟩ := (g k).2.2.2.2.1
  rw [show selfDualForm _ = _ from funext hφ]
  exact (hn' φ).trans hφk

end Steps

end FurtherProofs.PropertyP
