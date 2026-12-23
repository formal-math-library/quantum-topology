/-
Isotopies of the plane which keep the real axis and move and shrink discs along it.
-/
import Canon.Lemmas.BordismPresentation.Model.MotionFlow

/-!
# Isotopies of the plane along the real axis

Finitely many disjoint discs with real centres can be moved along the real axis, and shrunk, by an
isotopy of the plane which commutes with complex conjugation at every time and fixes the points
outside a large disc.

## Main results

* `FurtherTheory.AxisIsotopy.exists_shrinking`: the discs are shrunk in their places.
* `FurtherTheory.AxisIsotopy.exists_isotopy`: the discs are moved and shrunk.
-/

open Set Metric
open scoped ContDiff NNReal ComplexConjugate

noncomputable section

namespace FurtherTheory.AxisIsotopy

variable {ι : Type*} [Fintype ι]

/-- The discs of radius `a` about the real points `c i` are shrunk by the factor `k` by an isotopy
of the plane which is supported in the discs of radius `d` and commutes with conjugation. -/
theorem exists_shrinking (c : ι → ℝ) {a d k : ℝ} (ha : 0 ≤ a) (hd : a < d) (hk : 0 < k)
    (hk1 : k ≤ 1) (hsep : ∀ i j, i ≠ j → 2 * d ≤ |c i - c j|) :
    ∃ Φ Ψ : ℝ × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧ (∀ z, Φ (0, z) = z) ∧
      (∀ s z, Φ (s, conj z) = conj (Φ (s, z))) ∧
      (∀ (s : ℝ) (z : ℂ), (∀ i, d ≤ ‖z - c i‖) → Φ (s, z) = z) ∧
      ∀ (i : ι) (z : ℂ), ‖z - c i‖ ≤ a → Φ (1, z) = c i + k * (z - c i) := by
  classical
  have hd0 : 0 < d := ha.trans_lt hd
  have hsq : a ^ 2 < d ^ 2 := pow_lt_pow_left₀ hd ha (by norm_num)
  let cut : ι → ℂ → ℝ := fun i z =>
    Surface.PlanarHalfTwist.cutoff (a ^ 2) (d ^ 2) (‖z - c i‖ ^ 2)
  have hcut0 : ∀ (i : ι) (z : ℂ), d ≤ ‖z - c i‖ → cut i z = 0 := fun i z h =>
    Surface.PlanarHalfTwist.cutoff_of_ge hsq (pow_le_pow_left₀ hd0.le h 2)
  have hcut1 : ∀ (i : ι) (z : ℂ), ‖z - c i‖ ≤ a → cut i z = 1 := fun i z h =>
    Surface.PlanarHalfTwist.cutoff_of_le hsq (pow_le_pow_left₀ (norm_nonneg _) h 2)
  let V : ℂ → ℂ := fun z => ∑ i, (cut i z * Real.log k) • (z - c i)
  have hV : ContDiff ℝ ∞ V := ContDiff.sum fun i _ =>
    (((Surface.PlanarHalfTwist.contDiff_cutoff _ _).comp ((contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const))).mul contDiff_const).smul (contDiff_id.sub contDiff_const)
  have hV0 : ∀ z : ℂ, (∀ i, d ≤ ‖z - c i‖) → V z = 0 := fun z hz =>
    Finset.sum_eq_zero fun i _ => by rw [hcut0 i z (hz i), zero_mul, zero_smul]
  have hV1 : ∀ (i : ι) (z : ℂ), ‖z - c i‖ ≤ a → V z = Real.log k • (z - c i) := fun i z hz => by
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · rw [hcut0 j z ?_, zero_mul, zero_smul]
      have h1 := hsep i j hj.symm
      have h2 := norm_sub_le_norm_sub_add_norm_sub (c i : ℂ) z (c j)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (c i : ℂ)] at h2
      linarith
    · rw [hcut1 i z hz, one_mul]
  have hVs : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i => isCompact_closedBall (c i : ℂ) d) fun z hz => ?_
    by_contra hmem
    refine hz (hV0 z fun i => ?_)
    by_contra hlt
    exact hmem (mem_iUnion.2 ⟨i, by rw [mem_closedBall, dist_eq_norm]; exact (not_le.1 hlt).le⟩)
  have hVc : ∀ z, V (conj z) = conj (V z) := fun z => by
    simp only [V, map_sum, cut, Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.norm_conj (z - c i), map_sub, Complex.conj_ofReal]
  obtain ⟨Θ, hΘc, hΘ0, hΘd, hΘadd, hΘz⟩ := SmoothFlow.exists_contDiff_flow hV hVs
  obtain ⟨K, C, hK, hC⟩ := SmoothFlow.exists_lipschitzWith_bound (hV.of_le (by simp)) hVs
  refine ⟨fun p => Θ p.1 p.2, fun p => Θ (-p.1) p.2, hΘc,
    hΘc.comp (contDiff_fst.neg.prodMk contDiff_snd), fun s z => ⟨?_, ?_⟩, hΘ0, fun s z => ?_,
    fun s z hz => hΘz s z (hV0 z hz), fun i z hz => ?_⟩
  · change Θ (-s) (Θ s z) = z
    rw [← hΘadd, neg_add_cancel, hΘ0]
  · change Θ s (Θ (-s) z) = z
    rw [← hΘadd, add_neg_cancel, hΘ0]
  · have h1 : LipschitzFlow.IsSol (fun _ => V) fun u => conj (Θ u z) := fun u => by
      have h := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt u (hΘd u z)
      have e : V (conj (Θ u z)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (V (Θ u z)) := hVc _
      rw [← e] at h
      exact h
    exact (congrFun (h1.eq_of_eq (fun _ => hK) (fun u => hΘd u (conj z)) (s := 0)
      (by simp [hΘ0])) s).symm
  · let γ : ℝ → ℂ := fun t => c i + Real.exp (t * Real.log k) • (z - c i)
    have hlog : Real.log k ≤ 0 := Real.log_nonpos hk.le hk1
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (V (γ t)) t := fun t ht => by
      have e : ‖γ t - c i‖ ≤ a := by
        simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.abs_exp]
        have h1 : Real.exp (t * Real.log k) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.1 hlog)
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz
      rw [hV1 i _ e]
      have h := ((((hasDerivAt_id t).mul_const (Real.log k)).exp).smul_const (z - c i)).const_add
        (c i : ℂ)
      refine h.congr_deriv ?_
      simp only [γ, add_sub_cancel_left, id, one_mul, smul_smul]
      rw [mul_comm]
    have h := dist_le_of_trajectories_ODE (v := fun _ => V) (δ := 0) (fun _ => hK)
      (f := fun u => Θ u (γ 0)) (g := γ) (a := 0) (b := 1)
      (fun u _ => (hΘd u (γ 0)).continuousAt.continuousWithinAt)
      (fun u _ => (hΘd u (γ 0)).hasDerivWithinAt)
      (fun u hu => (hγ u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hγ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simp [hΘ0]) 1
      (right_mem_Icc.2 zero_le_one)
    rw [zero_mul, dist_le_zero] at h
    have e0 : γ 0 = z := by simp [γ]
    rw [e0] at h
    change Θ 1 z = _
    rw [h]
    simp only [γ, one_mul, Real.exp_log hk, Complex.real_smul]

/-- Disjoint discs with real centres are moved along the real axis, in their order, from the
centres `c i` to the centres `c' i` and shrunk by the factor `k`, by an isotopy of the plane which
commutes with conjugation at every time and fixes the points of norm at least `R`. -/
theorem exists_isotopy (c c' : ι → ℝ) {a d R k : ℝ} (ha : 0 ≤ a) (hd : a < d) (hk : 0 < k)
    (hk1 : k ≤ 1)
    (hsep : ∀ i j, i ≠ j → 2 * d ≤ c i - c j ∧ 2 * d ≤ c' i - c' j ∨
      2 * d ≤ c j - c i ∧ 2 * d ≤ c' j - c' i)
    (hin : ∀ i, |c i| + d ≤ R ∧ |c' i| + d ≤ R) :
    ∃ Φ Ψ : ℝ × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧ (∀ z, Φ (0, z) = z) ∧
      (∀ s z, Φ (s, conj z) = conj (Φ (s, z))) ∧
      (∀ (s : ℝ) (z : ℂ), R ≤ ‖z‖ → Φ (s, z) = z) ∧
      ∀ (i : ι) (z : ℂ), ‖z - c i‖ ≤ a → Φ (1, z) = c' i + k * (z - c i) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have s0 : σ 0 = 0 := Real.smoothTransition.zero
  have s1 : σ 1 = 1 := Real.smoothTransition.one
  let b : ι → ℝ × ℝ → ℂ := fun i q => ((c i + σ q.1 * (c' i - c i) : ℝ) : ℂ)
  have hb : ∀ i, ContDiff ℝ ∞ (b i) := fun i => Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add ((hσc.comp contDiff_fst).mul contDiff_const))
  obtain ⟨F, G, hF, hG, hinv, hF0, hfix, hdisc, -, hconj⟩ :=
    BordismPresentation.Motion.exists_following b hb ha hd (fun i j hij q => by
      have h := hσ q.1
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rcases hsep i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_trans (by nlinarith [h.1, h.2]) (le_abs_self _)
      · exact le_trans (by nlinarith [h.1, h.2]) (neg_le_abs _)) (R := R) fun i q => by
      have h := hσ q.1
      rw [Complex.norm_real, Real.norm_eq_abs,
        show c i + σ q.1 * (c' i - c i) = (1 - σ q.1) * c i + σ q.1 * c' i by ring]
      have h1 := abs_add_le ((1 - σ q.1) * c i) (σ q.1 * c' i)
      rw [abs_mul, abs_mul, abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.2 h.2)] at h1
      nlinarith [h.1, h.2, (hin i).1, (hin i).2]
  obtain ⟨D, E, hD, hE, hDinv, hD0, hDc, hDfix, hDdisc⟩ := exists_shrinking c' ha hd hk hk1
    fun i j hij => by
      rcases hsep i j hij with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2.trans (le_abs_self _)
      · exact (h2.trans (by linarith)).trans (neg_le_abs _)
  have hsm : ∀ {Θ : (ℝ × ℝ) × ℂ → ℂ}, ContDiff ℝ ∞ Θ → ∀ {g : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => Θ ((σ p.1, 0), g p) := fun hΘ _ hg =>
    hΘ.comp (((hσc.comp contDiff_fst).prodMk contDiff_const).prodMk hg)
  refine ⟨fun p => D (p.1, F ((σ p.1, 0), p.2)), fun p => G ((σ p.1, 0), E (p.1, p.2)),
    hD.comp (contDiff_fst.prodMk (hsm hF contDiff_snd)),
    hsm hG (hE.comp (contDiff_fst.prodMk contDiff_snd)), fun s z => ⟨?_, ?_⟩, fun z => ?_,
    fun s z => ?_, fun s z hz => ?_, fun i z hz => ?_⟩
  · simp only [(hDinv _ _).1, (hinv _ (hσ s) 0 (by simp) _).1]
  · simp only [(hinv _ (hσ s) 0 (by simp) _).2, (hDinv _ _).2]
  · simp only [s0, hF0, hD0]
  · simp only [hconj (fun i q => Complex.conj_ofReal _), hDc]
  · simp only [(hfix _ z hz).1]
    refine hDfix s z fun i => ?_
    have h := norm_sub_norm_le z (c' i : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith [(hin i).2]
  · have h := hdisc i 1 (by simp) 0 (by simp) (z - c i) hz
    have e0 : b i (0, 0) = c i := by simp [b, s0]
    have e1 : b i (1, 0) = c' i := by simp [b, s1]
    rw [e0, e1, add_sub_cancel] at h
    simp only [s1, h]
    rw [hDdisc i _ (by rwa [add_sub_cancel_left]), add_sub_cancel_left]

end FurtherTheory.AxisIsotopy
