/-
A differential pulled back to a multiple of itself about a fixed point.
-/
import Canon.Lemmas.Kleinian.Deformation.Pullback
import Canon.Lemmas.Kleinian.Gluing.ParabolicRigidity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Rigidity at a fixed point in the domain

A transformation of infinite order with a fixed point in a connected domain, which pulls a
non-zero quadratic differential back to a multiple of itself there, is not parabolic, and in the
coordinate with its two fixed points at zero and infinity the differential is a monomial.  So
every transformation which pulls the differential back to a multiple somewhere in the domain fixes
the second fixed point: the two have a common eigenvector.

## Main results

* `Kleinian.Gluing.exists_mul_pow_eq_of_fixedPoint`: the monomial.
* `Kleinian.Gluing.exists_common_eigenvector_of_fixedPoint`: the common eigenvector.
-/

open Filter Topology Set Complex Kleinian.Deformation Matrix
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

variable {O : Set ℂ} {F : ℂ → ℂ} {M : SL(2, ℂ)} {p t : ℂ}

/-- With `λ = c p + d` at a fixed point `p` off the pole, `(a - c p) λ = 1`. -/
theorem sub_mul_denominator_eq_one (hfix : M 0 0 * p + M 0 1 = p * (M 1 0 * p + M 1 1)) :
    (M 0 0 - M 1 0 * p) * (M 1 0 * p + M 1 1) = 1 := by
  linear_combination det_entries M + M 1 0 * hfix

/-- A transformation with two independent eigenvectors has `k`-th power one if the `k`-th powers
of the eigenvalues are one. -/
theorem pow_eq_one_of_mulVec {u w : Fin 2 → ℂ} {l m : ℂ} (hu : M.val *ᵥ u = l • u)
    (hw : M.val *ᵥ w = m • w) (hind : u 0 * w 1 - u 1 * w 0 ≠ 0) {k : ℕ} (hl : l ^ k = 1)
    (hm : m ^ k = 1) : M ^ k = 1 := by
  have key : ∀ {v : Fin 2 → ℂ} {s : ℂ}, M.val *ᵥ v = s • v →
      ∀ j : ℕ, (M.val ^ j) *ᵥ v = s ^ j • v := fun {v s} hv j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
        ← pow_succ]
  have h1 := key hu k
  have h2 := key hw k
  rw [hl, one_smul] at h1
  rw [hm, one_smul] at h2
  set X := M.val ^ k with hX
  have e : ∀ i, X i 0 * u 0 + X i 1 * u 1 = u i ∧ X i 0 * w 0 + X i 1 * w 1 = w i := fun i => by
    have a1 := congrFun h1 i
    have a2 := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a1 a2
    exact ⟨a1, a2⟩
  obtain ⟨e1, e2⟩ := e 0
  obtain ⟨e3, e4⟩ := e 1
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hX, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp <;> apply mul_right_cancel₀ hind
  · linear_combination w 1 * e1 - u 1 * e2
  · linear_combination -w 0 * e1 + u 0 * e2
  · linear_combination w 1 * e3 - u 1 * e4
  · linear_combination -w 0 * e3 + u 0 * e4

/-- **The monomial.**  About a fixed point in the domain of a transformation of infinite order
which pulls `F` back to a multiple, `F (z) l (z) ^ (n + 4) = A (z - p) ^ n` with `A ≠ 0` and `l`
the linear form of the other fixed point, which does not vanish on the domain. -/
theorem exists_mul_pow_eq_of_fixedPoint (hO : IsOpen O) (hOc : IsPreconnected O)
    (hF : DifferentiableOn ℂ F O) (hne : ∃ z ∈ O, F z ≠ 0)
    (hM : ∀ n : ℕ, 0 < n → M ^ n ≠ 1) (hp : p ∈ O) (hpole : M 1 0 * p + M 1 1 ≠ 0)
    (hfix : moebiusMap M p = p)
    (hid : ∀ᶠ z in 𝓝 p, F (moebiusMap M z) * moebiusDeriv M z ^ 2 = t * F z) :
    ∃ e A : ℂ, A ≠ 0 ∧ M.val *ᵥ ![-e, M 1 0] = (M 1 0 * p + M 1 1)⁻¹ • ![-e, M 1 0] ∧
      M 1 0 * p + e ≠ 0 ∧
      ∃ n : ℕ, ∀ z ∈ O, F z * (M 1 0 * z + e) ^ (n + 4) = A * (z - p) ^ n ∧
        M 1 0 * z + e ≠ 0 := by
  set c := M 1 0 with hc
  set d := M 1 1 with hd
  set l := c * p + d with hl
  have hfix' : M 0 0 * p + M 0 1 = p * l := by
    rw [moebiusMap, div_eq_iff hpole] at hfix
    exact hfix
  have hinvl : (M 0 0 - c * p) * l = 1 := sub_mul_denominator_eq_one hfix'
  set e := l - M 0 0 with he
  have hFa : AnalyticOnNhd ℂ F O := hF.analyticOnNhd hO
  have hdenne : ∀ᶠ z in 𝓝 p, c * z + d ≠ 0 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne hpole
  have hsub : ∀ z, c * z + d ≠ 0 → moebiusMap M z - p = (z - p) / (l * (c * z + d)) :=
      fun z hz => by
    rw [moebiusMap, div_sub' hz, div_eq_div_iff hz (mul_ne_zero hpole hz)]
    linear_combination ((c * z + d) * (z - p)) * hinvl + ((c * z + d) * l) * hfix'
  have hid' : ∀ᶠ z in 𝓝 p, F (moebiusMap M z) / (c * z + d) ^ 4 = t * F z := by
    filter_upwards [hid] with z hz
    rw [← hz, moebiusDeriv, inv_pow, ← pow_mul, div_eq_mul_inv]
  have hnzero : ¬∀ᶠ z in 𝓝 p, F z = 0 := fun h => by
    obtain ⟨z, hz, hFz⟩ := hne
    exact hFz (hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hOc hp h hz)
  -- the eigenvalues are not plus or minus one
  have hl2 : l ^ 2 ≠ 1 := fun hsq => by
    have hc0 : c ≠ 0 := fun h0 => by
      have hld : l = d := by simp [hl, h0]
      have ha : M 0 0 = d := by
        have : M 0 0 * d = 1 := by simpa [h0, hld] using hinvl
        have hdd : d * d = 1 := by rw [← sq, ← hld, hsq]
        linear_combination d * this - M 0 0 * hdd
      have hb : M 0 1 = 0 := by linear_combination hfix' - p * ha + p * hld
      refine hM 2 two_pos (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
      have hdd : d * d = 1 := by rw [← sq, ← hld, hsq]
      rw [Matrix.SpecialLinearGroup.coe_pow, sq]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, ← hc, ← hd, h0, hdd]
    refine hnzero (eventually_eq_zero_of_pullback_parabolic (c := c * l) (t := t) (hFa p hp)
      (mul_ne_zero hc0 hpole) ?_)
    filter_upwards [hid', hdenne] with z hz hzden
    have hu : c * l * (z - p) + 1 = l * (c * z + d) := by linear_combination -hsq
    have hpar : parabolicMap p (c * l) z = moebiusMap M z := by
      rw [parabolicMap, hu, ← hsub z hzden]
      ring
    have h4 : l ^ 4 = 1 := by rw [show l ^ 4 = (l ^ 2) ^ 2 by ring, hsq, one_pow]
    rw [hpar, hu, mul_pow, h4, one_mul]
    exact hz
  have hlp : c * p + e ≠ 0 := fun h => hl2 (by
    linear_combination l * h + hinvl)
  have hv : M.val *ᵥ ![-e, c] = l⁻¹ • ![-e, c] := by
    have hdet := det_entries M
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hpole, he]
      linear_combination -(M 0 0 - l) * hinvl - l * c * hfix'
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ← hc, ← hd]
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hpole, he]
      linear_combination -c * hinvl
  -- the regular part
  obtain ⟨n, h, hh, hh0, hFh⟩ := (hFa p hp).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnzero
  set K : ℂ → ℂ := fun z => h z * (c * z + e) ^ (n + 4) with hK
  have hKa : AnalyticAt ℂ K p :=
    hh.mul (((analyticAt_const.mul analyticAt_id).add analyticAt_const).pow _)
  have hMc : ContinuousAt (moebiusMap M) p := (hasDerivAt_moebiusMap hpole).continuousAt
  have hMlim : Tendsto (moebiusMap M) (𝓝 p) (𝓝 p) := by
    have := hMc.tendsto
    rwa [hfix] at this
  have hKT : ∀ᶠ z in 𝓝[≠] p, K (moebiusMap M z) = t * l ^ (2 * n + 4) * K z := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hid',
      eventually_nhdsWithin_of_eventually_nhds hFh,
      eventually_nhdsWithin_of_eventually_nhds (hMlim.eventually hFh),
      eventually_nhdsWithin_of_eventually_nhds hdenne, self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
    have hzp : z - p ≠ 0 := sub_ne_zero.2 h5
    rw [h3, h2, smul_eq_mul, smul_eq_mul, hsub z h4, div_pow, div_mul_eq_mul_div, div_div,
      div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hpole h4)) (pow_ne_zero _ h4))] at h1
    have h1' : h (moebiusMap M z) = t * h z * l ^ n * (c * z + d) ^ (n + 4) := by
      refine mul_left_cancel₀ (pow_ne_zero n hzp) (h1.trans ?_)
      rw [mul_pow, pow_add]
      ring
    have hlM : c * moebiusMap M z + e = l * (c * z + e) / (c * z + d) := by
      rw [moebiusMap, eq_div_iff h4, add_mul, mul_assoc, div_mul_cancel₀ _ h4, he]
      linear_combination c * hfix'
    simp only [hK]
    rw [h1', hlM, div_pow, mul_pow, show 2 * n + 4 = n + (n + 4) by ring, pow_add l n (n + 4)]
    field_simp
  have hKT' : ∀ᶠ z in 𝓝 p, K (moebiusMap M z) = K z := by
    have hKc : ContinuousAt (fun z => K (moebiusMap M z)) p :=
      hKa.continuousAt.comp_of_eq hMc hfix
    have hx : K (moebiusMap M p) = t * l ^ (2 * n + 4) * K p := tendsto_nhds_unique_of_eventuallyEq
      (hKc.mono_left nhdsWithin_le_nhds)
      ((hKa.continuousAt.const_mul _).mono_left nhdsWithin_le_nhds) hKT
    have hKp : K p ≠ 0 := mul_ne_zero hh0 (pow_ne_zero _ hlp)
    have hT : t * l ^ (2 * n + 4) = 1 := by
      rw [hfix] at hx
      exact mul_right_cancel₀ hKp (by rw [one_mul]; exact hx.symm)
    rw [← nhdsNE_sup_pure, eventually_sup]
    exact ⟨hKT.mono fun z hz => by rw [hz, hT, one_mul], by simp [hfix]⟩
  -- it is constant
  have hconst : ∀ᶠ z in 𝓝 p, K z - K p = 0 := by
    by_contra hnc
    obtain ⟨m, h', hh', hh'0, hKh⟩ :=
      (hKa.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnc
    have hm : m ≠ 0 := fun h0 => hh'0 (by simpa [h0, hK] using hKh.self_of_nhds.symm)
    have hfun : ∀ᶠ z in 𝓝[≠] p, h' (moebiusMap M z) = (l * (c * z + d)) ^ m * h' z := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hKT',
        eventually_nhdsWithin_of_eventually_nhds hKh,
        eventually_nhdsWithin_of_eventually_nhds (hMlim.eventually hKh),
        eventually_nhdsWithin_of_eventually_nhds hdenne, self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
      have hzp : z - p ≠ 0 := sub_ne_zero.2 h5
      rw [Pi.sub_apply, h1, smul_eq_mul, hsub z h4, div_pow, div_mul_eq_mul_div] at h3
      rw [Pi.sub_apply, h3, smul_eq_mul,
        div_eq_iff (pow_ne_zero _ (mul_ne_zero hpole h4))] at h2
      exact mul_left_cancel₀ (pow_ne_zero m hzp) (h2.trans (by ring))
    have hcont : ContinuousAt (fun z => (l * (c * z + d)) ^ m * h' z) p :=
      (((continuous_const.mul continuous_id).add continuous_const).const_mul l |>.pow
        m).continuousAt.mul hh'.continuousAt
    have hx := tendsto_nhds_unique_of_eventuallyEq
      ((hh'.continuousAt.comp_of_eq hMc hfix).mono_left nhdsWithin_le_nhds)
      (hcont.mono_left nhdsWithin_le_nhds) hfun
    simp only [Function.comp_apply, hfix, ← hl] at hx
    have hroot : l ^ (2 * m) = 1 := by
      rw [show 2 * m = m + m by ring, pow_add, ← mul_pow]
      exact mul_right_cancel₀ hh'0 (by rw [one_mul]; exact hx.symm)
    refine hM (2 * m) (by omega) (pow_eq_one_of_mulVec (u := ![p, 1]) (l := l) ?_ hv ?_ hroot ?_)
    · ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        linear_combination hfix'
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp [hl, ← hc, ← hd]
    · simpa [mul_comm p] using hlp
    · rw [inv_pow, hroot, inv_one]
  refine ⟨e, K p, mul_ne_zero hh0 (pow_ne_zero _ hlp), hv, hlp, n, ?_⟩
  have hall : EqOn (fun z => F z * (c * z + e) ^ (n + 4)) (fun z => K p * (z - p) ^ n) O :=
    (hFa.mul fun z _ => ((analyticAt_const.mul analyticAt_id).add analyticAt_const).pow _)
      |>.eqOn_of_preconnected_of_eventuallyEq
        (fun z _ => analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow _)) hOc hp <| by
      filter_upwards [hFh, hconst] with z h1 h2
      simp only [hK, sub_eq_zero] at h2
      show F z * (c * z + e) ^ (n + 4) = K p * (z - p) ^ n
      simp only [h1, smul_eq_mul, hK]
      rw [← h2]
      ring
  refine fun z hz => ⟨hall hz, fun h0 => ?_⟩
  have h2 := hall hz
  simp only [h0, zero_pow (Nat.succ_ne_zero (n + 3)), mul_zero] at h2
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn, hK, hh0, hlp] at h2
  · rw [eq_comm, mul_eq_zero, pow_eq_zero_iff hn, sub_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact mul_ne_zero hh0 (pow_ne_zero _ hlp) h2
    · exact hlp (h2 ▸ h0)

/-- **A fixed point in the domain forces a common eigenvector.**  If `M` of infinite order fixes a
point of the domain and pulls `F ≠ 0` back to a multiple there, some eigenvector of `M` is an
eigenvector of every transformation which pulls `F` back to a multiple near some point of the
domain that it maps into the domain. -/
theorem exists_common_eigenvector_of_fixedPoint (hO : IsOpen O) (hOc : IsPreconnected O)
    (hF : DifferentiableOn ℂ F O) (hne : ∃ z ∈ O, F z ≠ 0)
    (hM : ∀ n : ℕ, 0 < n → M ^ n ≠ 1) (hp : p ∈ O) (hpole : M 1 0 * p + M 1 1 ≠ 0)
    (hfix : moebiusMap M p = p)
    (hid : ∀ᶠ z in 𝓝 p, F (moebiusMap M z) * moebiusDeriv M z ^ 2 = t * F z) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ a : ℂ, M.val *ᵥ v = a • v) ∧
      ∀ (N : SL(2, ℂ)) (q t' : ℂ), q ∈ O → N 1 0 * q + N 1 1 ≠ 0 → moebiusMap N q ∈ O →
        (∀ᶠ z in 𝓝 q, F (moebiusMap N z) * moebiusDeriv N z ^ 2 = t' * F z) →
        ∃ a : ℂ, N.val *ᵥ v = a • v := by
  obtain ⟨e, A, hA, hv, hlp, n, hmono⟩ :=
    exists_mul_pow_eq_of_fixedPoint hO hOc hF hne hM hp hpole hfix hid
  set c := M 1 0 with hc
  refine ⟨![-e, c], fun h0 => hlp ?_, ⟨_, hv⟩, fun N q t' hq hNpole hNq hN => ?_⟩
  · have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1 h2
    linear_combination p * h2 - h1
  -- the numerators of the two linear forms after `N`
  set L₀ : ℂ → ℂ := fun z => (N 0 0 * z + N 0 1) - p * (N 1 0 * z + N 1 1) with hL₀
  set L₁ : ℂ → ℂ := fun z => c * (N 0 0 * z + N 0 1) + e * (N 1 0 * z + N 1 1) with hL₁
  have hmaps : ∀ᶠ z in 𝓝 q, moebiusMap N z ∈ O :=
    (hasDerivAt_moebiusMap hNpole).continuousAt.eventually_mem (hO.mem_nhds hNq)
  have hnear : ∀ᶠ z in 𝓝 q,
      t' * (z - p) ^ n * L₁ z ^ (n + 4) = L₀ z ^ n * (c * z + e) ^ (n + 4) := by
    filter_upwards [hN, hmaps, hO.mem_nhds hq,
      (((continuous_const (y := N 1 0)).mul continuous_id).add
        (continuous_const (y := N 1 1))).continuousAt.eventually_ne hNpole] with z h1 h2 h3 h4
    replace h4 : N 1 0 * z + N 1 1 ≠ 0 := h4
    have hFN := (hmono _ h2).1
    rw [moebiusDeriv, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ h4)] at h1
    have hL1 : c * moebiusMap N z + e = L₁ z / (N 1 0 * z + N 1 1) := by
      simp only [hL₁, moebiusMap]
      rw [eq_div_iff h4, add_mul, mul_assoc, div_mul_cancel₀ _ h4]
    have hL0 : moebiusMap N z - p = L₀ z / (N 1 0 * z + N 1 1) := by
      simp only [hL₀, moebiusMap]
      rw [eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]
    rw [h1, hL1, hL0, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ h4) (pow_ne_zero _ h4)] at hFN
    have hFN' : t' * F z * L₁ z ^ (n + 4) = A * L₀ z ^ n := by
      refine mul_right_cancel₀ (pow_ne_zero (n + 4) h4) ?_
      rw [← hFN]
      ring
    refine mul_left_cancel₀ hA ?_
    calc A * (t' * (z - p) ^ n * L₁ z ^ (n + 4))
        = t' * (F z * (c * z + e) ^ (n + 4)) * L₁ z ^ (n + 4) := by rw [(hmono _ h3).1]; ring
      _ = (t' * F z * L₁ z ^ (n + 4)) * (c * z + e) ^ (n + 4) := by ring
      _ = A * (L₀ z ^ n * (c * z + e) ^ (n + 4)) := by rw [hFN']; ring
  have hglobal : ∀ z, t' * (z - p) ^ n * L₁ z ^ (n + 4) = L₀ z ^ n * (c * z + e) ^ (n + 4) := by
    refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ hnear) <;>
      exact (differentiableOn_univ.2 (by simp only [hL₀, hL₁]; fun_prop)).analyticOnNhd
        isOpen_univ
  have ht' : t' ≠ 0 := fun h0 => by
    have hev : ∀ᶠ z in 𝓝 q, L₀ z = 0 := by
      filter_upwards [hO.mem_nhds hq] with z hz
      have := hglobal z
      rw [h0, zero_mul, zero_mul, eq_comm, mul_eq_zero,
        or_iff_left (pow_ne_zero _ (hmono z hz).2), pow_eq_zero_iff'] at this
      exact this.1
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := hball (y := q) (by simpa using hδ)
    have h2 := hball (y := q + (δ / 2 : ℝ)) (by simp [abs_of_pos hδ, hδ])
    simp only [hL₀] at h1 h2
    have hd0 : N 0 0 - p * N 1 0 = 0 := by
      refine mul_right_cancel₀ (b := ((δ / 2 : ℝ) : ℂ)) (ofReal_ne_zero.2 (half_pos hδ).ne') ?_
      linear_combination h2 - h1
    have hd1 : N 0 1 - p * N 1 1 = 0 := by linear_combination h1 - q * hd0
    exact one_ne_zero (α := ℂ) (by linear_combination -det_entries N + N 1 1 * hd0 - N 1 0 * hd1)
  rcases eq_or_ne c 0 with hc0 | hc0
  · -- the other fixed point is at infinity
    have he : e ≠ 0 := by simpa [hc0] using hlp
    have hN10 : N 1 0 = 0 := by
      by_contra hN10
      have := hglobal (-N 1 1 / N 1 0)
      have hz : N 1 0 * (-N 1 1 / N 1 0) + N 1 1 = 0 := by field_simp; ring
      simp only [hL₁, hL₀, hc0, hz, zero_mul, mul_zero, sub_zero, zero_add,
        zero_pow (Nat.succ_ne_zero (n + 3))] at this
      rw [eq_comm, mul_eq_zero, pow_eq_zero_iff'] at this
      rcases this with h | h
      · have h1 := h.1
        field_simp at h1
        exact one_ne_zero (α := ℂ) (by linear_combination -det_entries N - h1)
      · exact pow_ne_zero _ he h
    refine ⟨N 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0, hN10]
  · have := hglobal (-e / c)
    have hz : c * (-e / c) + e = 0 := by field_simp; ring
    rw [hz, zero_pow (Nat.succ_ne_zero (n + 3)), mul_zero, mul_eq_zero, mul_eq_zero,
      or_iff_right ht', pow_eq_zero_iff', pow_eq_zero_iff'] at this
    rcases this with h | h
    · exact absurd (by rw [← sub_eq_zero.1 h.1]; exact hz) hlp
    · have hX := h.1
      simp only [hL₁] at hX
      field_simp at hX
      refine ⟨(N 1 0 * -e + N 1 1 * c) / c, ?_⟩
      ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        linear_combination hX
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp

end Kleinian.Gluing
