/-
Gauge transformations of eigenlines on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.RightGauge

/-!
# Gauge transformations on the lines

On each line of the covering the first connection is flat at both ends.  It vanishes on the left
end, and `rightGauge` turns its right end into zero.  This file continues `rightGauge`, up to a
constant factor, to all of the line, such that it is equal to one on the left end.  The continuation
is smooth in the line, too.

## Main definition

* `FurtherProofs.PropertyP.gaugedPart`: a component of a connection after a gauge transformation.

## Main results

* `FurtherProofs.PropertyP.lineDbar_gaugedPart`: gauge transforms of sections.
* `FurtherProofs.PropertyP.IsLineField.gauge`: gauge transforms of holomorphic endomorphisms.
* `FurtherProofs.PropertyP.exists_lineGauge`: the continuation.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

/-- A component of a connection after the gauge transformation `g`. -/
def gaugedPart (g a : ℂ → ℍ[ℝ]) (v z : ℂ) : ℍ[ℝ] := (g z * a z - fderiv ℝ g z v) * (g z)⁻¹

theorem lineDbar_gaugedPart {g a b s : ℂ → ℍ[ℝ]} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (h0 : g z ≠ 0) (hs : DifferentiableAt ℝ s z) :
    lineDbar (gaugedPart g a 1) (gaugedPart g b Complex.I) (fun z => g z * s z) z =
      g z * lineDbar a b s z := by
  have h1 : ∀ v, fderiv ℝ (fun z => g z * s z) z v = g z * fderiv ℝ s z v + fderiv ℝ g z v * s z :=
    fun v => congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L v) (hg.hasFDerivAt.mul' hs.hasFDerivAt).fderiv
  rw [lineDbar, lineDbar, h1, h1, gaugedPart, gaugedPart, mul_assoc _ _ (g z * s z),
    inv_mul_cancel_left₀ h0, mul_assoc _ _ (g z * s z), inv_mul_cancel_left₀ h0]
  noncomm_ring

/-- The gauge transform of the derivative of an endomorphism. -/
theorem fderiv_conj_add_lie {g a x : ℂ → ℍ[ℝ]} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (h0 : g z ≠ 0) (hx : DifferentiableAt ℝ x z) (v : ℂ) :
    fderiv ℝ (fun z => g z * x z * (g z)⁻¹) z v + ⁅gaugedPart g a v z, g z * x z * (g z)⁻¹⁆ =
      g z * (fderiv ℝ x z v + ⁅a z, x z⁆) * (g z)⁻¹ := by
  have h1 : fderiv ℝ (fun z => g z * x z * (g z)⁻¹) z v =
      g z * x z * -((g z)⁻¹ * fderiv ℝ g z v * (g z)⁻¹) +
        (g z * fderiv ℝ x z v + fderiv ℝ g z v * x z) * (g z)⁻¹ :=
    congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L v) ((hg.hasFDerivAt.mul' hx.hasFDerivAt).mul'
      ((hasFDerivAt_inv' (𝕜 := ℝ) h0).comp z hg.hasFDerivAt)).fderiv
  rw [h1, gaugedPart, Ring.lie_def, Ring.lie_def]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, inv_mul_cancel_left₀ h0]
  abel

theorem IsLineField.gauge {a b x y g : ℂ → ℍ[ℝ]} (h : IsLineField a b x y) (hg : ContDiff ℝ ∞ g)
    (h1 : ∀ z, ‖g z‖ = 1) (hp : ∀ z, g (z + 2 * Complex.I) = g z) :
    IsLineField (gaugedPart g a 1) (gaugedPart g b Complex.I) (fun z => g z * x z * (g z)⁻¹)
      fun z => g z * y z * (g z)⁻¹ := by
  have h0 : ∀ z, g z ≠ 0 := fun z => norm_ne_zero_iff.1 (by simp [h1])
  have hd := hg.differentiable (by simp)
  have hx := h.contDiff.2.2.1.differentiable (by simp)
  have hy := h.contDiff.2.2.2.differentiable (by simp)
  have hgi : ContDiff ℝ ∞ fun z => (g z)⁻¹ := contDiff_iff_contDiffAt.2 fun z => by
    simpa only [Ring.inverse_eq_inv'] using!
      (contDiffAt_ringInverse ℝ (Units.mk0 (g z) (h0 z))).comp z hg.contDiffAt
  have hc : ∀ {a : ℂ → ℍ[ℝ]}, ContDiff ℝ ∞ a → ∀ v, ContDiff ℝ ∞ (gaugedPart g a v) := fun ha v =>
    ((hg.mul ha).sub ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).mul hgi
  have hf : ∀ z, fderiv ℝ g (z + 2 * Complex.I) = fderiv ℝ g z := fun z => by
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := z) (2 * Complex.I)
    rwa [show (fun z => g (z + 2 * Complex.I)) = g from funext hp, eq_comm] at h2
  have hr : ∀ {z : ℂ} {q : ℍ[ℝ]}, q.re = 0 → (g z * q * (g z)⁻¹).re = 0 := fun {z q} hq => by
    rw [re_mul_comm, inv_mul_cancel_left₀ (h0 z), hq]
  have hr' : ∀ {a : ℂ → ℍ[ℝ]} {z : ℂ}, (a z).re = 0 → ∀ v, (gaugedPart g a v z).re = 0 :=
    fun {a z} ha v => by
      have h2 : (g z)⁻¹ = star (g z) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1]
        simp
      have h3 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
        ((hd z).hasFDerivAt.inner ℝ (hd z).hasFDerivAt).fderiv
      simp only [real_inner_self_eq_norm_sq, h1] at h3
      have h4 : ⟪fderiv ℝ g z v, g z⟫ = 0 := by
        simpa [real_inner_comm] using h3.symm
      rw [gaugedPart, sub_mul, Quaternion.re_sub, hr ha, h2, ← Quaternion.inner_def, h4, sub_zero]
  have hm : ∀ z p q, g z * p * (g z)⁻¹ * (g z * q * (g z)⁻¹) = g z * (p * q) * (g z)⁻¹ :=
    fun z p q => by simp only [mul_assoc, inv_mul_cancel_left₀ (h0 z)]
  exact
  { contDiff := ⟨hc h.contDiff.1 1, hc h.contDiff.2.1 Complex.I, (hg.mul h.contDiff.2.2.1).mul hgi,
      (hg.mul h.contDiff.2.2.2).mul hgi⟩
    add := fun z => by
      obtain ⟨e1, e2, e3, e4⟩ := h.add z
      simp only [gaugedPart, hf, hp, e1, e2, e3, e4, and_self]
    re_eq := fun z => by
      obtain ⟨e1, e2, e3, e4⟩ := h.re_eq z
      exact ⟨hr' e1 1, hr' e2 Complex.I, hr e3, hr e4⟩
    sq_eq := fun z => by
      rw [hm, hm, ← sub_mul, ← mul_sub, h.sq_eq, mul_neg_one, neg_mul, mul_inv_cancel₀ (h0 z)]
    mul_add := fun z => by rw [hm, hm, ← add_mul, ← _root_.mul_add, h.mul_add, mul_zero, zero_mul]
    fderiv_left := fun z => by
      rw [fderiv_conj_add_lie (hd z) (h0 z) (hx z), fderiv_conj_add_lie (hd z) (h0 z) (hy z),
        h.fderiv_left]
    fderiv_right := fun z => by
      rw [fderiv_conj_add_lie (hd z) (h0 z) (hx z), fderiv_conj_add_lie (hd z) (h0 z) (hy z),
        h.fderiv_right, mul_neg, neg_mul] }

/-- **The gauge transformation** of the lines near `p₀`. -/
theorem exists_lineGauge (a : Fin 2 → ℤˣ) (p₀ : curveRoots.Cover) :
    ∃ (k : ℍ[ℝ]) (g : ℂ × curveRoots.Cover → ℍ[ℝ]) (U : Set curveRoots.Cover),
      ‖k‖ = 1 ∧ U ∈ 𝓝 p₀ ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ g (univ ×ˢ U) ∧
      ∀ z, ∀ p ∈ U, ‖g (z, p)‖ = 1 ∧ g (z + 2 * Complex.I, p) = g (z, p) ∧
        (z.re ≤ 1 → g (z, p) = 1) ∧ (2 ≤ z.re → g (z, p) = k * rightGauge a z.im p) := by
  obtain ⟨k, hk, hk0, hk1, hk2⟩ : ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ k.re = 0 ∧ ⟪k, coverNormal p₀⟫ = 0 ∧
      ⟪k, coverNormal (a • p₀)⟫ = 0 := by
    set b : Fin 3 → ℍ[ℝ] := ![1, coverNormal p₀, coverNormal (a • p₀)] with hb
    have h1 : (Submodule.span ℝ (range b))ᗮ ≠ ⊥ := fun h => by
      have h2 := finrank_range_le_card (R := ℝ) b
      rw [Set.finrank, Submodule.orthogonal_eq_bot_iff.1 h, finrank_top,
        Quaternion.finrank_eq_four, Fintype.card_fin] at h2
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    have h2 : ∀ i, ⟪‖x‖⁻¹ • x, b i⟫ = 0 := fun i => by
      rw [inner_smul_left, real_inner_comm,
        Submodule.mem_orthogonal _ _ |>.1 hx _ (Submodule.subset_span (mem_range_self i)), mul_zero]
    refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx0, ?_, h2 1, h2 2⟩
    simpa [Quaternion.inner_def, hb] using h2 0
  set χ : ℝ → ℝ := fun r => Real.smoothTransition (r - 1)
  set v : ℂ × curveRoots.Cover → ℍ[ℝ] := fun w =>
    (1 - χ w.1.re) • 1 + χ w.1.re • (k * rightGauge a w.1.im w.2) with hv
  set U : Set curveRoots.Cover :=
    {p | |⟪k, coverNormal p⟫| < 1 ∧ |⟪k, coverNormal (a • p)⟫| < 1}
  have ha : a * a = 1 := funext fun i => Int.units_mul_self (a i)
  have hχ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ fun w : ℂ × curveRoots.Cover => χ w.1.re :=
    (Real.smoothTransition.contDiff.comp
      (Complex.reCLM.contDiff.sub contDiff_const)).comp_contMDiff contMDiff_fst
  have hvd : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ v :=
    ((contMDiff_const.sub hχ).smul contMDiff_const).add
      (hχ.smul ((ContinuousLinearMap.mul ℝ ℍ[ℝ] k).contMDiff.comp (contMDiff_rightGauge a)))
  have hR : ∀ t, ∀ p ∈ U, |⟪k, rightGauge a t p⟫| < 1 := fun t p hp => by
    have h1 : a ^ (-round t) = 1 ∨ a ^ (-round t) = a := by
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' (-round t)
      · exact .inl (by rw [hj, zpow_mul, zpow_two, ha, one_zpow])
      · exact .inr (by rw [hj, zpow_add_one, zpow_mul, zpow_two, ha, one_zpow, one_mul])
    have h2 : |⟪k, coverNormal (a ^ (-round t) • p)⟫| < 1 := by
      rcases h1 with h1 | h1 <;> rw [h1]
      · rw [one_smul]
        exact hp.1
      · exact hp.2
    have h3 : ⟪k, (1 : ℍ[ℝ])⟫ = 0 := by simpa [Quaternion.inner_def] using hk0
    rw [rightGauge, heightTurn_eq, inner_smul_right, inner_add_right, inner_smul_right,
      inner_smul_right, h3, mul_zero, add_zero, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
      one_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans_lt h2
  have h0 : ∀ z, ∀ p ∈ U, v (z, p) ≠ 0 := fun z p hp h => by
    set c := χ z.re
    set R := rightGauge a z.im p
    have h1 : (1 - c) • (1 : ℍ[ℝ]) = -(c • (k * R)) := eq_neg_of_add_eq_zero_left h
    have h2 : |1 - c| = |c| := by
      have h3 := congrArg norm h1
      rwa [norm_neg, norm_smul, norm_smul, norm_mul, hk, norm_rightGauge, norm_one, one_mul,
        mul_one, mul_one] at h3
    have h3 : c = 1 / 2 := by
      rcases abs_eq_abs.1 h2 with h3 | h3 <;> linarith
    have h4 : k * R = -1 := by
      rw [h3] at h1
      linear_combination (norm := module) (2 : ℝ) • h1
    have h5 : R = k := by
      have h6 : star k * k = 1 := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hk]
        simp
      rw [← one_mul R, ← h6, mul_assoc, h4, Quaternion.star_eq_neg.2 hk0, neg_mul_neg, mul_one]
    have h6 := hR z.im p hp
    rw [show rightGauge a z.im p = k from h5, real_inner_self_eq_norm_sq, hk] at h6
    norm_num at h6
  refine ⟨k, fun w => ‖v w‖⁻¹ • v w, U, hk, ?_, fun w hw => ?_, fun z p hp =>
    ⟨norm_smul_inv_norm (h0 z p hp), ?_, fun hz => ?_, fun hz => ?_⟩⟩
  · have hc : ∀ g : Fin 2 → ℤˣ, Continuous fun p : curveRoots.Cover => |⟪k, coverNormal (g • p)⟫| :=
      fun g => (continuous_const.inner (contMDiff_coverNormal.continuous.comp
        (RootData.contMDiff_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) g).continuous)).abs
    have h1 := (hc 1).tendsto p₀ |>.eventually_lt_const (u := 1) (by simp [hk1])
    have h2 := (hc a).tendsto p₀ |>.eventually_lt_const (u := 1) (by simp [hk2])
    filter_upwards [h1, h2] with p h3 h4
    exact ⟨by simpa using h3, h4⟩
  · have h1 := h0 w.1 w.2 hw.2
    exact (ContMDiffAt.comp w (((contDiffAt_norm ℝ h1).inv (norm_ne_zero_iff.2 h1)).smul
      contDiffAt_id).contMDiffAt (hvd w)).contMDiffWithinAt
  · have h1 : rightGauge a (z.im + 2) p = rightGauge a z.im p := by
      have h2 := rightGauge_add_one a (z.im + 1) (a • p)
      rwa [smul_smul, ha, one_smul, rightGauge_add_one a z.im p, neg_neg, add_assoc,
        one_add_one_eq_two] at h2
    simp [hv, h1]
  · have h1 : χ z.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [hv, h1]
  · have h1 : χ z.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [hv, h1, hk, norm_rightGauge]

end FurtherProofs.PropertyP
