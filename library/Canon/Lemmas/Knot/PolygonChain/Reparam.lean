/-
Changes of parameter of base paths.
-/
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.Knot.Reparam

/-!
# Changes of parameter of a base path

Let `φ` be a change of parameter of the circle with rates between two positive numbers, for
instance a piecewise linear one.  The links near the composite of a base path with `φ` are the
links near the base path, up to isotopy: a smooth approximation of `φ` carries a link near the
path to a link near the composite.

## Main results

* `Knot.exists_contDiff_near_of_rate`: smooth changes of parameter near a given one.
* `Knot.NearIso.of_comp`: the isotopy class of the composite is that of the path.
-/

open scoped Manifold ContDiff InnerProductSpace

open MeasureTheory

namespace Knot

/-- A change of parameter with rates between `c > 0` and `C` has, as near as wanted, smooth
changes of parameter with positive derivative. -/
theorem exists_contDiff_near_of_rate {φ : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ φ y - φ x) (hhi : ∀ x y, x ≤ y → φ y - φ x ≤ C * (y - x))
    (hper : ∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < deriv ψ x) ∧
      (∀ x, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) ∧ ∀ x, |ψ x - φ x| ≤ η := by
  have hC : 0 < C := by
    have h1 := hlo 0 1 zero_le_one
    have h2 := hhi 0 1 zero_le_one
    linarith
  have habs : ∀ x y, |φ y - φ x| ≤ C * |y - x| := by
    intro x y
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (by nlinarith [hlo x y h]), abs_of_nonneg (sub_nonneg.2 h)]
      exact hhi x y h
    · rw [abs_of_nonpos (by nlinarith [hlo y x h]), abs_of_nonpos (sub_nonpos.2 h)]
      linarith [hhi y x h]
  have hcont : Continuous φ :=
    (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC.le]
      exact habs y x).continuous
  have hr : 0 < η / C := div_pos hη hC
  let b : ContDiffBump (0 : ℝ) := ⟨η / C / 2, η / C, half_pos hr, half_lt_self hr⟩
  have hsm : ContDiff ℝ ∞ (mollify b φ) := contDiff_mollify b hcont
  have hint : ∀ z, Integrable fun t => b.normed volume t • φ (z - t) := fun z =>
    integrable_mollify b hcont z
  refine ⟨mollify b φ, hsm, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h1 := dirNear_mollify b hcont (ρ := η / C + 1) (by simp [b]) x 1 c hc
      fun a a' _ haa' _ => by
        simpa [RCLike.inner_apply] using hlo a a' haa'
    simpa [RCLike.inner_apply] using h1
  · simp only [mollify_apply, smul_eq_mul] at hint ⊢
    have e : (fun t => b.normed volume t * φ (x + 2 * Real.pi - t)) =
        fun t => b.normed volume t * φ (x - t) + b.normed volume t * (2 * Real.pi) := by
      funext t
      rw [show x + 2 * Real.pi - t = x - t + 2 * Real.pi by ring, hper, mul_add]
    rw [e, integral_add (hint x) (b.integrable_normed.mul_const _), integral_mul_const,
      b.integral_normed, one_mul]
  · rw [← Real.norm_eq_abs]
    refine norm_mollify_sub_le b hcont fun y hy => ?_
    rw [Real.norm_eq_abs]
    calc |φ y - φ x| ≤ C * |y - x| := habs x y
      _ ≤ C * (η / C) := mul_le_mul_of_nonneg_left hy.le hC.le
      _ = η := by field_simp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- **The class of a composite with a change of parameter is that of the path.** -/
theorem NearIso.of_comp {p : Fin n → ℝ → F} (hp : ∀ i, Continuous (p i))
    (hper : ∀ i, Function.Periodic (p i) (2 * Real.pi)) {φ : Fin n → ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ i x y, x ≤ y → c * (y - x) ≤ φ i y - φ i x)
    (hhi : ∀ i x y, x ≤ y → φ i y - φ i x ≤ C * (y - x))
    (hφ : ∀ i x, φ i (x + 2 * Real.pi) = φ i x + 2 * Real.pi) {L : Link 𝓘(ℝ, F) F n}
    (h : NearIso (fun i x => p i (φ i x)) L) : NearIso p L := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := h
  obtain ⟨η, hη, hηle⟩ : ∃ η, 0 < η ∧ ∀ i x y, |y - x| < η → ‖p i y - p i x‖ ≤ ε / 2 := by
    choose η hη Hη using fun i =>
      exists_forall_norm_sub_le_of_periodic (hp i) (hper i) (half_pos hε)
    obtain ⟨η₀, hη₀, hle⟩ := exists_pos_forall_le_of_finite η hη
    exact ⟨η₀, hη₀, fun i x y hxy => Hη i x y (hxy.trans_le (hle i))⟩
  have hcρ : 0 < c * ρ / 2 := half_pos (mul_pos hc hρ)
  choose ψ hψ hψpos hψper hψnear using fun i =>
    exists_contDiff_near_of_rate hc (hlo i) (hhi i) (hφ i) (lt_min hcρ (half_pos hη))
  refine ⟨c * ρ / 2, hcρ, ε / 2, half_pos hε, fun L' hL' => ?_⟩
  have hiso := L'.isotopic_reparam ψ hψ hψpos hψper
  refine hiso.trans (H _ ⟨fun i t => ?_, fun i x w m hm hmono => ?_⟩)
  · rw [Link.reparam_apply]
    have h1 := hL'.1 i (ψ i t)
    have h2 := hηle i (φ i t) (ψ i t)
      ((hψnear i t).trans (min_le_right _ _) |>.trans_lt (half_lt_self hη))
    calc ‖L' i (ψ i t) - p i (φ i t)‖
        ≤ ‖L' i (ψ i t) - p i (ψ i t)‖ + ‖p i (ψ i t) - p i (φ i t)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  · have hC : 0 < C := by
      have h1 := hlo i 0 1 zero_le_one
      have h2 := hhi i 0 1 zero_le_one
      linarith
    have hcont : Continuous (φ i) := by
      have : LipschitzWith C.toNNReal (φ i) := LipschitzWith.of_dist_le_mul fun a a' => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC.le]
        rcases le_total a a' with haa | haa
        · rw [abs_of_nonpos (by nlinarith [hlo i a a' haa]), abs_of_nonpos (sub_nonpos.2 haa)]
          linarith [hhi i a a' haa]
        · rw [abs_of_nonneg (by nlinarith [hlo i a' a haa]), abs_of_nonneg (sub_nonneg.2 haa)]
          exact hhi i a' a haa
      exact this.continuous
    have hsmono : StrictMono (φ i) := fun a a' haa' => by
      nlinarith [hlo i a a' haa'.le, mul_pos hc (sub_pos.2 haa')]
    have hrate : MonoRate (p i) w (m / C) (φ i (x - ρ)) (φ i (x + ρ)) := by
      intro a a' ha haa' ha'
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by linarith : x - ρ ≤ x + ρ)
        hcont.continuousOn ⟨ha, haa'.trans ha'⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith : x - ρ ≤ x + ρ)
        hcont.continuousOn ⟨ha.trans haa', ha'⟩
      have hst : s ≤ t := hsmono.le_iff_le.1 haa'
      calc m / C * (φ i t - φ i s) ≤ m / C * (C * (t - s)) :=
            mul_le_mul_of_nonneg_left (hhi i s t hst) (div_pos hm hC).le
        _ = m * (t - s) := by field_simp
        _ ≤ _ := hmono s t hs.1 hst ht.2
    have hnear := abs_le.1 ((hψnear i x).trans (min_le_left _ _))
    have h1 := hlo i (x - ρ) x (by linarith)
    have h2 := hlo i x (x + ρ) (by linarith)
    have e1 : c * (x - (x - ρ)) = c * ρ := by ring
    have e2 : c * (x + ρ - x) = c * ρ := by ring
    have h3 := hL'.2 i (ψ i x) w (m / C) (div_pos hm hC)
      (hrate.mono (by linarith) (by linarith))
    have hd : HasDerivAt (fun t => L' i (ψ i t)) (deriv (ψ i) x • deriv (L' i) (ψ i x)) x :=
      (((L'.contDiff i).differentiable (by simp) _).hasDerivAt).scomp x
        (((hψ i).differentiable (by simp) x).hasDerivAt)
    show 0 < ⟪deriv (fun t => L' i (ψ i t)) x, w⟫_ℝ
    rw [hd.deriv, real_inner_smul_left]
    exact mul_pos (hψpos i x) h3

end Knot
