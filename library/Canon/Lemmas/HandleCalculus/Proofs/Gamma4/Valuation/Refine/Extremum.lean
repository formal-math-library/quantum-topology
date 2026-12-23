/-
The extreme points of balls, and functions with one negative side near a point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency

/-!
# Extreme points of balls

A highest point of a ball is a tangency with the inside below, a lowest one a tangency with the
inside above. Functions with one negative side have positively proportional differentials at a
common regular zero, and tangencies are kept where a diffeomorphism rests.

## Main results

* `HandleCalculus.Gamma4.exists_isTangency_of_le`, `HandleCalculus.Gamma4.exists_isTangency_of_ge`
* `HandleCalculus.Gamma4.exists_pos_ratio`
* `HandleCalculus.Gamma4.IsTangency.image_of_eqOn`, `HandleCalculus.Gamma4.IsTangency.mul_pos`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

section Ratio

variable {F G : ℂ × ℝ → ℝ} {x : ℂ × ℝ}

/-- A linear form which is not positive where another is negative is a multiple of it. -/
theorem exists_nonneg_mul_of_halfspace {S T : (ℂ × ℝ) →L[ℝ] ℝ} (hT : T ≠ 0)
    (h : ∀ v, T v < 0 → S v ≤ 0) : ∃ l : ℝ, 0 ≤ l ∧ S = l • T := by
  obtain ⟨v₁, hv₁⟩ : ∃ v, T v ≠ 0 := by
    by_contra! h0
    exact hT (ContinuousLinearMap.ext h0)
  set v₀ := (-(T v₁)⁻¹) • v₁
  have hv₀ : T v₀ = -1 := by simp [v₀, hv₁]
  refine ⟨-S v₀, neg_nonneg.2 (h v₀ (by linarith)), ContinuousLinearMap.ext fun u => ?_⟩
  have hk : S (u + T u • v₀) = 0 := by
    have h0 : T (u + T u • v₀) = 0 := by simp [hv₀]
    set k := u + T u • v₀
    by_contra hne
    have := h (v₀ + ((|S v₀| + 1) / S k) • k) (by simp [hv₀, h0])
    simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith [neg_abs_le (S v₀)]
  simp only [map_add, map_smul, smul_eq_mul] at hk
  simp only [smul_apply, smul_eq_mul]
  linarith

/-- **Functions with one negative side** have positively proportional differentials at a common
regular zero. -/
theorem exists_pos_ratio (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (hFx : F x = 0) (hGx : G x = 0) (hF0 : fderiv ℝ F x ≠ 0) (hG0 : fderiv ℝ G x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, F y < 0 → G y ≤ 0) :
    ∃ l : ℝ, 0 < l ∧ fderiv ℝ G x = l • fderiv ℝ F x := by
  obtain ⟨l, hl, e⟩ := exists_nonneg_mul_of_halfspace (S := fderiv ℝ G x) hF0 fun v hv => by
    by_contra! hpos
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝[>] 0) (𝓝 x) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) x
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨hs, hs'⟩, hs''⟩ := (((eventually_neg_of_fderiv_neg hF hFx hv).and
      (eventually_neg_of_fderiv_neg (F := fun q => -G q) hG.neg (by simp [hGx])
        (by rw [fderiv_fun_neg]; simpa using hpos))).and (ht.eventually h)).exists
    linarith [hs'' hs]
  exact ⟨l, hl.lt_of_ne fun h0 => hG0 (by rw [e, ← h0, zero_smul]), e⟩

end Ratio

/-! ## Extreme points -/

variable {B : Set (ℂ × ℝ)} {x : ℂ × ℝ} {τ : ℝ}

/-- Near a point which is highest in a ball the function of a marking only falls downwards. -/
theorem fderiv_ballFun_of_extreme {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hx : x ∈ φ '' unitBall) {k : ℝ}
    (hk : k ≠ 0) (h : ∀ᶠ y in 𝓝 x, y ∈ φ '' unitBall → k * y.2 ≤ k * x.2) :
    ballFun φ x = 0 ∧ (∀ a : ℂ, fderiv ℝ (ballFun φ) x (a, 0) = 0) ∧
      0 < k * fderiv ℝ (ballFun φ) x (0, 1) := by
  set F := ballFun φ
  set T := fderiv ℝ F x
  have hFd : Differentiable ℝ F := (contDiff_ballFun φ).differentiable (by simp)
  have hle : F x ≤ 0 := by rw [image_unitBall_eq] at hx; exact hx
  have hline : ∀ v : ℂ × ℝ, Tendsto (fun s : ℝ => x + s • v) (𝓝[>] 0) (𝓝 x) := fun v =>
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) x
      (by simp)).mono_left nhdsWithin_le_nhds
  have hin : ∀ v : ℂ × ℝ, (∀ᶠ s : ℝ in 𝓝[>] 0, F (x + s • v) ≤ 0) → k * v.2 ≤ 0 := by
    intro v hv
    obtain ⟨s, ⟨hs, hs'⟩, hs0 : 0 < s⟩ := ((hv.and ((hline v).eventually h)).and
      self_mem_nhdsWithin).exists
    have := hs' (by rw [image_unitBall_eq]; exact hs)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
    nlinarith
  have h0 : F x = 0 := by
    refine hle.antisymm (not_lt.1 fun hlt => ?_)
    have := hin (0, k) ((hline (0, k)).eventually
      ((hFd x).continuousAt.eventually_lt_const hlt) |>.mono fun s hs => hs.le)
    nlinarith [mul_self_pos.2 hk]
  have hfall : ∀ v, T v < 0 → k * v.2 ≤ 0 := fun v hv =>
    hin v ((eventually_neg_of_fderiv_neg (hFd x) h0 hv).mono fun s hs => hs.le)
  obtain ⟨l, hl, e⟩ := exists_nonneg_mul_of_halfspace
    (S := k • ContinuousLinearMap.snd ℝ ℂ ℝ) (fderiv_ballFun_ne_zero φ h0) fun v hv => by
      simpa using hfall v hv
  have happ : ∀ v : ℂ × ℝ, k * v.2 = l * T v := fun v => by
    simpa using DFunLike.congr_fun e v
  have hl0 : l ≠ 0 := fun hl0 => hk (by simpa [hl0] using happ (0, 1))
  refine ⟨h0, fun a => ?_, ?_⟩
  · have := happ (a, 0)
    simpa [hl0] using this.symm
  · have := happ (0, 1)
    simp only [mul_one] at this
    rw [this, mul_assoc]
    exact mul_pos (hl.lt_of_ne hl0.symm) (mul_self_pos.2 fun hT => hk (by simpa [hT] using this))

/-- **A highest point of a ball is a tangency with the inside below.** -/
theorem exists_isTangency_of_le (hB : IsBall B) (hx : x ∈ B)
    (h : ∀ᶠ y in 𝓝 x, y ∈ B → y.2 ≤ x.2) : ∃ τ > 0, IsTangency B x τ := by
  obtain ⟨φ, -, rfl⟩ := hB
  obtain ⟨h0, hh, hv⟩ := fderiv_ballFun_of_extreme hx one_ne_zero
    (h.mono fun y hy hyB => by simpa using hy hyB)
  exact ⟨1, one_pos, isTangency_image_iff.2 ⟨h0, hh, hv⟩⟩

/-- **A lowest point of a ball is a tangency with the inside above.** -/
theorem exists_isTangency_of_ge (hB : IsBall B) (hx : x ∈ B)
    (h : ∀ᶠ y in 𝓝 x, y ∈ B → x.2 ≤ y.2) : ∃ τ < 0, IsTangency B x τ := by
  obtain ⟨φ, -, rfl⟩ := hB
  obtain ⟨h0, hh, hv⟩ := fderiv_ballFun_of_extreme hx (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
    (h.mono fun y hy hyB => by simpa using hy hyB)
  exact ⟨-1, by norm_num, isTangency_image_iff.2 ⟨h0, hh, hv⟩⟩

/-! ## Changes of coordinates -/

/-- The function of a marking carried along. -/
theorem ballFun_trans (φ L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) :
    ballFun (φ.trans L) p = ballFun φ (L.symm p) := rfl

/-- Tangencies are kept where a diffeomorphism rests. -/
theorem IsTangency.image_of_eqOn (h : IsTangency B x τ) {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hL : ∀ᶠ y in 𝓝 x, L y = y) : IsTangency (L '' B) x τ := by
  obtain ⟨φ, rfl, hx, hh, hτ⟩ := h
  rw [← image_trans, isTangency_image_iff]
  have he : ballFun (φ.trans L) =ᶠ[𝓝 x] ballFun φ := by
    filter_upwards [hL] with y hy
    have hy' : L.symm y = y := (congrArg L.symm hy).symm.trans (L.symm_apply_apply y)
    rw [ballFun_trans, hy']
  rw [he.fderiv_eq]
  exact ⟨he.eq_of_nhds.trans hx, hh, hτ⟩

/-- A tangency of a ball moved by a diffeomorphism which rests near it. -/
theorem IsTangency.of_image_of_eqOn {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsTangency (L '' B) x τ) (hL : ∀ᶠ y in 𝓝 x, L y = y) : IsTangency B x τ := by
  have := h.image_of_eqOn (L := L.symm) (hL.mono fun y hy => by
    conv_lhs => rw [← hy]
    exact L.symm_apply_apply y)
  rwa [symm_image_image] at this

/-- The sign of a tangency at a point does not depend on the witness. -/
theorem IsTangency.mul_pos {B : Set (ℂ × ℝ)} {x : ℂ × ℝ} {τ τ' : ℝ} (h : IsTangency B x τ)
    (h' : IsTangency B x τ') : 0 < τ * τ' := by
  obtain ⟨φ, rfl, -, -, hτ⟩ := h
  obtain ⟨-, -, hτ'⟩ := isTangency_image_iff.1 h'
  set D := fderiv ℝ (ballFun φ) x (0, 1)
  refine pos_of_mul_pos_left (b := D * D) ?_ (mul_self_nonneg D)
  nlinarith [_root_.mul_pos hτ hτ']

end HandleCalculus.Gamma4

end
