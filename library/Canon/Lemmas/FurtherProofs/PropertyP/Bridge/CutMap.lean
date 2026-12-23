/-
The cylinder over a cut three-manifold inside the cylinder over its double.
-/
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CylinderMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Seam
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Squeeze

/-!
# The cut cylinder in the cylinder over the double

Cut a three-manifold `N` open along a fibre of a map `E` to the circle and press the ends together.
Then it lies on the upper sheet of the double of `N` along two other fibres.  So the cylinder over
the cut manifold lies in the cylinder over the double.  Its three holes, which are at the same time,
become holes at three different times: the time is moved by a function of the height.

## Main results

* `FurtherProofs.PropertyP.IsFold.isSquareTimes_stackHole`: the holes.
* `FurtherProofs.PropertyP.IsFold.exists_sheet`: the cut manifold on the upper sheet.
* `FurtherProofs.PropertyP.IsStack.exists_cutMap`: the map between the cylinders.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- An increasing function with small values which is the identity near `0` and has given values at
two points before and one point after. -/
theorem exists_cutProfile {c r u₀ u₁ u₂ y₀ y₁ y₂ : ℝ} (hc : 0 ≤ c) (hu : u₀ < u₁) (hu₁ : u₁ < -c)
    (hu₂ : c < u₂) (hy₀ : -r < y₀) (hy : y₀ < y₁) (hy₁ : y₁ < -c) (hy₂ : c < y₂) (hy₂' : y₂ < r) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ u, 0 < deriv b u) ∧ (∀ u, |u| ≤ c → b u = u) ∧
      (∀ u, |b u| < r) ∧ b u₀ = y₀ ∧ b u₁ = y₁ ∧ b u₂ = y₂ := by
  obtain ⟨b, hb, hb', hbc, hbr⟩ := exists_squeezeProfile hc (hy₂.trans hy₂')
  have hm := strictMono_of_deriv_pos hb'
  have hbc' : b (-c) = -c ∧ b c = c := ⟨hbc _ (by rw [abs_neg, abs_of_nonneg hc]),
    hbc _ (abs_of_nonneg hc).le⟩
  obtain ⟨θ, hθ, hθ', hθr, hθc, hθy⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
    (a := -r) (b := -c) (p := ![b u₀, b u₁]) (q := ![y₀, y₁])
    (Fin.strictMono_iff_lt_succ.2 (by simpa using hm hu)) (Fin.strictMono_iff_lt_succ.2 (by simpa))
    (Fin.forall_fin_two.2 ⟨neg_lt_of_abs_lt (hbr _), neg_lt_of_abs_lt (hbr _)⟩)
    (Fin.forall_fin_two.2 ⟨hbc'.1 ▸ hm (hu.trans hu₁), hbc'.1 ▸ hm hu₁⟩)
    (Fin.forall_fin_two.2 ⟨hy₀, hy₀.trans hy⟩) (Fin.forall_fin_two.2 ⟨hy.trans hy₁, hy₁⟩)
  obtain ⟨κ, hκ, hκ', hκc, hκr, hκy⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq_of_mem
    (a := c) (b := r) (p := b u₂) (q := y₂) (hbc'.2 ▸ hm hu₂) (lt_of_abs_lt (hbr _)) hy₂ hy₂'
  have hmθ := strictMono_of_deriv_pos hθ'
  have hmκ := strictMono_of_deriv_pos hκ'
  have hd : ∀ {f : ℝ → ℝ} (_ : ContDiff ℝ ∞ f) (x : ℝ), DifferentiableAt ℝ f x := fun hf x =>
    hf.differentiable (by simp) x
  refine ⟨κ ∘ θ ∘ b, hκ.comp (hθ.comp hb), fun u => ?_, fun u hu => ?_, fun u => ?_, ?_, ?_, ?_⟩
  · rw [deriv_comp u (hd hκ _) (hd (hθ.comp hb) u), deriv_comp u (hd hθ _) (hd hb u)]
    exact mul_pos (hκ' _) (mul_pos (hθ' _) (hb' u))
  · show κ (θ (b u)) = u
    rw [hbc u hu, hθc u (neg_le_of_abs_le hu), hκc u (le_of_abs_le hu)]
  · have h1 := hmθ (neg_lt_of_abs_lt (hbr u))
    have h2 := hmθ (lt_of_abs_lt (hbr u))
    rw [hθr _ le_rfl] at h1
    rw [hθc r (by linarith)] at h2
    have h3 := hmκ h1
    have h4 := hmκ h2
    rw [hκc _ (by linarith)] at h3
    rw [hκr r le_rfl] at h4
    exact abs_lt.2 ⟨h3, h4⟩
  · show κ (θ (b u₀)) = y₀
    rw [show θ (b u₀) = y₀ from hθy 0, hκc _ (by linarith)]
  · show κ (θ (b u₁)) = y₁
    rw [show θ (b u₁) = y₁ from hθy 1, hκc _ (by linarith)]
  · show κ (θ (b u₂)) = y₂
    have h1 := hm hu₂
    rw [hθc _ (by linarith [hbc'.2]), hκy]

/-- A smooth function with three prescribed values, the second one on an interval. -/
theorem exists_timeProfile {t₀ t₁ t₂ u₀ u₁ u₁' u₂ : ℝ} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hu : u₀ < u₁) (hu₁ : u₁ ≤ u₁') (hu₂ : u₁' < u₂) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ u, s u ∈ Icc t₀ t₂) ∧ s u₀ = t₀ ∧
      (∀ u ∈ Icc u₁ u₁', s u = t₁) ∧ s u₂ = t₂ := by
  have hc : ∀ {k u v : ℝ}, ContDiff ℝ ∞ fun w => k * SmoothReparam.step u v w :=
    contDiff_const.mul (SmoothReparam.contDiff_step _ _)
  refine ⟨fun u => t₀ + (t₁ - t₀) * SmoothReparam.step u₀ u₁ u +
    (t₂ - t₁) * SmoothReparam.step u₁' u₂ u, (contDiff_const.add hc).add hc,
    fun u => ?_, ?_, fun u hu' => ?_, ?_⟩
  · have h1 := SmoothReparam.step_nonneg u₀ u₁ u
    have h2 := SmoothReparam.step_le_one u₀ u₁ u
    have h3 := SmoothReparam.step_nonneg u₁' u₂ u
    have h4 := SmoothReparam.step_le_one u₁' u₂ u
    constructor <;> dsimp only <;> nlinarith
  · dsimp only
    rw [SmoothReparam.step_of_le hu le_rfl, SmoothReparam.step_of_le hu₂ (hu.le.trans hu₁)]
    ring
  · dsimp only
    rw [SmoothReparam.step_of_ge hu hu'.1, SmoothReparam.step_of_le hu₂ hu'.2]
    ring
  · dsimp only
    rw [SmoothReparam.step_of_ge hu (hu₁.trans hu₂.le), SmoothReparam.step_of_ge hu₂ le_rfl]
    ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b E : N → ℂ} {r : ℝ}

/-- On the upper sheet the angle of a double is an arc sine. -/
theorem IsFold.seam_eq (H : IsFold 3 E r) (τ : ℝ) {y : H.Double} (hy : 0 < H.height y) :
    H.seam τ y = Complex.exp
      ((Real.arcsin (Complex.arg (-E (H.proj y)) / r) - τ : ℝ) * Complex.I) := by
  have hr := H.mem_Ioo.1
  obtain ⟨h1, h2⟩ := abs_le.1 (H.abs_arg_le y)
  have h3 : H.angle y =
      Complex.exp (Real.arcsin (Complex.arg (-E (H.proj y)) / r) * Complex.I) := by
    refine Complex.ext ?_ ?_
    · have h3 : 1 - (Complex.arg (-E (H.proj y)) / r) ^ 2 = (H.height y / r) ^ 2 := by
        rw [div_pow, div_pow, H.height_sq, sub_div, div_self (pow_ne_zero 2 hr.ne')]
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, h3, Real.sqrt_sq (div_pos hy hr).le]
      rfl
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin ((le_div_iff₀ hr).2 (by linarith))
        ((div_le_one hr).2 h2)]
      rfl
  rw [IsFold.seam, h3, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The holes in the double**: where the angle `θ` of the cut manifold becomes the angle
`π + β (θ - π)` of the upper sheet and the time is moved by `σ`. -/
theorem IsFold.isSquareTimes_stackHole {V : Type*} [TopologicalSpace V] (H : IsFold 3 E r)
    {y : V → N} {θ σ : V → ℝ} {K : V → H.Double} {β : ℝ → ℝ} {G : H.Double → ℂ}
    {δ ε τ₀ τ₁ τ₂ t₀ t₁ t₂ t₃ : ℝ} {U : Set (ℝ × V)} (hδ : 0 < δ) (hδπ : 3 * δ < Real.pi)
    (hε : 0 < ε) (hθ : Continuous θ) (hσ : Continuous σ) (hK : Continuous K)
    (hG : Continuous G) (hG1 : ∀ y, ‖G y‖ = 1)
    (hE : ∀ p, E (y p) = Complex.exp (θ p * Complex.I))
    (hθδ : ∀ p, θ p ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ)) (hK0 : ∀ p, 0 < H.height (K p))
    (hβ : StrictMono β) (hβc : Continuous β) (hβr : ∀ u, |β u| < r)
    (hKβ : ∀ p, Complex.arg (-E (H.proj (K p))) = β (θ p - Real.pi))
    (hτ₀ : τ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hτ₁ : τ₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hτ₂ : τ₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ₀ : β (-(2 * δ) - Real.pi) = r * Real.sin τ₀) (hβ₁ : β (-Real.pi) = r * Real.sin τ₁)
    (hβ₂ : β (Real.pi - 2 * δ) = r * Real.sin τ₂) (hσ₀ : ∀ p, θ p = -(2 * δ) → σ p = t₀)
    (hσ₁ : ∀ p, θ p = 0 → σ p = t₁) (hσ₂ : ∀ p, θ p = 2 * Real.pi - 2 * δ → σ p = t₂)
    (hU : ∀ p ∈ U, ε * p.1 + σ p.2 < t₃ ∧ stackHole [(0, E), (0, fun y => E y *
      Complex.exp (2 * δ * Complex.I))] (p.1, y p.2) ≠ 0) :
    IsSquareTimes U (fun p => stackHole [(0, E), (0, fun y => E y *
      Complex.exp (2 * δ * Complex.I))] (p.1, y p.2)) fun p =>
        stackHole [(t₀, H.seam τ₀), (t₁, H.seam τ₁), (t₂, H.seam τ₂), (t₃, G)]
          (ε * p.1 + σ p.2, K p.2) := by
  have hr0 := H.mem_Ioo.1
  let α : V → ℝ := fun p => Real.arcsin (β (θ p - Real.pi) / r)
  have hα : ∀ {k τ s u : ℝ} {p : ℝ × V}, τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      β (k - Real.pi) = r * Real.sin τ → (θ p.2 = k → σ p.2 = s) → u = θ p.2 - k →
      0 < u * (α p.2 - τ) ∨ u = 0 ∧ α p.2 - τ = 0 ∧
        (p.1 ≠ 0 → 0 < p.1 * (ε * p.1 + σ p.2 - s)) := by
    rintro k τ s _ p hτ hk hs rfl
    have h2 : τ = Real.arcsin (β (k - Real.pi) / r) := by
      rw [hk, mul_div_cancel_left₀ _ hr0.ne', Real.arcsin_sin hτ.1.le hτ.2.le]
    have h3 : ∀ {u v : ℝ}, u < v → Real.arcsin (β u / r) < Real.arcsin (β v / r) := fun {u v} huv =>
      Real.arcsin_lt_arcsin ((le_div_iff₀ hr0).2 (by linarith [neg_lt_of_abs_lt (hβr u)]))
        (div_lt_div_of_pos_right (hβ huv) hr0) ((div_le_one hr0).2 (lt_of_abs_lt (hβr v)).le)
    rcases lt_trichotomy (θ p.2) k with h4 | h4 | h4
    · left
      have h5 := h3 (sub_lt_sub_right h4 Real.pi)
      rw [← h2] at h5
      exact mul_pos_of_neg_of_neg (sub_neg.2 h4) (sub_neg.2 h5)
    · right
      refine ⟨sub_eq_zero.2 h4, ?_, fun h5 => ?_⟩
      · rw [h2, ← h4]
        exact sub_self _
      · rw [hs h4, add_sub_cancel_right, mul_left_comm]
        exact mul_pos hε (mul_self_pos.2 h5)
    · left
      have h5 := h3 (sub_lt_sub_right h4 Real.pi)
      rw [← h2] at h5
      exact mul_pos (sub_pos.2 h4) (sub_pos.2 h5)
  have hseam : ∀ (τ : ℝ) (p : V), H.seam τ (K p) = Complex.exp ((α p - τ : ℝ) * Complex.I) :=
    fun τ p => by rw [H.seam_eq τ (hK0 p), hKβ]
  have hL : ∀ p : ℝ × V, stackHole [(0, E), (0, fun y => E y * Complex.exp (2 * δ * Complex.I))]
      (p.1, y p.2) = ((1 - p.1) - (1 + p.1) * Complex.exp (θ p.2 * Complex.I)) *
        ((1 - p.1) - (1 + p.1) * Complex.exp ((θ p.2 + 2 * δ : ℝ) * Complex.I)) := fun p => by
    have h1 : Complex.exp ((θ p.2 + 2 * δ : ℝ) * Complex.I) =
        Complex.exp (θ p.2 * Complex.I) * Complex.exp (2 * δ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    simp [stackHole, hE]
  have hατ : ∀ (p : V) {τ : ℝ}, τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      |α p - τ| < 2 * Real.pi := fun p τ hτ => abs_lt.2
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin (β (θ p - Real.pi) / r), hτ.2, Real.pi_pos],
      by linarith [Real.arcsin_le_pi_div_two (β (θ p - Real.pi) / r), hτ.1, Real.pi_pos]⟩
  obtain ⟨q, hq, h⟩ := isSquareTimes_cutHoles (U := U) (t := fun p => p.1)
    (x := fun p => θ p.2) (T := fun p => ε * p.1 + σ p.2) (α := fun p => α p.2)
    (z := fun p => G (K p.2)) (τ₀ := τ₀) (τ₁ := τ₁) (τ₂ := τ₂) (t₀ := t₀) (t₁ := t₁) (t₂ := t₂)
    (t₃ := t₃) hδ hδπ continuous_fst.continuousOn (hθ.comp continuous_snd).continuousOn
    ((continuous_const.mul continuous_fst).add (hσ.comp continuous_snd)).continuousOn
    ((Real.continuous_arcsin.comp ((hβc.comp (hθ.sub continuous_const)).div_const r)).comp
      continuous_snd).continuousOn (hG.comp (hK.comp continuous_snd)).continuousOn
    (fun p _ => hG1 _) (fun p hp => (hU p hp).1) (fun p _ => hθδ p.2)
    (fun p hp h1 => by
      have h2 := (hU p hp).2
      rw [hL, h1] at h2
      refine ⟨fun h3 => h2 ?_, fun h3 => h2 ?_, fun h3 => h2 ?_⟩
      · simp [h3]
      · simp [h3]
      · simp [h3])
    (fun p _ => hα hτ₀ hβ₀ (hσ₀ p.2) (by ring))
    (fun p _ => hα hτ₁ (by rwa [zero_sub]) (hσ₁ p.2) (by ring))
    (fun p _ => hα hτ₂ ((congrArg β (by ring)).trans hβ₂) (hσ₂ p.2) (by ring))
    fun p _ => ⟨hατ p.2 hτ₀, hατ p.2 hτ₁, hατ p.2 hτ₂⟩
  refine ⟨q, hq, fun p hp => ⟨(h p hp).1, ?_⟩⟩
  refine Eq.trans ?_ ((h p hp).2.trans (congrArg (q p ^ 2 * ·) (hL p).symm))
  simp [stackHole, hseam]

variable [IsManifold (𝓡 3) ∞ N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

/-- **The cut manifold on the upper sheet of the double.**  The isotopy `ψ` presses it together. -/
theorem IsFold.exists_sheet {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [Nonempty S] {J : S × ℝ → N} {ρ : ℝ}
    (H : IsFold 3 E r) (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    ∃ F : Fin 3 → (y : H.Double) → TangentSpace (𝓡 3) y,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ ∧
      ∀ {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
        [IsManifold (𝓡 3) ∞ V] {p : V → N} {θ : V → ℝ} {β : ℝ → ℝ} {c : ℝ}
        {f' : Fin 3 → (x : V) → TangentSpace (𝓡 3) x},
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ →
        (∀ x, E (p x) = Complex.exp (θ x * Complex.I)) → (∀ x, |θ x - Real.pi| < Real.pi + ρ) →
        (∀ x x', p x = p x' → θ x = θ x' → x = x') → ContDiff ℝ ∞ β → (∀ u, 0 < deriv β u) →
        Real.pi - ρ < c → (∀ u, |u| ≤ c → β u = u) → (∀ u, |β u| < r) →
        IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ →
        (∀ i x, mfderiv (𝓡 3) (𝓡 3) p x (f' i x) = f i (p x)) →
        ∃ (ψ : ℝ × V → N) (K : V → H.Double), ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ ψ ∧
          ContMDiff (𝓡 3) (𝓡 3) ∞ K ∧ Function.Injective K ∧ CarriesFrame K f' F ∧
          (∀ x, ψ (0, x) = p x) ∧ (∀ x, ψ (1, x) = H.proj (K x)) ∧ (∀ x, 0 < H.height (K x)) ∧
          (∀ x, Complex.arg (-E (H.proj (K x))) = β (θ x - Real.pi)) ∧
          ∀ x, |θ x - Real.pi| ≤ c → H.proj (K x) = p x := by
  obtain ⟨F, hF, hcarry⟩ := H.exists_frame hf
  refine ⟨F, hF, ?_⟩
  intro V _ _ _ p θ β c f' hp hθ hE hθρ hpθ hβ hβ' hc hβc hβr hf' hpf
  obtain ⟨ψ, hψ⟩ := hJ.exists_isSqueeze hρ hp hθ hE hθρ hβ hβ' hc hβc
    fun u => (hβr u).trans (by linarith [hJ.pos, H.mem_Ioo.2])
  have harg : ∀ x, Complex.arg (-E (ψ (1, x))) = β (θ x - Real.pi) := fun x =>
    hψ.arg_neg_apply_one ((hβr _).trans H.mem_Ioo.2)
  have hargr : ∀ x, |Complex.arg (-E (ψ (1, x)))| < r := fun x => by
    rw [harg]
    exact hβr _
  refine ⟨ψ, H.lift hargr, hψ.contMDiff, H.contMDiff_lift hargr (hψ.contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id)), fun x x' h => ?_, hcarry hargr hf' hψ.contMDiff
    hψ.injective_mfderiv fun i x => ?_, hψ.apply_zero, fun x => rfl, H.height_lift_pos hargr, harg,
    fun x hx => hψ.apply_eq 1 (hβc _ hx)⟩
  · have h1 : ψ (1, x) = ψ (1, x') := congrArg H.proj h
    have h2 : β (θ x - Real.pi) = β (θ x' - Real.pi) := by rw [← harg, ← harg, h1]
    have h3 := sub_left_injective ((strictMono_of_deriv_pos hβ').injective h2)
    exact hpθ x x' (hψ.eq_of_eq h1 h3) h3
  · have h1 : (fun x => ψ (0, x)) = p := funext hψ.apply_zero
    have h2 : (f i (ψ (0, x)) : EuclideanSpace ℝ (Fin 3)) = f i (p x) :=
      congrArg (fun y => (f i y : EuclideanSpace ℝ (Fin 3))) (hψ.apply_zero x)
    refine Eq.trans ?_ h2.symm
    rw [h1]
    exact hpf i x

variable [T2Space N] [CompactSpace N]

/-- **The cut cylinder in the cylinder over the double.** -/
theorem IsStack.exists_cutMap {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [Nonempty S] {J : S × ℝ → N} {ρ : ℝ}
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (H : IsFold 3 E r) (H₀ : IsStack a b [(0, E)])
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    ∃ (F : Fin 3 → (y : H.Double) → TangentSpace (𝓡 3) y)
      (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ),
      ∀ {v : N → ℍ[ℝ]} {w : ℝ × H.Double → ℍ[ℝ]},
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ w → (∀ p, w p * w p = -1) →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
        (∀ y, 0 < H.height y → w (0, y) = v (H.proj y)) →
        ∀ {τ₀ τ₁ τ₂ t₀ t₁ t₂ t₃ : ℝ} {G : H.Double → ℂ}
          (H' : IsStack (a ∘ H.proj) (b ∘ H.proj)
            [(t₀, H.seam τ₀), (t₁, H.seam τ₁), (t₂, H.seam τ₂), (t₃, G)]),
          0 < t₀ → t₀ < t₁ → t₁ < t₂ → t₂ < t₃ → -(Real.pi / 2) < τ₀ → τ₀ < τ₁ → τ₁ < 0 → 0 < τ₂ →
          τ₂ < Real.pi / 2 → r * Real.sin τ₁ < -(Real.pi - ρ) → Real.pi - ρ < r * Real.sin τ₂ →
          ∀ {δ : ℝ}, 0 < δ → 3 * δ < ρ →
            ∃ (m : (H₀.cutCylinder hf δ).piece → (H'.cylinder hF).piece) (ε η : ℝ),
              0 < ε ∧ ε < t₁ ∧ 0 < η ∧ η < Real.pi - ρ ∧ Piece.IsPart m ∧
              Piece.CarriesField m
                (fun x => v (CyclicCover.proj ((H₀.cutCylinder hf δ).base x).2))
                (fun x => w (1, ((H'.cylinder hF).base x).2)) ∧
              (∀ x, 0 < ((H'.cylinder hF).base (m x)).1) ∧
              ∀ x, |CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 - Real.pi| < η →
                ((H'.cylinder hF).base (m x)).1 = ε * ((H₀.cutCylinder hf δ).base x).1 + t₁ ∧
                H.proj ((H'.cylinder hF).base (m x)).2 =
                  CyclicCover.proj ((H₀.cutCylinder hf δ).base x).2 ∧
                0 < H.height ((H'.cylinder hF).base (m x)).2 := by
  obtain ⟨F, hF, hsheet⟩ := H.exists_sheet hJ hρ.le hf
  refine ⟨F, hF, ?_⟩
  intro v w hw hw1 hv hv1 hwv τ₀ τ₁ τ₂ t₀ t₁ t₂ t₃ G H' h0 h01 h12 h23 hτ₀ hτ01 hτ1 hτ2 hτ2' hr1 hr2
    δ hδ hδρ
  have hπ := Real.pi_pos
  have hr0 := H.mem_Ioo.1
  have hsin : ∀ {x y : ℝ}, -(Real.pi / 2) ≤ x → x < y → y ≤ Real.pi / 2 →
      r * Real.sin x < r * Real.sin y := fun hx hxy hy =>
    mul_lt_mul_of_pos_left (Real.sin_lt_sin_of_lt_of_le_pi_div_two hx hy hxy) hr0
  -- the change of the angle
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min (lt_neg.1 hr1)
    (lt_min hr2 (show Real.pi - ρ < Real.pi - 2 * δ by linarith)))
  obtain ⟨hc1, hc2, hc3⟩ := (lt_min_iff.1 hc').imp_right lt_min_iff.1
  obtain ⟨β, hβ, hβ', hβc, hβr, hβ0, hβ1, hβ2⟩ := exists_cutProfile (c := c) (r := r)
    (u₀ := -(2 * δ) - Real.pi) (u₁ := -Real.pi) (u₂ := Real.pi - 2 * δ) (by linarith)
    (by linarith) (by linarith) hc3
    (lt_of_eq_of_lt (by simp) (hsin le_rfl hτ₀ (by linarith))) (hsin hτ₀.le hτ01 (by linarith))
    (lt_neg.1 hc1) hc2 (lt_of_lt_of_eq (hsin (by linarith) hτ2' le_rfl) (by simp))
  -- the times
  obtain ⟨s, hs, hs', hs0, hs1, hs2⟩ := exists_timeProfile (u₀ := -(2 * δ)) (u₁ := 0)
    (u₁' := Real.pi + (Real.pi - ρ)) (u₂ := 2 * Real.pi - 2 * δ) h01.le h12.le (by linarith)
    (by linarith) (by linarith)
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min h0 (sub_pos.2 h23))
  obtain ⟨hε0, hε3⟩ := lt_min_iff.1 hε'
  have hT : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ u, 0 < ε * t + s u ∧ ε * t + s u < t₃ := fun t ht u =>
    ⟨by linarith [mul_lt_mul_of_pos_left ht.1 hε, (hs' u).1],
      by linarith [mul_lt_mul_of_pos_left ht.2 hε, (hs' u).2]⟩
  -- the part between two heights
  let V : Opens H₀.Cut := ⟨{p | p.height ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ)},
    isOpen_Ioo.preimage CyclicCover.continuous_height⟩
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  have hV : Nonempty V := ⟨⟨CyclicCover.mk (J (s₀, 0)) 0 (hJ.apply_eq s₀ 0 ⟨by linarith [hJ.pos],
    hJ.pos⟩), show (0 : ℝ) ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) from ⟨by linarith, by linarith⟩⟩⟩
  let θ : V → ℝ := fun p => CyclicCover.height (p : H₀.Cut)
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ :=
    (CyclicCover.contMDiff_height H₀.isCircleMap.contMDiff).comp contMDiff_subtype_val
  have hθV : ∀ p : V, θ p ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) := fun p => p.2
  let f' : Fin 3 → (p : V) → TangentSpace (𝓡 3) p := fun i p =>
    (CyclicCover.liftFrame _ f i (p : H₀.Cut) : EuclideanSpace ℝ (Fin 3))
  have hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ := by
    have h := isLocalFrameOn_opens (S := V) (CyclicCover.isLocalFrameOn_liftFrame hf)
      (a := fun _ _ => 1) (fun _ => contMDiff_const) fun _ _ => one_ne_zero
    simpa only [one_smul] using h
  obtain ⟨ψ, K, hψ, hK, hKi, hKf, hψ0, hψ1, hK0, hKβ, hKc⟩ := hsheet (V := V)
    (p := fun p => CyclicCover.proj (p : H₀.Cut)) (θ := θ) (f' := f')
    (fun p => (isLocalDiffeomorph_subtype_val V p).comp (𝓡 3) N
      (CyclicCover.isLocalDiffeomorph_proj (𝓡 3) ∞ (p : H₀.Cut))) hθ
    (fun p => (CyclicCover.exp_height (p : H₀.Cut)).symm)
    (fun p => abs_lt.2 ⟨by linarith [(hθV p).1], by linarith [(hθV p).2]⟩)
    (fun p p' h h' => Subtype.ext (CyclicCover.ext h h')) hβ hβ' hc hβc hβr hf' fun i p => by
      have h1 := mfderiv_comp_apply p ((CyclicCover.contMDiff_proj (I := 𝓡 3) (n := ∞)
        (p : H₀.Cut)).mdifferentiableAt (by simp)) ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞)
          p).mdifferentiableAt (by simp)) (f' i p)
      rw [mfderiv_opens_subtype_val] at h1
      exact h1.trans (CyclicCover.mfderiv_proj_liftFrame (E := H₀.isCircleMap.toCircle) (I := 𝓡 3)
        (e := f) i (p : H₀.Cut))
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p => s (θ p) := hs.contMDiff.comp hθ
  -- the complex structures
  obtain ⟨q, hq, hq1, hq0, hq2⟩ := exists_fieldPath_trans (I := 𝓡 3) (q₁ := fun p => v (ψ p))
    (q₂ := fun p => w (p.1, K p.2)) (hv.comp hψ)
    (hw.comp (contMDiff_fst.prodMk (hK.comp contMDiff_snd))) (fun p => hv1 _) (fun p => hw1 _)
    fun p => (congrArg v (hψ1 p)).trans (hwv _ (hK0 p)).symm
  have hq' : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × (ℝ × V) => q (p.1, p.2.2) :=
    hq.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  let g : ℝ × V → ℝ × H.Double := fun p => (ε * p.1 + s (θ p.2), K p.2)
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ g :=
    ((contMDiff_const.mul contMDiff_fst).add (hσ.comp contMDiff_snd)).prodMk
      (hK.comp contMDiff_snd)
  have hgi : Function.Injective g := fun p p' h => by
    have h1 : p.2 = p'.2 := hKi (congrArg Prod.snd h)
    have h2 : ε * p.1 + s (θ p.2) = ε * p'.1 + s (θ p'.2) := congrArg Prod.fst h
    rw [h1] at h2
    exact Prod.ext (mul_left_cancel₀ hε.ne' (add_right_cancel h2)) h1
  have hG := H'.hole (t₃, G) (by simp)
  have hgl : ∀ i, IsSquareTimes {p : ℝ × V | (p.1, (p.2 : H₀.Cut)) ∈ (H₀.cutCylinder hf δ).part}
      (fun p => (H₀.cutCylinder hf δ).label i (p.1, (p.2 : H₀.Cut)))
      fun p => (H'.cylinder hF).label i (g p) := by
    have h1 : ∀ {d : N → ℂ} (U : Set (ℝ × V)), IsCircleMap d →
        IsSquareTimes U (fun p => d (CyclicCover.proj (p.2 : H₀.Cut)))
          fun p => d (H.proj (K p.2)) := fun {d} U hd => by
      have h2 := IsSquareTimes.of_homotopy (U := U) (K := fun q => d (ψ (q.1, q.2.2)))
        (hd.contMDiff.continuous.comp (hψ.continuous.comp (by fun_prop))).continuousOn
        fun t _ p _ h => by simpa [h] using hd.norm_eq_one (ψ (t, p.2))
      simp only [hψ0, hψ1] at h2
      exact h2
    refine Fin.forall_fin_two.2 ⟨?_, h1 _ H₀.right⟩
    show IsSquareTimes _ (fun p : ℝ × V => a (CyclicCover.proj (p.2 : H₀.Cut)) * stackHole _
      (p.1, CyclicCover.proj (p.2 : H₀.Cut))) fun p => a (H.proj (K p.2)) * stackHole _
        (ε * p.1 + s (θ p.2), K p.2)
    have h2 := H.isSquareTimes_stackHole (y := fun p : V => CyclicCover.proj (p : H₀.Cut)) (θ := θ)
      (σ := fun p => s (θ p)) (K := K) (β := β) (G := G) (δ := δ) (ε := ε)
      (U := {p : ℝ × V | (p.1, (p.2 : H₀.Cut)) ∈ (H₀.cutCylinder hf δ).part}) hδ (by linarith) hε
      hθ.continuous hσ.continuous hK.continuous hG.2.contMDiff.continuous hG.2.norm_eq_one
      (fun p => (CyclicCover.exp_height (p : H₀.Cut)).symm) hθV hK0 (strictMono_of_deriv_pos hβ')
      hβ.continuous hβr hKβ ⟨hτ₀, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, hτ2'⟩
      hβ0 hβ1 hβ2 (fun p h => (congrArg s h).trans hs0) (fun p h => hs1 _ ⟨h.ge, by linarith⟩)
      (fun p h => (congrArg s h).trans hs2) fun p hp => ⟨(hT p.1 hp.1.1 _).2, fun h => hp.2 h⟩
    exact (h1 _ H₀.left).mul h2
  obtain ⟨m, hm, hmf, hmb⟩ := HoledCylinder.exists_map (C := H₀.cutCylinder hf δ)
    (C' := H'.cylinder hF) (V := V) hV (fun p hp => hp.1.2) (G := g) hg (fun p hp =>
      ⟨⟨neg_one_lt_zero.trans (hT p.1 hp.1.1 _).1, (hT p.1 hp.1.1 _).2.trans hG.1.2⟩, trivial⟩)
    hgi.injOn hgl (hKf.cylinder hK hf' hε hσ) (q := fun p => q (p.1, p.2.2)) hq' (fun p => hq1 _)
    (s := fun p => v (CyclicCover.proj p.2)) (s' := fun p => w (1, p.2))
    (fun p => (hq0 p.2).trans (congrArg v (hψ0 p.2))) fun p => hq2 p.2
  have hmb' : ∀ x, ∃ p : V, ((H₀.cutCylinder hf δ).base x).2 = (p : H₀.Cut) ∧
      ((H₀.cutCylinder hf δ).base x).1 ∈ Ioo (-1) 1 ∧
      (H'.cylinder hF).base (m x) = g (((H₀.cutCylinder hf δ).base x).1, p) := fun x =>
    ⟨⟨_, (HoledCylinder.base_mem x).1.2⟩, rfl, (HoledCylinder.base_mem x).1.1, hmb x _ rfl⟩
  refine ⟨m, ε, (Real.pi - ρ) / 2, hε, hε0.trans h01, by linarith, by linarith, hm, hmf,
    fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨p, -, h1, h2⟩ := hmb' x
    rw [h2]
    exact (hT _ h1 _).1
  · obtain ⟨p, h1, -, h2⟩ := hmb' x
    have h3 : |θ p - Real.pi| < (Real.pi - ρ) / 2 := lt_of_eq_of_lt
      (congrArg (fun y : H₀.Cut => |y.height - Real.pi|) h1.symm) hx
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    rw [h2]
    exact ⟨congrArg (_ + ·) (hs1 _ ⟨by linarith, by linarith⟩), (hKc p (by linarith)).trans
      (congrArg CyclicCover.proj h1.symm), hK0 p⟩

end FurtherProofs.PropertyP
