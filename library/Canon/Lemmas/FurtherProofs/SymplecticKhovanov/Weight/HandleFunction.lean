/-
A Morse function on a handle.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossShape
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossSpace
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HandleHessian

/-!
# Morse functions on handles

From a Morse function `f` on a submanifold `V` we get one on the handle over `V`, namely
`f + 2 s ^ 2 - χ t`, where `χ` is a function of `s` that is small and vanishes off a neighbourhood
of `0`. Its critical points lie over those of `f`, at the poles of the spheres.

## Main results

* `SymplecticKhovanov.IsMorseOn.exists_crossSpace`: the Morse function and the indices.
-/

open Set Filter Function Module Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

section Cross

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : F → EuclideanSpace ℝ (Fin 3)}
  {f : F → ℝ} {σ : ℝ} {V P : Set F} {i : F → ℕ}

/-- The derivative of the function on the handle. -/
theorem fderiv_handleFunction (hf : ContDiff ℝ ∞ f) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (x w : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :
    fderiv ℝ (fun y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ =>
      f y.1 + 2 * y.2.2.1 ^ 2 - χ y.2.2.1 * y.2.2.2) x w =
      fderiv ℝ f x.1 w.1 + (4 * x.2.2.1 - deriv χ x.2.2.1 * x.2.2.2) * w.2.2.1 -
        χ x.2.2.1 * w.2.2.2 := by
  have h1 : HasFDerivAt (fun y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => f y.1)
      ((fderiv ℝ f x.1).comp (.fst ℝ _ _)) x :=
    (hf.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd.fst
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd.snd
  have h4 : HasFDerivAt (fun y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => χ y.2.2.1) _ x :=
    (hχ.differentiable (by simp) x.2.2.1).hasDerivAt.comp_hasFDerivAt x h2
  refine (DFunLike.congr_fun ((h1.add ((h2.pow 2).const_mul 2)).sub (h4.mul h3)).fderiv w).trans ?_
  simp
  ring

variable {cap rise : ℝ → ℝ} {m : ℕ} [FiniteDimensional ℝ F]

/-- The tangent vectors of the handle at the poles of the spheres. -/
theorem mem_span_tangentConeAt_crossSpace_iff (h : IsCross cap rise)
    (hV : HigherBord.IsSubmanifold m V)
    (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) {p : F} {s t : ℝ} (hσ : σ ^ 2 = 1)
    (hx : (p, σ • ν p, s, t) ∈ crossSpace cap rise ν V) (w : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :
    w ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) (p, σ • ν p, s, t)) ↔
      w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V p) ∧ ⟪ν p, w.2.1 - σ • fderiv ℝ ν p w.1⟫_ℝ = 0 ∧
        2 * t * w.2.2.2 = deriv rise s * w.2.2.1 := by
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  rw [(isSubmanifold_crossSpace h hV hν hν1).2 _ hx w]
  refine and_congr_right fun h1 => ?_
  have h2 : ⟪ν p, fderiv ℝ ν p w.1⟫_ℝ = 0 := inner_fderiv_eq_zero hν hν1 hx.1 _ h1
  have h5 : ⟪fderiv ℝ ν p w.1, σ • ν p⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, h2, mul_zero]
  have h3 : ⟪ν p, w.2.1 - σ • fderiv ℝ ν p w.1⟫_ℝ = ⟪ν p, w.2.1⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, h2, mul_zero, sub_zero]
  rw [h3]
  change ⟪σ • ν p, w.2.1⟫_ℝ = 0 ∧ 2 * t * w.2.2.2 = deriv cap _ * (⟪fderiv ℝ ν p w.1, σ • ν p⟫_ℝ +
    ⟪ν p, w.2.1⟫_ℝ) + deriv rise s * w.2.2.1 ↔ _
  rw [real_inner_smul_left, mul_eq_zero, or_iff_right hσ0, h5, zero_add]
  exact and_congr_right fun h4 => by rw [h4, mul_zero, zero_add]

/-- The height of a point of the sphere over a unit vector, from its distance from a pole. -/
theorem inner_eq_of_norm_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a v : H}
    (ha : ‖a‖ = 1) (hv : ‖v‖ = 1) (hσ : σ ^ 2 = 1) : ⟪a, v⟫_ℝ = σ * (1 - ‖v - σ • a‖ ^ 2 / 2) := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, ha, hv, Real.norm_eq_abs, mul_one, sq_abs,
    hσ, real_inner_comm]
  linear_combination (-⟪v, a⟫_ℝ) * hσ

/-- The critical points at the upper poles of the spheres. -/
theorem IsMorseOn.exists_model_pole (hf : IsMorseOn V f P i) (h : IsCross cap rise)
    (hrise : ∀ᶠ s in 𝓝 0, rise s = 0) (hV : HigherBord.IsSubmanifold m V) (hν : ContDiff ℝ ∞ ν)
    (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) {χ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hχ : ∀ᶠ s in 𝓝 0, χ s = ε) {p : F}
    (hp : p ∈ P) {t : ℝ} (ht : t ^ 2 + 1 = cap 1) :
    ∃ g : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ᶠ y in 𝓝 (p, ν p, 0, t), y ∈ crossSpace cap rise ν V →
        g y = f y.1 + 2 * y.2.2.1 ^ 2 - χ y.2.2.1 * y.2.2.2) ∧
      fderiv ℝ g (p, ν p, 0, t) = 0 ∧ HasIndex (fun v => fderiv ℝ (fderiv ℝ g) (p, ν p, 0, t) v v)
        (Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) (p, ν p, 0, t)))
        (i p + if 0 < t then 0 else 2) := by
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0] at ht
    linarith [h.two_le_cap_one]
  have hpV := hf.subset hp
  let α : ℝ → ℝ := fun s => 2 * s ^ 2
  let β : ℝ → ℝ := fun r => ε / (2 * t) * (r - t) ^ 2
  let κ : ℝ → ℝ := fun r => -(ε / (2 * t)) * (cap (1 - r / 2) - 1) - ε * t / 2
  have hα : ContDiff ℝ ∞ α := by fun_prop
  have hβ : ContDiff ℝ ∞ β := by fun_prop
  have hκ : ContDiff ℝ ∞ κ := (contDiff_const.mul ((h.contDiff_cap.comp (contDiff_const.sub
    (contDiff_id.div_const 2))).sub contDiff_const)).sub contDiff_const
  have hx : (p, (1 : ℝ) • ν p, (0 : ℝ), t) ∈ crossSpace cap rise ν V := by
    refine ⟨hpV, by simpa using hν1 p hpV, ?_⟩
    change t ^ 2 + 1 = cap ⟪ν p, (1 : ℝ) • ν p⟫_ℝ + rise 0
    rw [one_smul, real_inner_self_eq_norm_sq, hν1 p hpV, one_pow, h.rise_zero, add_zero, ht]
  have dα : deriv α = fun s => 4 * s := funext fun s => by
    refine (((hasDerivAt_id s).pow 2).const_mul 2).deriv.trans ?_
    simp
    ring
  have dβ : deriv β = fun r => ε / t * (r - t) := funext fun r => by
    refine ((((hasDerivAt_id r).sub_const t).pow 2).const_mul (ε / (2 * t))).deriv.trans ?_
    simp
    field_simp
  have dκ : deriv κ 0 = ε / (4 * t) * deriv cap 1 := by
    have h1 : HasDerivAt (fun r : ℝ => 1 - r / 2) (-(1 / 2)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub 1
    have h2 : HasDerivAt cap (deriv cap 1) (1 - 0 / 2) := by
      rw [zero_div, sub_zero]
      exact (h.contDiff_cap.differentiable (by simp) 1).hasDerivAt
    refine ((((h2.comp (0 : ℝ) h1).sub_const 1).const_mul (-(ε / (2 * t)))).sub_const
      (ε * t / 2)).deriv.trans ?_
    field_simp
    ring
  have hc := h.deriv_cap_pos 1 ⟨by norm_num, le_rfl⟩
  have hκ0 : deriv κ 0 ≠ 0 := by
    rw [dκ]
    positivity
  have hr0 : deriv rise 0 = 0 := by
    have h1 : rise =ᶠ[𝓝 0] fun _ => 0 := hrise
    rw [h1.deriv_eq, deriv_const]
  have hif : (if 0 < deriv κ 0 then 0 else 2) = if 0 < t then 0 else 2 := by
    refine if_congr ?_ rfl rfl
    rw [dκ, mul_pos_iff_of_pos_right hc, div_pos_iff_of_pos_left hε,
      mul_pos_iff_of_pos_left four_pos]
  have h1 := hasIndex_crossModel (σ := 1) (s := 0) (t := t) (T' := Submodule.span ℝ
    (tangentConeAt ℝ (crossSpace cap rise ν V) (p, (1 : ℝ) • ν p, 0, t))) (e₁ := 1) (e₂ := 0)
    hf.contDiff hν hα hβ hκ (hf.fderiv_eq_zero p hp) (by simp [dα]) (by simp [dβ]) hκ0 (hν1 p hpV)
    (hf.hasIndex p hp) (by simp [dα]) fun w => by
      rw [mem_span_tangentConeAt_crossSpace_iff h hV hν hν1 (one_pow 2) hx, hr0, zero_mul]
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h1 => ⟨w.2.2.1, ?_⟩, ?_⟩
      · exact Prod.ext (mul_one _).symm (by simpa [ht0] using h1)
      · rintro ⟨r, hr⟩
        simp [hr]
  have h2 := (fderiv_fderiv_crossModel (σ := 1) hf.contDiff hν hα hβ hκ (s := 0) (t := t)
    (hf.fderiv_eq_zero p hp) (by simp [dα]) (by simp [dβ])).1
  rw [one_smul] at h1 h2
  rw [hif] at h1
  refine ⟨crossModel f ν 1 α β κ, contDiff_crossModel hf.contDiff hν hα hβ hκ, ?_, h2, h1⟩
  · have h3 : ∀ᶠ y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ in 𝓝 (p, ν p, 0, t),
        rise y.2.2.1 = 0 ∧ χ y.2.2.1 = ε := by
      have h4 : Tendsto (fun y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => y.2.2.1)
          (𝓝 (p, ν p, 0, t)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ rfl
      exact h4.eventually (hrise.and hχ)
    filter_upwards [h3] with y hy hyM
    have h4 := inner_eq_of_norm_eq_one (hν1 _ hyM.1) hyM.2.1 (σ := 1) (one_pow 2)
    have h5 := hyM.2.2
    rw [h4, hy.1, one_mul, add_zero] at h5
    rw [hy.2]
    change f y.1 +
      (-(ε / (2 * t)) * (cap (1 - ‖y.2.1 - (1 : ℝ) • ν y.1‖ ^ 2 / 2) - 1) - ε * t / 2) +
      2 * y.2.2.1 ^ 2 + ε / (2 * t) * (y.2.2.2 - t) ^ 2 = _
    rw [← h5]
    field_simp
    ring

/-- The critical points at the lower poles of the spheres. -/
theorem IsMorseOn.exists_model_side (hf : IsMorseOn V f P i) (h : IsCross cap rise)
    (hV : HigherBord.IsSubmanifold m V) (hν : ContDiff ℝ ∞ ν)
    (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) {χ : ℝ → ℝ} {s : ℝ} (hs : rise s = 1)
    (hχ : ∀ᶠ r in 𝓝 s, χ r = 0) {p : F} (hp : p ∈ P) :
    ∃ g : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ᶠ y in 𝓝 (p, -ν p, s, 0), y ∈ crossSpace cap rise ν V →
        g y = f y.1 + 2 * y.2.2.1 ^ 2 - χ y.2.2.1 * y.2.2.2) ∧
      fderiv ℝ g (p, -ν p, s, 0) = 0 ∧ HasIndex (fun v => fderiv ℝ (fderiv ℝ g) (p, -ν p, s, 0) v v)
        (Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) (p, -ν p, s, 0)))
        (i p + 2) := by
  have hpV := hf.subset hp
  have hd0 : deriv rise s ≠ 0 := h.deriv_rise_ne_zero s (by rw [hs]; exact one_ne_zero)
  set c := 4 * s / deriv rise s with hc
  have hc0 : 0 < c := by
    rcases lt_trichotomy s 0 with h1 | h1 | h1
    · have h2 : deriv rise s = -deriv rise (-s) := by
        rw [← deriv_comp_neg]
        exact congrArg (deriv · s) (funext fun r => (h.rise_neg r).symm)
      refine div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne ?_ hd0)
      rw [h2]
      exact neg_nonpos.2 (h.deriv_rise_nonneg _ (by linarith))
    · rw [h1, h.rise_zero] at hs
      exact absurd hs zero_ne_one
    · exact div_pos (by linarith) ((h.deriv_rise_nonneg s h1.le).lt_of_ne hd0.symm)
  let α : ℝ → ℝ := fun r => 2 * r ^ 2 - c * rise r
  let β : ℝ → ℝ := fun r => c * r ^ 2
  let κ : ℝ → ℝ := fun r => c - c * cap (-1 + r / 2)
  have hα : ContDiff ℝ ∞ α := (contDiff_const.mul (contDiff_id.pow 2)).sub
    (contDiff_const.mul h.contDiff_rise)
  have hβ : ContDiff ℝ ∞ β := by fun_prop
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.sub (contDiff_const.mul
    (h.contDiff_cap.comp (contDiff_const.add (contDiff_id.div_const 2))))
  have hx : (p, (-1 : ℝ) • ν p, s, (0 : ℝ)) ∈ crossSpace cap rise ν V := by
    refine ⟨hpV, by simpa using hν1 p hpV, ?_⟩
    change (0 : ℝ) ^ 2 + 1 = cap ⟪ν p, (-1 : ℝ) • ν p⟫_ℝ + rise s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hν1 p hpV, one_pow, hs, mul_one,
      h.cap_neg_one]
    norm_num
  have dα : deriv α s = 0 := by
    refine ((((hasDerivAt_id s).pow 2).const_mul 2).sub
      ((h.contDiff_rise.differentiable (by simp) s).hasDerivAt.const_mul c)).deriv.trans ?_
    rw [hc, div_mul_cancel₀ _ hd0]
    simp
    ring
  have dβ : deriv β = fun r => 2 * c * r := funext fun r => by
    refine (((hasDerivAt_id r).pow 2).const_mul c).deriv.trans ?_
    simp
    ring
  have dκ : deriv κ 0 = -(c / 2 * deriv cap (-1)) := by
    have h1 : HasDerivAt (fun r : ℝ => -1 + r / 2) (1 / 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add (-1)
    have h2 : HasDerivAt cap (deriv cap (-1)) (-1 + 0 / 2) := by
      rw [zero_div, add_zero]
      exact (h.contDiff_cap.differentiable (by simp) (-1)).hasDerivAt
    refine (((h2.comp (0 : ℝ) h1).const_mul c).const_sub c).deriv.trans ?_
    ring
  have hκ0 : deriv κ 0 < 0 := by
    have := h.deriv_cap_pos (-1) ⟨le_rfl, by norm_num⟩
    rw [dκ]
    exact neg_neg_of_pos (by positivity)
  have h1 := hasIndex_crossModel (σ := -1) (s := s) (t := 0) (T' := Submodule.span ℝ
    (tangentConeAt ℝ (crossSpace cap rise ν V) (p, (-1 : ℝ) • ν p, s, 0))) (e₁ := 0) (e₂ := 1)
    hf.contDiff hν hα hβ hκ (hf.fderiv_eq_zero p hp) dα (by simp [dβ]) hκ0.ne (hν1 p hpV)
    (hf.hasIndex p hp) (by simpa [dβ] using hc0) fun w => by
      rw [mem_span_tangentConeAt_crossSpace_iff h hV hν hν1 (by norm_num) hx, mul_zero, zero_mul]
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h1 => ⟨w.2.2.2, ?_⟩, ?_⟩
      · exact Prod.ext (by simpa [hd0] using h1.symm) (mul_one _).symm
      · rintro ⟨r, hr⟩
        simp [hr]
  have h2 := (fderiv_fderiv_crossModel (σ := -1) hf.contDiff hν hα hβ hκ (s := s) (t := 0)
    (hf.fderiv_eq_zero p hp) dα (by simp [dβ])).1
  rw [neg_one_smul] at h1 h2
  rw [if_neg hκ0.not_gt] at h1
  refine ⟨crossModel f ν (-1) α β κ, contDiff_crossModel hf.contDiff hν hα hβ hκ, ?_, h2, h1⟩
  have h4 : Tendsto (fun y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => y.2.2.1)
      (𝓝 (p, -ν p, s, 0)) (𝓝 s) := Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [h4.eventually hχ] with y hy hyM
  have h4 := inner_eq_of_norm_eq_one (hν1 _ hyM.1) hyM.2.1 (σ := -1) (by norm_num)
  have h5 := hyM.2.2
  rw [h4, show -1 * (1 - ‖y.2.1 - (-1 : ℝ) • ν y.1‖ ^ 2 / 2) =
    -1 + ‖y.2.1 - (-1 : ℝ) • ν y.1‖ ^ 2 / 2 by ring] at h5
  rw [hy]
  change f y.1 + (c - c * cap (-1 + ‖y.2.1 - (-1 : ℝ) • ν y.1‖ ^ 2 / 2)) +
    (2 * y.2.2.1 ^ 2 - c * rise y.2.2.1) + c * y.2.2.2 ^ 2 = _
  linear_combination c * h5

/-- The critical points on the handle. -/
theorem IsMorseOn.mem_of_handleFunction (hf : IsMorseOn V f P i) (h : IsCross cap rise)
    (hV : HigherBord.IsSubmanifold m V) (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) {χ : ℝ → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hrise : ∀ s, |s| ≤ ρ → rise s = 0) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, χ s = 0 → ρ ≤ |s|) (hχ1 : ∀ s, ρ ≤ |s| → χ s = 0 ∧ deriv χ s = 0)
    (hχ2 : ∀ s t, t ^ 2 + 1 = cap 1 → |deriv χ s * t| ≤ |s|)
    {x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ} (hx : x ∈ crossSpace cap rise ν V)
    (hD : ∀ w ∈ tangentConeAt ℝ (crossSpace cap rise ν V) x,
      fderiv ℝ (fun y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ =>
        f y.1 + 2 * y.2.2.1 ^ 2 - χ y.2.2.1 * y.2.2.2) x w = 0) :
    x.1 ∈ P ∧ (x.2.1 = ν x.1 ∧ x.2.2.1 = 0 ∨ x.2.1 = -ν x.1 ∧ x.2.2.2 = 0) := by
  obtain ⟨p, v, s, t⟩ := x
  obtain ⟨hp, hv, hst⟩ := id hx
  replace hp : p ∈ V := hp
  replace hv : ‖v‖ = 1 := hv
  replace hst : t ^ 2 + 1 = cap ⟪ν p, v⟫_ℝ + rise s := hst
  have hD' : ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) (p, v, s, t)),
      fderiv ℝ f p w.1 + (4 * s - deriv χ s * t) * w.2.2.1 - χ s * w.2.2.2 = 0 := fun w hw => by
    have h1 := Submodule.span_le (p := LinearMap.ker (fderiv ℝ (fun y :
      F × EuclideanSpace ℝ (Fin 3) ×
      ℝ × ℝ => f y.1 + 2 * y.2.2.1 ^ 2 - χ y.2.2.1 * y.2.2.2) (p, v, s, t)).toLinearMap).2 hD hw
    exact (fderiv_handleFunction hf.contDiff hχ (p, v, s, t) w).symm.trans h1
  set u := ⟪ν p, v⟫_ℝ with hu
  have hu1 : |u| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq (by rw [hν1 p hp, hv, one_mul])
  have hu2 : u ^ 2 = 1 := by
    by_contra h1
    have h2 : 0 < 1 - u ^ 2 := sub_pos.2 (lt_of_le_of_ne (by nlinarith [abs_le.1 hu1]) h1)
    have h3 := h.deriv_cap_pos u (abs_le.1 hu1)
    have h4 : ∀ s' t' : ℝ, (4 * s - deriv χ s * t) * s' - χ s * t' = 0 := fun s' t' => by
      have h5 := hD' (0, ((2 * t * t' - deriv rise s * s') / (deriv cap u * (1 - u ^ 2))) •
        (ν p - u • v),
        s', t') ?_
      · simpa using h5
      · rw [(isSubmanifold_crossSpace h hV hν hν1).2 _ hx]
        refine ⟨zero_mem _, ?_, ?_⟩
        · change ⟪v, _ • (ν p - u • v)⟫_ℝ = 0
          rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq,
            hv, real_inner_comm, ← hu]
          ring
        · change 2 * t * t' = deriv cap u * (⟪fderiv ℝ ν p 0, v⟫_ℝ + ⟪ν p, _ • (ν p - u • v)⟫_ℝ) +
            deriv rise s * s'
          rw [map_zero, inner_zero_left, real_inner_smul_right, inner_sub_right,
            real_inner_smul_right,
            real_inner_self_eq_norm_sq, hν1 p hp, ← hu]
          field_simp
          ring
    have h5 : χ s = 0 := by simpa using h4 0 1
    have h6 := hχ0 s h5
    have h7 : s = 0 := by simpa [(hχ1 s h6).2] using h4 1 0
    rw [h7, abs_zero] at h6
    exact h6.not_gt hρ
  have hvu : v = u • ν p := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul,
      real_inner_smul_right, real_inner_comm, ← hu, hv, hν1 p hp, Real.norm_eq_abs, mul_one, sq_abs]
    linear_combination -hu2
  clear_value u
  subst hvu
  have hT := mem_span_tangentConeAt_crossSpace_iff h hV hν hν1 hu2 hx
  have hr := h.isEvenProfile
  -- the base point
  have hpP : p ∈ P := hf.mem_of_forall p hp fun w hw => by
    have h1 := hD' (w, u • fderiv ℝ ν p w, 0, 0)
      ((hT _).2 ⟨Submodule.subset_span hw, by simp, by simp⟩)
    simpa using h1
  refine ⟨hpP, ?_⟩
  -- the point of the plane
  have h1 : (4 * s - deriv χ s * t) * (2 * t) - χ s * deriv rise s = 0 := by
    have h2 := hD' (0, 0, 2 * t, deriv rise s) ((hT _).2 ⟨zero_mem _, by simp, by simp [mul_comm]⟩)
    rwa [map_zero, zero_add] at h2
  rcases eq_or_eq_neg_of_sq_eq_sq u 1 (by rw [hu2, one_pow]) with rfl | rfl
  · refine Or.inl ⟨one_smul _ _, ?_⟩
    have ht : t ≠ 0 := fun h2 => by
      rw [h2] at hst
      linarith [h.two_le_cap_one, hr.nonneg s]
    rcases lt_or_ge |s| ρ with h2 | h2
    · have h3 : deriv rise s = 0 := by
        have h4 : rise =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [continuous_abs.continuousAt.eventually_lt_const h2] with r hr
          exact hrise r hr.le
        rw [h4.deriv_eq, deriv_const]
      rw [hrise s h2.le, add_zero] at hst
      rw [h3, mul_zero, sub_zero] at h1
      have h5 := (mul_eq_zero.1 h1).resolve_right (mul_ne_zero two_ne_zero ht)
      have h6 := hχ2 s t hst
      rw [← sub_eq_zero.1 h5, abs_mul, abs_of_pos four_pos] at h6
      exact abs_nonpos_iff.1 (by linarith)
    · rw [(hχ1 s h2).1, (hχ1 s h2).2] at h1
      have h3 : s * t = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right ht
  · refine Or.inr ⟨neg_one_smul _ _, ?_⟩
    rw [h.cap_neg_one, zero_add] at hst
    have h2 : ρ < |s| := by
      by_contra! h2
      rw [hrise s h2] at hst
      nlinarith [sq_nonneg t]
    rw [(hχ1 s h2.le).1, (hχ1 s h2.le).2] at h1
    have h3 : s * t = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left fun h4 => by
      rw [h4, abs_zero] at h2
      exact h2.not_gt hρ

/-- **A Morse function on the handle.** Over every critical point there is one of the same index,
and three of an index that is larger by two. -/
theorem IsMorseOn.exists_crossSpace (hf : IsMorseOn V f P i) (h : IsCross cap rise) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hrise : ∀ s, |s| ≤ ρ → rise s = 0) (hV : HigherBord.IsSubmanifold m V) (hν : ContDiff ℝ ∞ ν)
    (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) :
    ∃ (χ : ℝ → ℝ) (g : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℝ)
      (P' : Set (F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ))
      (i' : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℕ), (∀ s, ρ ≤ |s| → χ s = 0) ∧
      IsMorseOn (crossSpace cap rise ν V) g P' i' ∧
      (∀ x ∈ P', x.1 ∈ P ∧ (i' x = i x.1 ∨ i' x = i x.1 + 2)) ∧
      (∀ p ∈ P, ∃! x, x ∈ P' ∧ x.1 = p ∧ i' x = i p) ∧
      (∀ x ∈ crossSpace cap rise ν V, g x = f x.1 + 2 * x.2.2.1 ^ 2 - χ x.2.2.1 * x.2.2.2) ∧
      ∃ K, IsCompact K ∧ ∀ x ∉ K, g =ᶠ[𝓝 x] fun x => f x.1 + 2 * x.2.2.1 ^ 2 -
        χ x.2.2.1 * x.2.2.2 := by
  have hr := h.isEvenProfile
  -- the cutoff
  obtain ⟨χ, ε, hε, hχ, hχε, hχ0, hχ1, hχ2⟩ : ∃ (χ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ χ ∧
      (∀ᶠ s in 𝓝 0, χ s = ε) ∧ (∀ s, χ s = 0 → ρ ≤ |s|) ∧ (∀ s, ρ ≤ |s| → χ s = 0 ∧ deriv χ s = 0) ∧
        ∀ s t, t ^ 2 + 1 = cap 1 → |deriv χ s * t| ≤ |s| := by
    let b : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
    have hb : ContDiff ℝ ∞ b := b.contDiff
    obtain ⟨C, hC⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
      (contDiff_infty_iff_deriv.1 hb).2.continuous
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    set ε := ρ / (2 * (C * √(cap 1 - 1) + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hd : ∀ s, deriv (fun s => ε * b s) s = ε * deriv b s := fun s =>
      ((hb.differentiable (by simp) s).hasDerivAt.const_mul ε).deriv
    refine ⟨fun s => ε * b s, ε, hε0, contDiff_const.mul hb, ?_, fun s hs => ?_, fun s hs => ?_,
      fun s t ht => ?_⟩
    · filter_upwards [b.eventuallyEq_one] with s hs
      rw [hs, Pi.one_apply, mul_one]
    · have h1 : s ∉ support b := notMem_support.2 ((mul_eq_zero.1 hs).resolve_left hε0.ne')
      rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] at h1
      exact h1
    · have h1 : b s = 0 := b.zero_of_le_dist (by rwa [dist_zero_right])
      have h2 : IsLocalMin b s := Eventually.of_forall fun r => h1.trans_le b.nonneg
      rw [hd, h2.deriv_eq_zero, mul_zero]
      exact ⟨by simp only [h1, mul_zero], rfl⟩
    · rw [hd]
      have h1 : |t| = √(cap 1 - 1) := by rw [← ht, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
      rcases lt_or_ge |s| (ρ / 2) with h2 | h2
      · have h3 : b =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [continuous_abs.continuousAt.eventually_lt_const h2] with r hr
          exact b.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hr.le)
        rw [h3.deriv_eq, deriv_const, mul_zero, zero_mul, abs_zero]
        exact abs_nonneg s
      · refine le_trans ?_ h2
        rw [abs_mul, abs_mul, abs_of_pos hε0, h1]
        have h3 := mul_le_mul_of_nonneg_right (hC s) (Real.sqrt_nonneg (cap 1 - 1))
        rw [Real.norm_eq_abs] at h3
        rw [mul_assoc, hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
  -- the points of the plane
  have hr1 : ∀ s s', rise s = 1 → rise s' = 1 → |s| ≤ |s'| := fun s s' hs hs' => by
    have h1 : ∀ r, rise |r| = rise r := fun r => by simpa using (hr.mul_eq 1 r).symm
    by_contra! h2
    have h3 := hr.lt _ _ (abs_nonneg s') h2 (by rw [h1, hs']; exact one_pos)
    rw [h1, h1, hs, hs'] at h3
    exact h3.false
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, ∀ s, rise s = 1 → s = s₁ ∨ s = -s₁ := by
    by_cases h1 : ∃ s, rise s = 1
    · obtain ⟨s₁, h1⟩ := h1
      exact ⟨s₁, fun s hs => abs_eq_abs.1 (le_antisymm (hr1 s s₁ hs h1) (hr1 s₁ s h1 hs))⟩
    · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ h1⟩
  set T := √(cap 1 - 1) with hT
  have hT1 : 0 < T ∧ T ^ 2 + 1 = cap 1 := by
    have h1 := h.two_le_cap_one
    rw [hT, Real.sq_sqrt (by linarith)]
    exact ⟨Real.sqrt_pos.2 (by linarith), by ring⟩
  let P' : Set (F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) := {x |
    x ∈ crossSpace cap rise ν V ∧ x.1 ∈ P ∧
    (x.2.1 = ν x.1 ∧ x.2.2.1 = 0 ∨ x.2.1 = -ν x.1 ∧ x.2.2.2 = 0)}
  let i' : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℕ := fun x => i x.1 + if 0 < x.2.2.2 then 0 else 2
  have hν2 : ∀ p ∈ P, ⟪ν p, ν p⟫_ℝ = 1 := fun p hp => by
    rw [real_inner_self_eq_norm_sq, hν1 p (hf.subset hp), one_pow]
  have hP1 : ∀ p ∈ P, ∀ t, (p, ν p, 0, t) ∈ crossSpace cap rise ν V → t ^ 2 + 1 = cap 1 := by
    intro p hp t hx
    have h1 : t ^ 2 + 1 = cap ⟪ν p, ν p⟫_ℝ + rise 0 := hx.2.2
    rwa [hν2 p hp, h.rise_zero, add_zero] at h1
  have hP2 : ∀ p ∈ P, ∀ s, (p, -ν p, s, 0) ∈ crossSpace cap rise ν V → rise s = 1 := by
    intro p hp s hx
    have h1 : (0 : ℝ) ^ 2 + 1 = cap ⟪ν p, -ν p⟫_ℝ + rise s := hx.2.2
    rw [inner_neg_right, hν2 p hp, h.cap_neg_one] at h1
    linarith
  have hP3 : ∀ p ∈ P, (p, ν p, 0, T) ∈ crossSpace cap rise ν V := fun p hp => by
    refine ⟨hf.subset hp, hν1 p (hf.subset hp), ?_⟩
    change T ^ 2 + 1 = cap ⟪ν p, ν p⟫_ℝ + rise 0
    rw [hν2 p hp, h.rise_zero, add_zero, hT1.2]
  have hfin : P'.Finite := by
    refine (((hf.finite.image fun p => (p, ν p)).prod ((finite_singleton (0 : ℝ)).prod
      ((finite_singleton (-T)).insert T))).union ((hf.finite.image fun p => (p, -ν p)).prod
        (((finite_singleton (-s₁)).insert s₁).prod (finite_singleton (0 : ℝ))))).image
          (fun z : (F × EuclideanSpace ℝ (Fin 3)) × ℝ × ℝ =>
            (z.1.1, z.1.2, z.2.1, z.2.2)) |>.subset ?_
    rintro ⟨p, v, s, t⟩ ⟨hx, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain rfl : v = ν p := h1
      obtain rfl : s = 0 := h2
      refine ⟨((p, ν p), 0, t), .inl ⟨⟨p, hp, rfl⟩, rfl, ?_⟩, rfl⟩
      exact eq_or_eq_neg_of_sq_eq_sq t T (by linarith [hP1 p hp t hx, hT1.2])
    · obtain rfl : v = -ν p := h1
      obtain rfl : t = 0 := h2
      exact ⟨((p, -ν p), s, 0), .inr ⟨⟨p, hp, rfl⟩, hs₁ s (hP2 p hp s hx), rfl⟩, rfl⟩
  have hsm : ContDiff ℝ ∞ fun x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ =>
      f x.1 + 2 * x.2.2.1 ^ 2 - χ x.2.2.1 * x.2.2.2 :=
    ((hf.contDiff.comp contDiff_fst).add (contDiff_const.mul (contDiff_snd.snd.fst.pow 2))).sub
      ((hχ.comp contDiff_snd.snd.fst).mul contDiff_snd.snd.snd)
  have hloc : ∀ x ∈ P', ∃ g : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ᶠ y in 𝓝 x, y ∈ crossSpace cap rise ν V →
        g y = f y.1 + 2 * y.2.2.1 ^ 2 - χ y.2.2.1 * y.2.2.2) ∧ fderiv ℝ g x = 0 ∧
      HasIndex (fun v => fderiv ℝ (fderiv ℝ g) x v v)
        (Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) x)) (i' x) := by
    rintro ⟨p, v, s, t⟩ ⟨hx, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · replace hp : p ∈ P := hp
      obtain rfl : v = ν p := h1
      obtain rfl : s = 0 := h2
      exact hf.exists_model_pole h (eventually_of_mem (Icc_mem_nhds (neg_neg_iff_pos.2 hρ) hρ)
        fun s hs => hrise s (abs_le.2 hs)) hV hν hν1 hε hχε hp (hP1 p hp t hx)
    · replace hp : p ∈ P := hp
      obtain rfl : v = -ν p := h1
      obtain rfl : t = 0 := h2
      have h3 := hP2 p hp s hx
      have h4 : ρ < |s| := by
        by_contra! h4
        exact zero_ne_one ((hrise s h4).symm.trans h3)
      obtain ⟨g, hg⟩ := hf.exists_model_side h hV hν hν1 h3 (χ := χ) (by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt h4] with r hr
        exact (hχ1 r hr.le).1) hp
      refine ⟨g, ?_⟩
      change _ ∧ _ ∧ _ ∧ HasIndex _ _ (i p + if (0 : ℝ) < 0 then 0 else 2)
      rwa [if_neg (lt_irrefl _)]
  obtain ⟨g, hg, hg1, hg2⟩ := exists_isMorseOn hsm hfin (fun x hx => hx.1)
    (fun x hx hD => ⟨hx, hf.mem_of_handleFunction h hV hν hν1 hρ hrise hχ hχ0 hχ1 hχ2 hx hD⟩) hloc
  refine ⟨χ, g, P', i', fun s hs => (hχ1 s hs).1, hg, fun x hx => ⟨hx.2.1, ?_⟩, fun p hp =>
    ⟨(p, ν p, 0, T), ⟨⟨hP3 p hp, hp, .inl ⟨rfl, rfl⟩⟩, rfl, ?_⟩, ?_⟩, hg1, hg2⟩
  · by_cases h1 : 0 < x.2.2.2
    · exact .inl (by simp [i', h1])
    · exact .inr (by simp [i', h1])
  · change i p + (if 0 < T then 0 else 2) = _
    rw [if_pos hT1.1, add_zero]
  · rintro ⟨q, v, s, t⟩ ⟨⟨hx, hq, h1⟩, rfl, h2⟩
    have ht : 0 < t := by
      by_contra h3
      change i q + (if 0 < t then 0 else 2) = i q at h2
      rw [if_neg h3] at h2
      omega
    rcases h1 with ⟨h1, h3⟩ | ⟨-, h3⟩
    · obtain rfl : v = ν q := h1
      obtain rfl : s = 0 := h3
      have h4 : t = T := (sq_eq_sq₀ ht.le hT1.1.le).1 (by linarith [hP1 q hq t hx, hT1.2])
      rw [h4]
    · exact absurd h3 ht.ne'

end Cross

end SymplecticKhovanov