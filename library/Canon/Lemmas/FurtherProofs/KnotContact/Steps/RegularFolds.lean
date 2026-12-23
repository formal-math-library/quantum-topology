/-
Regular zeros of the equations for a degenerate critical point are simple folds.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Elimination

/-!
# Regular degenerate critical points are simple folds

For a family of functions of one or two variables the equations for a degenerate critical point are
that the gradient and the determinant of the second derivative vanish.  A regular zero of these
equations is a simple fold.

## Main results

* `KnotContact.isFoldPoint_of_injective`: functions of one variable.
* `KnotContact.isFoldPoint_of_injective_prod`: functions of two variables.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A regular zero of the first two derivatives is a simple fold. -/
theorem isFoldPoint_of_injective {f : ℝ → ℝ → ℝ} {m a b : ℝ × ℝ → ℝ} {t x : ℝ}
    (hm : ContDiffAt ℝ ∞ m (t, x)) (hm0 : m (t, x) ≠ 0) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hf : ∀ᶠ y in 𝓝 (t, x), HasDerivAt (f y.1) (m y * a y) y.2)
    (hab : ∀ y, fderiv ℝ a y (0, 1) = b y) (ha0 : a (t, x) = 0) (hb0 : b (t, x) = 0)
    (hi : ∀ V, fderiv ℝ a (t, x) V = 0 → fderiv ℝ b (t, x) V = 0 → V = 0) : IsFoldPoint f t x := by
  have ha1 : HasFDerivAt a (fderiv ℝ a (t, x)) (t, x) := (ha.differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (fun y => a y • ContinuousLinearMap.id ℝ ℝ) _ (t, x) :=
    ha1.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have h2 : ∀ w, fderiv ℝ a (t, x) (0, w) = 0 := fun w => by
    rw [← mul_one w, ← smul_eq_mul, ← smul_zero w, ← Prod.smul_mk, map_smul, hab, hb0, smul_zero]
  have h3 : fderiv ℝ b (t, x) (0, 1) ≠ 0 := fun h => by
    simpa using hi (0, 1) (h2 1) h
  refine (isFoldPoint_iff (a := fun y => a y • ContinuousLinearMap.id ℝ ℝ)
    (ha.smul contDiff_const).contDiffAt hm hm0 ?_).2 ⟨by simp [ha0], 1, fun w => ?_, ?_, ?_⟩
  · filter_upwards [hf] with y hy
    refine hy.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  · rw [h1.fderiv]
    simp [h2]
  · have h4 : ∀ c : ℝ, HasDerivAt (fun c : ℝ => (t, x + c • (1 : ℝ))) (0, 1) c := fun c =>
      (hasDerivAt_const c t).prodMk (by simpa using (hasDerivAt_id c).const_add x)
    have h5 : (deriv fun c : ℝ => (a (t, x + c • 1) • ContinuousLinearMap.id ℝ ℝ) 1) =
        fun c => b (t, x + c • (1 : ℝ)) := funext fun c => by
      rw [← hab, ← ((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt c (h4 c)).deriv]
      simp [Function.comp_def]
    have h6 : HasFDerivAt b (fderiv ℝ b (t, x)) (t, x + (0 : ℝ) • (1 : ℝ)) := by
      simpa using (hb.differentiable (by simp) (t, x)).hasFDerivAt
    rw [h5]
    exact (h6.comp_hasDerivAt 0 (h4 0)).deriv.trans_ne h3
  · rw [h1.fderiv]
    intro h4
    have h5 := hi ((1, 0) + (-(fderiv ℝ b (t, x) (1, 0) / fderiv ℝ b (t, x) (0, 1))) • (0, 1)) ?_ ?_
    · simpa using congrArg Prod.fst h5
    · rw [map_add, map_smul, h2, smul_zero, add_zero]
      simpa using h4
    · rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ h3, add_neg_cancel]

/-- A symmetric matrix of determinant zero is zero or up to sign the square of a vector. -/
private theorem exists_eq_mul {p q r : ℝ} (h : p * r - q ^ 2 = 0) (h0 : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    ∃ v₁ v₂ l : ℝ, l ≠ 0 ∧ 0 < v₁ ^ 2 + v₂ ^ 2 ∧ r = l * v₁ ^ 2 ∧ q = -(l * v₁ * v₂) ∧
      p = l * v₂ ^ 2 := by
  by_cases hr : r = 0
  · have hq : q = 0 := by simpa [hr] using h
    have hp : p ≠ 0 := by simpa [hr, hq] using h0
    exact ⟨0, 1, p, hp, by norm_num, by simp [hr], by simp [hq], by ring⟩
  · refine ⟨r, -q, r⁻¹, inv_ne_zero hr, by positivity, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · field_simp
      linarith

/-- A regular zero of the gradient and of the determinant of the second derivative is a simple
fold. -/
theorem isFoldPoint_of_injective_prod {f : ℝ → ℝ × ℝ → ℝ} {m a₁ a₂ p q r : ℝ × ℝ × ℝ → ℝ} {t : ℝ}
    {x : ℝ × ℝ} (hm : ContDiffAt ℝ ∞ m (t, x)) (hm0 : m (t, x) ≠ 0) (h₁ : ContDiff ℝ ∞ a₁)
    (h₂ : ContDiff ℝ ∞ a₂) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hf : ∀ᶠ y in 𝓝 (t, x), HasFDerivAt (f y.1)
      (m y • (a₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ)) y.2)
    (h₁' : ∀ y w, fderiv ℝ a₁ y (0, w) = p y * w.1 + q y * w.2)
    (h₂' : ∀ y w, fderiv ℝ a₂ y (0, w) = q y * w.1 + r y * w.2) (h₁0 : a₁ (t, x) = 0)
    (h₂0 : a₂ (t, x) = 0) (hd : p (t, x) * r (t, x) - q (t, x) ^ 2 = 0)
    (hi : ∀ V, fderiv ℝ a₁ (t, x) V = 0 → fderiv ℝ a₂ (t, x) V = 0 →
      fderiv ℝ (fun y => p y * r y - q y ^ 2) (t, x) V = 0 → V = 0) : IsFoldPoint f t x := by
  have hD : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ y, HasFDerivAt g (fderiv ℝ g y) y :=
    fun hg y => (hg.differentiable (by simp) y).hasFDerivAt
  have hdet : ∀ V, fderiv ℝ (fun y => p y * r y - q y ^ 2) (t, x) V =
      p (t, x) * fderiv ℝ r (t, x) V + r (t, x) * fderiv ℝ p (t, x) V -
        2 * q (t, x) * fderiv ℝ q (t, x) V := fun V => by
    refine (DFunLike.congr_fun (((hD hp _).mul (hD hr _)).sub ((hD hq _).pow 2)).fderiv V).trans ?_
    simp
  have h0 : p (t, x) ≠ 0 ∨ q (t, x) ≠ 0 ∨ r (t, x) ≠ 0 := by
    by_contra! h
    obtain ⟨h3, h4, h5⟩ := h
    have h6 := hi (0, 1, 0) (by simp [h₁', h3, h4]) (by simp [h₂', h4, h5])
      (by simp [hdet, h3, h4, h5])
    simp at h6
  obtain ⟨v₁, v₂, l, hl, hv, er, eq, ep⟩ := exists_eq_mul hd h0
  have hA : HasFDerivAt (fun y => a₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ +
      a₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ) _ (t, x) :=
    ((hD h₁ (t, x)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((hD h₂ (t, x)).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hdet' : ∀ V, fderiv ℝ (fun y => p y * r y - q y ^ 2) (t, x) V =
      l * (fderiv ℝ p (t, x) V * v₁ ^ 2 + 2 * fderiv ℝ q (t, x) V * (v₁ * v₂) +
        fderiv ℝ r (t, x) V * v₂ ^ 2) := fun V => by
    rw [hdet, er, eq, ep]
    ring
  have hk₁ : fderiv ℝ a₁ (t, x) (0, (v₁, v₂)) = 0 := by
    rw [h₁', ep, eq]
    ring
  have hk₂ : fderiv ℝ a₂ (t, x) (0, (v₁, v₂)) = 0 := by
    rw [h₂', er, eq]
    ring
  have hδ : fderiv ℝ (fun y => p y * r y - q y ^ 2) (t, x) (0, (v₁, v₂)) ≠ 0 := fun h => by
    have h3 := hi _ hk₁ hk₂ h
    simp only [Prod.mk_eq_zero, true_and] at h3
    simp [h3] at hv
  refine (isFoldPoint_iff (a := fun y => a₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ +
    a₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ) ((h₁.smul contDiff_const).add
      (h₂.smul contDiff_const)).contDiffAt hm hm0 hf).2
        ⟨by simp [h₁0, h₂0], (v₁, v₂), fun w => ?_, ?_, ?_⟩
  · rw [hA.fderiv]
    refine ⟨fun h => ?_, ?_⟩
    · have h3 : fderiv ℝ a₁ (t, x) (0, w) = 0 := by simpa using DFunLike.congr_fun h (1, 0)
      have h4 : fderiv ℝ a₂ (t, x) (0, w) = 0 := by simpa using DFunLike.congr_fun h (0, 1)
      rw [h₁', ep, eq] at h3
      rw [h₂', er, eq] at h4
      have h5 : v₂ * w.1 - v₁ * w.2 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hl hv.ne')
        linear_combination v₂ * h3 - v₁ * h4
      refine ⟨(v₁ * w.1 + v₂ * w.2) / (v₁ ^ 2 + v₂ ^ 2), Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul]
        field_simp
        linear_combination v₂ * h5
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination -v₁ * h5
    · rintro ⟨c, rfl⟩
      rw [← smul_zero c, ← Prod.smul_mk, map_smul]
      simp [hk₁, hk₂]
  · have h3 : ∀ c : ℝ, HasDerivAt (fun c : ℝ => (t, x + c • (v₁, v₂))) (0, (v₁, v₂)) c := fun c =>
      (hasDerivAt_const c t).prodMk
        (by simpa using ((hasDerivAt_id c).smul_const (v₁, v₂)).const_add x)
    have h4 : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ c : ℝ,
        HasDerivAt (fun c : ℝ => g (t, x + c • (v₁, v₂)))
          (fderiv ℝ g (t, x + c • (v₁, v₂)) (0, (v₁, v₂))) c := fun hg c =>
      (hD hg _).comp_hasDerivAt c (h3 c)
    have h5 : (deriv fun c : ℝ => (a₁ (t, x + c • (v₁, v₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        a₂ (t, x + c • (v₁, v₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v₁, v₂)) =
        fun c => p (t, x + c • (v₁, v₂)) * v₁ ^ 2 + q (t, x + c • (v₁, v₂)) * (2 * (v₁ * v₂)) +
          r (t, x + c • (v₁, v₂)) * v₂ ^ 2 := funext fun c => by
      refine ((((h4 h₁ c).mul_const v₁).add ((h4 h₂ c).mul_const v₂)).congr_deriv ?_).deriv
      rw [h₁', h₂']
      ring
    have h6 := (((h4 hp 0).mul_const (v₁ ^ 2)).add ((h4 hq 0).mul_const (2 * (v₁ * v₂)))).add
      ((h4 hr 0).mul_const (v₂ ^ 2))
    rw [h5]
    refine h6.deriv.trans_ne fun h7 => hδ ?_
    rw [zero_smul, add_zero] at h7
    rw [hdet']
    linear_combination l * h7
  · rw [hA.fderiv]
    intro h3
    have h4 : fderiv ℝ a₁ (t, x) (1, 0) * v₁ + fderiv ℝ a₂ (t, x) (1, 0) * v₂ = 0 := by
      simpa using h3
    set A₁ := fderiv ℝ a₁ (t, x) (1, 0)
    set A₂ := fderiv ℝ a₂ (t, x) (1, 0)
    let μ := (A₁ * v₂ - A₂ * v₁) / (v₁ ^ 2 + v₂ ^ 2) ^ 2 / l
    let w : ℝ × ℝ := (-μ * v₂, μ * v₁)
    have hμ : l * μ * (v₁ ^ 2 + v₂ ^ 2) ^ 2 = A₁ * v₂ - A₂ * v₁ := by
      simp only [μ]
      field_simp
    have hw : ((1 : ℝ), w) = (1, 0) + (0, w) := by simp
    have h5 : fderiv ℝ a₁ (t, x) (1, w) = 0 := by
      rw [hw, map_add, h₁', ep, eq]
      refine mul_right_cancel₀ hv.ne' ?_
      simp only [w]
      linear_combination v₁ * h4 - v₂ * hμ
    have h6 : fderiv ℝ a₂ (t, x) (1, w) = 0 := by
      rw [hw, map_add, h₂', er, eq]
      refine mul_right_cancel₀ hv.ne' ?_
      simp only [w]
      linear_combination v₂ * h4 + v₁ * hμ
    set δ := fderiv ℝ (fun y => p y * r y - q y ^ 2) (t, x)
    have h7 := hi ((1, w) + (-(δ (1, w) / δ (0, (v₁, v₂)))) • (0, (v₁, v₂))) ?_ ?_ ?_
    · simpa using congrArg Prod.fst h7
    · rw [map_add, map_smul, hk₁, h5, smul_zero, add_zero]
    · rw [map_add, map_smul, hk₂, h6, smul_zero, add_zero]
    · rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hδ, add_neg_cancel]

end KnotContact

end
