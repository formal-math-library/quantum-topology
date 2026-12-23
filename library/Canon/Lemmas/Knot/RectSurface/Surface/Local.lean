/-
Switched parts of the level curves near the points of the spine.
-/
import Canon.Lemmas.Knot.RectSurface.Realise
import Canon.Lemmas.Knot.RectSurface.Surface.Coord
import Canon.Lemmas.Knot.RectSurface.Surface.Strands

/-!
# Level curves near a point of the spine

`Knot.SpineModel.IsLocallySwitched` says that the small level curves, read by a map of the model,
are switched loops in a neighbourhood `U` and have there one switch at every mark of a given
family.  For the neighbourhoods of a point of the spine there is a polar form of the first
coordinate (`Knot.SpineModel.exists_polar`), and small levels have points near it over every
first coordinate nearby (`Knot.SpineModel.eventually_exists_level`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Complex
open scoped Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ}

/-- In `U` the level curves under `f` are switched, with one switch at every mark of the family
`M`, upwards at those with `up`. -/
structure IsLocallySwitched (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) (η : ℝ)
    (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) (U : Set (ℂ × ℂ)) {ι : Type*} (M : ι → ℝ × ℝ)
    (up : ι → Prop) : Prop where
  column : ∀ u > 0, ∀ θ, level g a u θ ∈ U → 0 ≤ f (level g a u θ) 2 →
    ∃ A, IsColumn g d r η (f (level g a u θ)) A
  row : ∀ u > 0, ∀ θ, level g a u θ ∈ U → f (level g a u θ) 2 ≤ 0 →
    ∃ B, IsRow g d r η (f (level g a u θ)) B
  deriv_one : ∀ u > 0, ∀ θ, level g a u θ ∈ U → 0 < f (level g a u θ) 2 →
    deriv (fun t => f (level g a u t)) θ 1 ≠ 0
  deriv_zero : ∀ u > 0, ∀ θ, level g a u θ ∈ U → f (level g a u θ) 2 < 0 →
    deriv (fun t => f (level g a u t)) θ 0 ≠ 0
  switch : ∀ u > 0, ∀ θ, level g a u θ ∈ U → f (level g a u θ) 2 = 0 →
    ∃ j, IsColumn g d r η (f (level g a u θ)) (M j).1 ∧
      IsRow g d r η (f (level g a u θ)) (M j).2 ∧
      (0 < deriv (fun t => f (level g a u t)) θ 2 ∧ up j ∨
        deriv (fun t => f (level g a u t)) θ 2 < 0 ∧ ¬ up j)
  unique : ∀ u > 0, ∀ θ φ j, level g a u θ ∈ U → level g a u φ ∈ U →
    f (level g a u θ) 2 = 0 → f (level g a u φ) 2 = 0 →
    IsColumn g d r η (f (level g a u θ)) (M j).1 → IsRow g d r η (f (level g a u θ)) (M j).2 →
    IsColumn g d r η (f (level g a u φ)) (M j).1 → IsRow g d r η (f (level g a u φ)) (M j).2 →
    level g a u θ = level g a u φ
  exists_switch : ∀ j, ∀ᶠ u in 𝓝[>] 0, ∃ θ, level g a u θ ∈ U ∧ f (level g a u θ) 2 = 0 ∧
    IsColumn g d r η (f (level g a u θ)) (M j).1 ∧ IsRow g d r η (f (level g a u θ)) (M j).2

/-- Half a turn changes the sheet only. -/
theorem level_add_pi (g : ℕ) (a : ℕ → ℝ) (u θ : ℝ) :
    level g a u (θ + π) = ((level g a u θ).1, -(level g a u θ).2) := by
  unfold level
  push_cast
  rw [show (u : ℂ) + 2 * (θ + π) * I = u + 2 * θ * I + 2 * π * I by ring, collar_add_two_pi_I]
  rfl

/-- The first coordinate of a level curve in polar form. -/
theorem exists_polar (g : ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : 0 < u) (θ : ℝ)
    (hx : |(level g a u θ).1.re| < 1) :
    ∃ σ β : ℝ, (σ = 1 ∨ σ = -1) ∧ β ∈ Ioo 0 π ∧ ∀ᶠ t in 𝓝 θ,
      (level g a u t).1 = cosh ((σ * u : ℝ) + (β + 2 * σ * (t - θ) : ℝ) * I) ∧
      (edgeExp (level g a u t).1).arg = β + 2 * σ * (t - θ) ∧
      Real.log ‖edgeExp (level g a u t).1‖ = σ * u := by
  obtain ⟨α, hα, n, hn⟩ : ∃ α ∈ Ioc (-π) π, ∃ n : ℤ, 2 * θ = α + n * (2 * π) :=
    ⟨toIocMod Real.two_pi_pos (-π) (2 * θ),
      by simpa [two_mul] using toIocMod_mem_Ioc Real.two_pi_pos (-π) (2 * θ),
      toIocDiv Real.two_pi_pos (-π) (2 * θ), by
        rw [← zsmul_eq_mul]; exact (toIocMod_add_toIocDiv_zsmul _ _ _).symm⟩
  have hfst : ∀ t : ℝ, (level g a u t).1 = cosh ((u : ℂ) + (α + 2 * (t - θ) : ℝ) * I) := by
    intro t
    show cosh ((u : ℂ) + 2 * t * I) = _
    have hn' : (2 : ℂ) * θ = α + n * (2 * π) := by exact_mod_cast hn
    rw [show (u : ℂ) + 2 * t * I = u + (α + 2 * (t - θ) : ℝ) * I + n * (2 * π * I) by
      push_cast; linear_combination I * hn']
    have hp : Function.Periodic cosh (2 * π * I) := fun z => by
      simp only [cosh, neg_add, exp_add, exp_two_pi_mul_I]
      rw [exp_neg (2 * π * I), exp_two_pi_mul_I]
      simp
    exact hp.int_mul n _
  have h0 : α ≠ 0 ∧ α ≠ π := by
    have h1 : (level g a u θ).1.re = Real.cosh u * Real.cos α := by
      rw [hfst, sub_self, mul_zero, add_zero, cosh_add, cosh_mul_I, sinh_mul_I]
      simp [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    rw [h1, abs_mul, abs_of_pos (Real.cosh_pos u)] at hx
    constructor <;> intro h <;>
      simp [h, (Real.one_lt_cosh.2 hu.ne').not_gt] at hx
  have hlt : |α| < π := abs_lt.2 ⟨hα.1, lt_of_le_of_ne hα.2 h0.2⟩
  have hc : ContinuousAt (fun t : ℝ => α + 2 * (t - θ)) θ := by fun_prop
  rcases h0.1.lt_or_gt with hneg | hpos
  · refine ⟨-1, -α, Or.inr rfl, ⟨neg_pos.2 hneg, by linarith [hα.1]⟩, ?_⟩
    filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds
      (show -π < α + 2 * (θ - θ) by linarith [hα.1]) (show α + 2 * (θ - θ) < 0 by linarith))]
      with t ht
    have hne : α + 2 * (t - θ) ≠ 0 := ht.2.ne
    have habs : |α + 2 * (t - θ)| < π := by
      rw [abs_of_neg ht.2]; linarith [ht.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hfst, ← cosh_neg]
      push_cast
      ring_nf
    · rw [hfst, arg_edgeExp_cosh habs hne, abs_of_neg ht.2]
      ring
    · rw [hfst, log_norm_edgeExp_cosh habs hne, if_neg ht.2.not_gt]
      ring
  · refine ⟨1, α, Or.inl rfl, ⟨hpos, lt_of_le_of_ne hα.2 h0.2⟩, ?_⟩
    filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds
      (show 0 < α + 2 * (θ - θ) by linarith)
      (show α + 2 * (θ - θ) < π by linarith [lt_of_le_of_ne hα.2 h0.2]))] with t ht
    have hne : α + 2 * (t - θ) ≠ 0 := ht.1.ne'
    have habs : |α + 2 * (t - θ)| < π := by rw [abs_of_pos ht.1]; exact ht.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hfst]
      push_cast
      ring_nf
    · rw [hfst, arg_edgeExp_cosh habs hne, abs_of_pos ht.1]
      ring
    · rw [hfst, log_norm_edgeExp_cosh habs hne, if_pos ht.1]
      ring

/-- Small levels have points near a real point of the curve, over all positions nearby and on
both sides; where the second coordinate vanishes these lie on both sheets. -/
theorem eventually_exists_level (hr : IsRoots g a) {β₀ : ℝ} {w₀ : ℂ}
    (hw : w₀ * w₀ = poly g a (Real.cos β₀)) {V : Set (ℂ × ℂ)}
    (hV : V ∈ 𝓝 ((Real.cos β₀ : ℂ), w₀)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 β₀,
      ((level g a p.1 (σ * p.2 / 2)).1 = cosh ((σ * p.1 : ℝ) + p.2 * I)) ∧
      (level g a p.1 (σ * p.2 / 2) ∈ V ∨ level g a p.1 (σ * p.2 / 2 + π) ∈ V) ∧
      (w₀ = 0 → level g a p.1 (σ * p.2 / 2) ∈ V ∧ level g a p.1 (σ * p.2 / 2 + π) ∈ V) := by
  have hfst : ∀ p : ℝ × ℝ,
      (level g a p.1 (σ * p.2 / 2)).1 = cosh ((σ * p.1 : ℝ) + p.2 * I) := fun p => by
    show cosh ((p.1 : ℂ) + 2 * ((σ * p.2 / 2 : ℝ) : ℂ) * I) = _
    rcases hσ with rfl | rfl <;> push_cast
    · ring_nf
    · rw [← cosh_neg]; ring_nf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hx : Tendsto (fun p : ℝ × ℝ => cosh ((σ * p.1 : ℝ) + p.2 * I))
      (𝓝[>] 0 ×ˢ 𝓝 β₀) (𝓝 (Real.cos β₀ : ℂ)) := by
    have hc : Continuous fun p : ℝ × ℝ => cosh ((σ * p.1 : ℝ) + p.2 * I) :=
      Complex.continuous_cosh.comp (by fun_prop)
    have h0 : cosh (((σ * ((0 : ℝ), β₀).1 : ℝ) : ℂ) + ((((0 : ℝ), β₀).2 : ℝ) : ℂ) * I) =
        (Real.cos β₀ : ℂ) := by simp [cosh_mul_I, ofReal_cos]
    exact h0 ▸ (hc.tendsto ((0 : ℝ), β₀)).mono_left
      (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  have hpc : Continuous (poly g a) := by unfold poly; fun_prop
  have hpoly : Tendsto (fun p : ℝ × ℝ => poly g a (cosh ((σ * p.1 : ℝ) + p.2 * I)) - w₀ * w₀)
      (𝓝[>] 0 ×ˢ 𝓝 β₀) (𝓝 0) := by
    have h1 := ((hpc.tendsto _).comp hx).sub_const (w₀ * w₀)
    rwa [hw, sub_self, ← hw] at h1
  filter_upwards [hx.eventually (Metric.ball_mem_nhds _ hε),
    hpoly.eventually (Metric.ball_mem_nhds _ (mul_pos hε hε)),
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).prod_inl (𝓝 β₀)] with p hp1 hp2 hu
  set q := level g a p.1 (σ * p.2 / 2) with hq
  have hq1 : q.1 = cosh ((σ * p.1 : ℝ) + p.2 * I) := hfst p
  have hcurve : q.2 * q.2 = poly g a q.1 := mem_curve.1 (level_mem_curve hr hu _)
  rw [dist_zero_right, ← hq1, ← hcurve] at hp2
  have hprod : ‖q.2 - w₀‖ * ‖q.2 + w₀‖ < ε * ε := by
    rw [← norm_mul, show (q.2 - w₀) * (q.2 + w₀) = q.2 * q.2 - w₀ * w₀ by ring]
    exact hp2
  have hmem : ∀ w : ℂ, ‖w - w₀‖ < ε → (q.1, w) ∈ V := fun w h => hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by rw [hq1]; exact hp1) (by rwa [dist_eq_norm]))
  have hneg : ‖-q.2 - w₀‖ = ‖q.2 + w₀‖ := by rw [← norm_neg]; ring_nf
  rw [level_add_pi]
  refine ⟨hq1, ?_, fun h0 => ?_⟩
  · by_cases h : ‖q.2 - w₀‖ < ε
    · exact Or.inl (hmem q.2 h)
    · exact Or.inr (hmem _ (by rw [hneg]; nlinarith [norm_nonneg (q.2 + w₀)]))
  · subst h0
    rw [sub_zero, add_zero] at hprod
    have : ‖q.2‖ < ε := by nlinarith [norm_nonneg q.2]
    exact ⟨hmem q.2 (by simpa using this), hmem _ (by simpa using this)⟩

/-- The level curves avoid the spine. -/
theorem level_not_mem_spine {u : ℝ} (hu : 0 < u) (θ : ℝ) : level g a u θ ∉ spine g a := by
  rintro ⟨-, him, h1, h2⟩
  have h := norm_cosh_add_norm_cosh ((u : ℂ) + 2 * θ * I)
  rw [re_level_arg] at h
  change ‖(level g a u θ).1 - 1‖ + ‖(level g a u θ).1 + 1‖ = 2 * Real.cosh u at h
  have hx : (level g a u θ).1 = (((level g a u θ).1.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  rw [hx, ← ofReal_one, ← ofReal_sub, ← ofReal_add, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at h
  linarith [Real.one_lt_cosh.2 hu.ne']

end Knot.SpineModel

end
