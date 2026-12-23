/-
Parametrizations of the trace of a moving link by the moving link.
-/
import Canon.Lemmas.Knot.Cobordism.TrackOrientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The trace of a moving link

A link cobordism whose levels are the links of a smooth family is parametrized by that family, as
an oriented surface: every point of it lies in a positive parametrization whose first partial
derivative there is the velocity of the link and whose second one points to later times.

## Main results

* `Knot.LinkCobordism.exists_isPositiveChart_of_levels`: the levels are those of the family at all
  times.
* `Knot.LinkCobordism.exists_isPositiveChart_of_levels_Icc`: the levels are those of the family at
  the times from `0` to `1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.LinkCobordism

variable {n n₀ n₁ : ℕ}
  {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- In a smooth family of links the points and the velocities depend continuously on the time and
the parameter. -/
theorem continuous_prodMk_deriv_of_family (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (i : Fin n) : Continuous fun p : ℝ × ℝ => (Φ p.1 i p.2, deriv (Φ p.1 i) p.2) := by
  have hd : ∀ p : ℝ × ℝ, deriv (Φ p.1 i) p.2 =
      (fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) (p.2, p.1) (1, 0)).1 := fun p => by
    rw [Link.fderiv_traceMap_fst Φ (hΦ i)]
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2) :=
    ((hΦ i).comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
  refine (hΦ i).continuous.prodMk ?_
  simp only [hd]
  exact continuous_fst.comp (((hg.continuous_fderiv (by simp)).comp
    (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const)

/-- A link cobordism whose levels are the links of a smooth family, at the times before `0` the
first link with its components numbered in any way, is parametrized by the family near each of its
points. -/
theorem exists_isPositiveChart_of_levels (S : LinkCobordism K K')
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (h0 : ∀ t < 0, ∀ i, ∃ j, ∀ s, Φ t i s = K j s) (t : ℝ) (i : Fin n) (s : ℝ) :
    ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧ ∃ q ∈ V, φ q = (Φ t i s, t) ∧
      fderiv ℝ φ q (1, 0) = (deriv (Φ t i) s, 0) ∧ 0 < (fderiv ℝ φ q (0, 1)).2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := isPositiveChart_traceMap Φ hΦ i s
  have hC : S.carrier = {p | p.1 ∈ (Φ p.2).carrier} := Set.ext fun p => hS p.2 p.1
  refine ⟨_, _, ⟨h1, h2, h3, hC ▸ h4, fun q _ =>
    wedge_coframe_traceMap_pos_of_relabelled S hΦ hS h0 i q⟩, (s, t),
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Set.mem_univ _⟩, rfl,
    Link.fderiv_traceMap_fst Φ (hΦ i) (s, t), ?_⟩
  rw [Link.fderiv_traceMap_snd Φ (hΦ i) (s, t)]
  exact one_pos

/-- A smooth function of the time that stops near the ends of `[0, 1]`: it is the identity between
`δ` and `1 - δ`, vanishes before the time `0`, and keeps the times before `δ` in `[0, δ]` and those
after `1 - δ` in `[1 - δ, 1]`. -/
theorem exists_stopped_time {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ t < 0, c t = 0) ∧ (∀ t, t ≤ δ → 0 ≤ c t ∧ c t ≤ δ) ∧
      (∀ t, δ ≤ t → t ≤ 1 - δ → c t = t) ∧ ∀ t, 1 - δ ≤ t → 1 - δ ≤ c t ∧ c t ≤ 1 := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (t / δ) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have h0 : ∀ t, t ≤ 0 → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hδ.le)
  have h1 : ∀ t, δ ≤ t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ht)
  have hn : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
  have hle : ∀ t, χ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have key : ∀ t, t ≤ δ → 0 ≤ t * χ t ∧ t * χ t ≤ δ := by
    intro t ht
    rcases le_or_gt t 0 with h | h
    · rw [h0 t h, mul_zero]
      exact ⟨le_rfl, hδ.le⟩
    · exact ⟨mul_nonneg h.le (hn t), (mul_le_of_le_one_right h.le (hle t)).trans ht⟩
  refine ⟨fun t => t * χ t + (1 - t) * (1 - χ (1 - t)), ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht ht' => ?_, fun t ht => ?_⟩
  · exact (contDiff_id.mul hχs).add ((contDiff_const.sub contDiff_id).mul
      (contDiff_const.sub (hχs.comp (contDiff_const.sub contDiff_id))))
  · beta_reduce
    rw [h0 t ht.le, h1 (1 - t) (by linarith)]
    ring
  · beta_reduce
    rw [h1 (1 - t) (by linarith), sub_self, mul_zero, add_zero]
    exact key t ht
  · beta_reduce
    rw [h1 (1 - t) (by linarith), h1 t ht]
    ring
  · beta_reduce
    rw [h1 t (by linarith)]
    have := key (1 - t) (by linarith)
    constructor <;> nlinarith

/-- A link cobordism whose levels at the times from `0` to `1` are the links of a smooth family,
which begins at the first link and ends at the last one with their components numbered in any way,
is parametrized by the family near each of its points at these times. -/
theorem exists_isPositiveChart_of_levels_Icc (S : LinkCobordism K K')
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (h0 : ∀ i, ∃ j, ∀ s, Φ 0 i s = K j s) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : Fin n)
    (s : ℝ) :
    ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧ ∃ q ∈ V, φ q = (Φ t i s, t) ∧
      fderiv ℝ φ q (1, 0) = (deriv (Φ t i) s, 0) ∧ 0 < (fderiv ℝ φ q (0, 1)).2 := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', htop⟩ := S.top'
  obtain ⟨δ, hδ, hδε, hδε', hδt, hδt'⟩ : ∃ δ > 0, δ < ε ∧ δ < ε' ∧ δ ≤ t ∧ t ≤ 1 - δ := by
    refine ⟨min (min (ε / 2) (ε' / 2)) (min t (1 - t)), lt_min (lt_min (by linarith) (by linarith))
      (lt_min ht.1 (by linarith [ht.2])), ?_, ?_, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (min (ε / 2) (ε' / 2)) (min t (1 - t))).trans (min_le_right _ _)
      linarith
  have hδ2 : δ ≤ 1 / 2 := by linarith
  obtain ⟨c, hc, hc0, hcl, hcm, hcr⟩ := exists_stopped_time hδ hδ2
  have hlev : ∀ τ x, (x, τ) ∈ S.carrier ↔ x ∈ (Φ (c τ)).carrier := by
    intro τ x
    rcases le_total τ δ with h | h
    · obtain ⟨h1, h2⟩ := hcl τ h
      rw [← hS (c τ) ⟨h1, by linarith⟩, (hb τ (by linarith)).1, (hb (c τ) (by linarith)).1]
    rcases le_total τ (1 - δ) with h' | h'
    · rw [hcm τ h h', hS τ ⟨by linarith, by linarith⟩]
    · obtain ⟨h1, h2⟩ := hcr τ h'
      rw [← hS (c τ) ⟨by linarith, h2⟩, (htop τ (by linarith)).1, (htop (c τ) (by linarith)).1]
  have h := exists_isPositiveChart_of_levels (Φ := fun τ => Φ (c τ)) S
    (fun i => (hΦ i).comp ((hc.comp contDiff_fst).prodMk contDiff_snd)) hlev
    (fun τ hτ i => by simpa only [hc0 τ hτ] using h0 i) t i s
  simpa only [hcm t hδt hδt'] using h

end Knot.LinkCobordism
