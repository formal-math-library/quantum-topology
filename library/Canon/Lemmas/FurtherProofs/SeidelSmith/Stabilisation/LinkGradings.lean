/-
Gradings of submanifolds that are exact for potentials continue along paths.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Gradings along paths of submanifolds that are exact for potentials

Submanifolds that are exact for a potential are totally real, so their tangent planes have phases
and a grading continues along a path.  A function near some lift of the phases that is the grading
at the beginning stays near it.

## Main results

* `SeidelSmith.IsPotentialPath.exists_isGradedPotentialPath`
* `SeidelSmith.IsGradedPotentialPath.abs_sub_le`
-/

open Set Function EmbeddedKahler SeidelSmith.Transport FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} {d : ℕ} {ν : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {c : ℝ → B} {N : ℝ} {Φ : ℝ → E → ℝ} {L : Set E} {f : ℝ → E → E}

/-- **Gradings continue** along paths of submanifolds that are exact for potentials. -/
theorem IsPotentialPath.exists_isGradedPotentialPath (h : IsTameFamily G O)
    (hν : IsVolumeFamily G O ν) (hO : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ O)
    (hΦ : IsPotentialFamily G c (Icc 0 1) N Φ)
    (hf : IsPotentialPath d (fun r => level G (c r)) Φ L f) {a : E → ℝ} (ha : IsGrading ν L a) :
    ∃ θ, IsGradedPotentialPath ν (fun r => level G (c r)) Φ L f θ ∧ ∀ y ∈ L, θ y 0 = a y := by
  obtain ⟨k, hk, he⟩ := hf.exact
  have hfr : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hf.contDiff.comp (contDiff_prodMk_right s)
  have hf0 : f 0 '' L = L := (image_congr hf.zero).trans (image_id' L)
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, ∀ v : Fin d → E, LinearIndependent ℝ v →
      (∀ i, v i ∈ tangent (f s '' L) (f s y)) →
        (∃ b ∈ O, f s y ∈ level G b ∧ ∀ i, slope G (b, f s y) (v i) = 0) ∧ ν (f s y) v ≠ 0 :=
    fun s hs y hy v hv hvt => by
      have hm := hf.mapsTo s hs
      have hT : ∀ w ∈ tangent (f s '' L) (f s y), slope G (c s, f s y) w = 0 := fun w hw =>
        (h.mem_tangent_iff (hO s hs) (hm hy) w).1
          (Submodule.span_mono (tangentConeAt_mono hm.image_subset) hw)
      have h2 := (isSubmanifold_image hf.isCompact hf.isSubmanifold (hfr s) (hf.injOn s hs)
        (hf.injective_fderiv s hs)).2 y hy
      refine ⟨⟨c s, hO s hs, hm hy, fun i => hT _ (hvt i)⟩, hν.ne_zero_of_symm (hO s hs) (hm hy)
        (fun i => hT _ (hvt i)) (hΦ.levi_pos s hs _ (hm hy)) hv fun i j => ?_⟩
      obtain ⟨v', hv', h3⟩ := h2 ▸ hvt i
      obtain ⟨w', hw', h4⟩ := h2 ▸ hvt j
      rw [← h3, ← h4]
      exact fderiv_fderiv_symm_of_exact hf.isSubmanifold (hfr s)
        (hΦ.contDiff.comp (contDiff_prodMk_right s)) (hk.comp (contDiff_prodMk_right s)) (he s hs)
        hy hv' hw'
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := exists_continued_grading hf.isCompact hf.isSubmanifold zero_le_one
    (fun s _ => hfr s) hf.injOn hf.injective_fderiv hf.contDiff.continuous.continuousOn
    (ContDiff.fderiv (f := fun (p : ℝ × E) y => f p.1 y) (m := ∞) (n := 0)
      (hf.contDiff.comp (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) (by fun_prop))
      contDiff_snd (by simp)).continuous.continuousOn hν.continuousOn
    hS ha.1 fun y hy => by
      rw [hf0, hf.zero y hy]
      exact ha.2 y hy
  exact ⟨Θ, { hf with continuousOn := hΘ, hasSquaredPhase := hΘp }, hΘ0⟩

/-- **Continuous functions near the integers** that begin near zero stay near zero. -/
theorem abs_le_of_near_int {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {ε : ℝ} (hε : ε < 1 / 2)
    (h0 : |g 0| ≤ ε) (hm : ∀ r ∈ Icc (0 : ℝ) 1, ∃ m : ℤ, |g r - m| ≤ ε) :
    ∀ r ∈ Icc (0 : ℝ) 1, |g r| ≤ ε := by
  intro r hr
  -- a number near an integer is near zero or at least `1 / 2`
  have hnear : ∀ {x : ℝ} {m : ℤ}, |x - m| ≤ ε → |x| ≤ 1 / 2 → |x| ≤ ε := fun {x m} hm hx => by
    have h1 : |(m : ℝ)| < 1 := by
      have h2 := abs_sub_abs_le_abs_sub (m : ℝ) x
      rw [abs_sub_comm] at h2
      linarith
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
    rwa [h1, Int.cast_zero, sub_zero] at hm
  obtain ⟨m, hmr⟩ := hm r hr
  rcases le_total |g r| (1 / 2) with h1 | h1
  · exact hnear hmr h1
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hr.1 (hg.abs.mono (Icc_subset_Icc_right hr.2))
    (show (1 : ℝ) / 2 ∈ _ from ⟨h0.trans hε.le, h1⟩)
  obtain ⟨m', hm'⟩ := hm s ⟨hs.1, hs.2.trans hr.2⟩
  exact absurd (hs'.symm.le.trans (hnear hm' hs'.le)) hε.not_ge

omit [FiniteDimensional ℂ E] in
/-- **Comparison of gradings.**  A continuous function that is within `ε` of a lift of the phases,
modulo integers, and is the grading at the beginning of the path stays within `ε` of it. -/
theorem IsGradedPotentialPath.abs_sub_le {F : ℝ → Set E} {θ : E → ℝ → ℝ}
    (h : IsGradedPotentialPath ν F Φ L f θ) {g : E → ℝ → ℝ}
    (hg : ContinuousOn (uncurry g) (L ×ˢ Icc 0 1)) {ε : ℝ} (hε : ε < 1 / 2)
    (h0 : ∀ y ∈ L, g y 0 = θ y 0) (hph : ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1, ∃ t : ℝ, |t| ≤ ε ∧
      HasSquaredPhase (ν (f r y)) (tangent (f r '' L) (f r y))
        (Circle.exp (2 * Real.pi * (g y r + t)))) :
    ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1, |θ y r - g y r| ≤ ε := by
  intro y hy
  have hc : ContinuousOn (fun r => θ y r - g y r) (Icc 0 1) :=
    (h.continuousOn.comp (f := fun r => (y, r)) (by fun_prop) fun r hr => ⟨hy, hr⟩).sub
      (hg.comp (f := fun r => (y, r)) (by fun_prop) fun r hr => ⟨hy, hr⟩)
  -- the difference is near an integer
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, ∃ m : ℤ, |θ y r - g y r - m| ≤ ε := fun r hr => by
    obtain ⟨t, ht, hp⟩ := hph y hy r hr
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (phase_unique (h.hasSquaredPhase y hy r hr) hp)
    refine ⟨m, ?_⟩
    have h1 : θ y r - g y r - m = t := by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linear_combination hm
    rwa [h1]
  have h1 := hm 0 (left_mem_Icc.2 zero_le_one)
  refine abs_le_of_near_int hc hε ?_ hm
  obtain ⟨m, hm⟩ := h1
  rw [h0 y hy, sub_self, abs_zero]
  exact (abs_nonneg _).trans hm

end SeidelSmith
