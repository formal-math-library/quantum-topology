/-
A strand around the circle that follows two given ones.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Rings

/-!
# Strands mixed from two

If two strands around the circle agree near two opposite angles, then there is one that follows the
first over one half of the circle and the second over the other half.

## Main result

* `KnotContact.Thin.IsRing.exists_mixed`
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

/-- **A strand that follows one of two given ones over each half of the circle**, if these agree
near the ends of the halves. -/
theorem IsRing.exists_mixed {C : ℝ} {f g f' g' : ℝ → ℝ} (h : IsRing C f g) (h' : IsRing C f' g')
    {t η : ℝ} (hη : 0 < η) (hη' : η ≤ Real.pi / 2)
    (hagree : ∀ θ, |θ - t| < η ∨ |θ - (t + Real.pi)| < η → f θ = f' θ ∧ g θ = g' θ) :
    ∃ F G : ℝ → ℝ, IsRing C F G ∧
      (∀ θ ∈ Ioo (t - η) (t + Real.pi + η), F θ = f θ ∧ G θ = g θ) ∧
      ∀ θ ∈ Ioo (t + Real.pi - η) (t + 2 * Real.pi + η), F θ = f' θ ∧ G θ = g' θ := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη (by linarith)
  let ψ (θ : ℝ) : ℝ := Real.smoothTransition (Real.sin (θ - t) / (2 * Real.sin η) + 1 / 2)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψp (θ) : ψ (θ + 2 * Real.pi) = ψ θ := by
    simp only [ψ]
    rw [add_sub_right_comm, Real.sin_add_two_pi]
  have hsin {x : ℝ} (hx : x ∈ Icc η (Real.pi - η)) : Real.sin η ≤ Real.sin x := by
    rw [← sub_nonneg, Real.sin_sub_sin]
    have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (x - η) / 2) (by linarith [hx.1])
      (by linarith [hx.2])
    have h2 := Real.cos_nonneg_of_mem_Icc (x := (x + η) / 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    positivity
  have h1 {θ : ℝ} (hθ : θ ∈ Icc (t + η) (t + Real.pi - η)) : ψ θ = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h2 : 1 / 2 ≤ Real.sin (θ - t) / (2 * Real.sin η) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      linarith [hsin (x := θ - t) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    linarith
  have h2 {θ : ℝ} (hθ : θ ∈ Icc (t + Real.pi + η) (t + 2 * Real.pi - η)) : ψ θ = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h3 := hsin (x := θ - t - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [Real.sin_sub_pi] at h3
    have h4 : Real.sin (θ - t) / (2 * Real.sin η) ≤ -(1 / 2) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  let F (f f' : ℝ → ℝ) (θ : ℝ) : ℝ := ψ θ * f θ + (1 - ψ θ) * f' θ
  have hF {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') : ContDiff ℝ ∞ (F f f') :=
    (hψ.mul hf).add ((contDiff_const.sub hψ).mul hf')
  have hFp {f f' : ℝ → ℝ} (hf : f.Periodic (2 * Real.pi)) (hf' : f'.Periodic (2 * Real.pi)) :
      (F f f').Periodic (2 * Real.pi) := fun θ => by simp only [F, hψp, hf θ, hf' θ]
  have key {f f' : ℝ → ℝ} (hf : f.Periodic (2 * Real.pi)) (hf' : f'.Periodic (2 * Real.pi))
      (he : ∀ θ, |θ - t| < η ∨ |θ - (t + Real.pi)| < η → f θ = f' θ) :
      (∀ θ ∈ Ioo (t - η) (t + Real.pi + η), F f f' θ = f θ) ∧
        ∀ θ ∈ Ioo (t + Real.pi - η) (t + 2 * Real.pi + η), F f f' θ = f' θ := by
    have he' {θ : ℝ} (h3 : f θ = f' θ) : F f f' θ = f θ ∧ F f f' θ = f' θ :=
      ⟨by simp only [F, h3]; ring, by simp only [F, h3]; ring⟩
    refine ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩
    · obtain h3 | h3 := lt_or_ge θ (t + η)
      · exact (he' (he θ (.inl (abs_lt.2 ⟨by linarith [hθ.1], by linarith⟩)))).1
      obtain h4 | h4 := le_or_gt θ (t + Real.pi - η)
      · simp [F, h1 ⟨h3, h4⟩]
      · exact (he' (he θ (.inr (abs_lt.2 ⟨by linarith, by linarith [hθ.2]⟩)))).1
    · obtain h3 | h3 := lt_or_ge θ (t + Real.pi + η)
      · exact (he' (he θ (.inr (abs_lt.2 ⟨by linarith [hθ.1], by linarith⟩)))).2
      obtain h4 | h4 := le_or_gt θ (t + 2 * Real.pi - η)
      · simp [F, h2 ⟨h3, h4⟩]
      · have h5 := he (θ - 2 * Real.pi) (.inl (abs_lt.2 ⟨by linarith, by linarith [hθ.2]⟩))
        rw [hf.sub_eq, hf'.sub_eq] at h5
        exact (he' h5).2
  have hf := key h.periodic_f h'.periodic_f fun θ hθ => (hagree θ hθ).1
  have hg := key h.periodic_g h'.periodic_g fun θ hθ => (hagree θ hθ).2
  refine ⟨F f f', F g g', ⟨hF h.contDiff_f h'.contDiff_f, hF h.contDiff_g h'.contDiff_g,
    fun θ => ?_, fun θ => ?_, hFp h.periodic_f h'.periodic_f, hFp h.periodic_g h'.periodic_g⟩,
    fun θ hθ => ⟨hf.1 θ hθ, hg.1 θ hθ⟩, fun θ hθ => ⟨hf.2 θ hθ, hg.2 θ hθ⟩⟩
  · have h3 : 0 ≤ ψ θ := Real.smoothTransition.nonneg _
    have h4 : ψ θ ≤ 1 := Real.smoothTransition.le_one _
    simp only [F]
    nlinarith [h.one_le θ, h'.one_le θ]
  · have hp : (deriv (F f f')).Periodic (2 * Real.pi) := fun x => by
      rw [← deriv_comp_add_const, funext (hFp h.periodic_f h'.periodic_f)]
    obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico Real.two_pi_pos θ t
    rw [hxy]
    obtain h3 | h3 := lt_or_ge y (t + Real.pi + η)
    · rw [EventuallyEq.deriv_eq (mem_of_superset (Ioo_mem_nhds (by linarith [hy.1]) h3) hf.1)]
      exact h.abs_deriv_le y
    · rw [EventuallyEq.deriv_eq (mem_of_superset
        (Ioo_mem_nhds (by linarith) (by linarith [hy.2])) hf.2)]
      exact h'.abs_deriv_le y

end KnotContact.Thin

end
