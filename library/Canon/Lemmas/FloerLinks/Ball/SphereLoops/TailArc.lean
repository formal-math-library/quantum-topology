/-
A projected arc with two monotone tails is the arc of a link over a disc.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.DiscLoops
import Canon.Lemmas.Diagram.OfLink

/-!
# An arc with tails over a disc

If the projection of an arc stays within distance `ε` of the origin and ends there, the distance
grows strictly beyond each end up to more than `R`, all other points are farther than `R`, and the
projection has no double point on the arc and none between the two tails, then the link meets the
disc of radius `R` in one arc.

## Main results

* `FloerLinks.SphereLoops.exists_endWindow`: windows of one width beside two parameters.
* `FloerLinks.SphereLoops.exists_isDiscArc`: the arc over the disc.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Knot Set Real

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {M : Link (𝓡 3) E₃ n} {i : Fin n} {a b δ ε R : ℝ}

/-- A property near `a` and one near `b` hold on windows of one width beside them. -/
theorem exists_endWindow {P P' : ℝ → Prop} (hP : ∀ᶠ θ in 𝓝 a, P θ) (hP' : ∀ᶠ θ in 𝓝 b, P' θ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ > 0, δ ≤ δ₀ ∧ (∀ θ ∈ Icc (a - δ) a, P θ) ∧ ∀ θ ∈ Icc b (b + δ), P' θ := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 hP'
  refine ⟨min δ₀ (min (δ₁ / 2) (δ₂ / 2)), by positivity, min_le_left _ _, fun θ hθ => h₁ ?_,
    fun θ hθ => h₂ ?_⟩
  all_goals rw [Real.dist_eq, abs_lt]
  all_goals have := min_le_right δ₀ (min (δ₁ / 2) (δ₂ / 2))
  all_goals have := min_le_left (δ₁ / 2) (δ₂ / 2)
  all_goals have := min_le_right (δ₁ / 2) (δ₂ / 2)
  all_goals constructor
  all_goals linarith [hθ.1, hθ.2]

/-- **An arc with monotone tails is the arc of the link over the disc.** -/
theorem exists_isDiscArc (hab : a < b) (hδ : 0 < δ) (hgap : b + δ ≤ a + 2 * π - δ)
    (hε : 0 ≤ ε) (hεR : ε < R) (hmid : ∀ θ ∈ Icc a b, ‖Diagram.vertProj (M i θ)‖ ≤ ε)
    (ha : ‖Diagram.vertProj (M i a)‖ = ε) (hb : ‖Diagram.vertProj (M i b)‖ = ε)
    (hfar : ∀ j θ, (j ≠ i ∨ θ ∈ Icc (b + δ) (a + 2 * π - δ)) → R < ‖Diagram.vertProj (M j θ)‖)
    (hneg : ∀ θ ∈ Ioo (a - δ) a,
      ⟪Diagram.vertProj (deriv (M i) θ), Diagram.vertProj (M i θ)⟫ < 0)
    (hpos : ∀ θ ∈ Ioo b (b + δ),
      0 < ⟪Diagram.vertProj (deriv (M i) θ), Diagram.vertProj (M i θ)⟫)
    (hinj : InjOn (fun θ => Diagram.vertProj (M i θ)) (Icc a b))
    (hsep : ∀ θ ∈ Ico (a - δ) a, ∀ φ ∈ Ioc b (b + δ),
      Diagram.vertProj (M i θ) ≠ Diagram.vertProj (M i φ)) :
    ∃ i a b, IsDiscArc M R i a b := by
  set G : ℝ → ℝ := fun θ => ‖Diagram.vertProj (M i θ)‖ ^ 2
  have hG : ∀ θ, HasDerivAt G
      (2 * ⟪Diagram.vertProj (M i θ), Diagram.vertProj (deriv (M i) θ)⟫) θ := fun θ =>
    (Diagram.vertProjL.hasFDerivAt.comp_hasDerivAt θ
      ((M.contDiff i).differentiable (by simp) θ).hasDerivAt).norm_sq
  have hGc : ∀ s : Set ℝ, ContinuousOn G s := fun s θ _ =>
    (hG θ).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn G (Icc (a - δ) a) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hGc _) fun θ hθ => by
      rw [interior_Icc] at hθ
      rw [(hG θ).deriv, real_inner_comm]
      exact mul_neg_of_pos_of_neg zero_lt_two (hneg θ hθ)
  have hmono : StrictMonoOn G (Icc b (b + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hGc _) fun θ hθ => by
      rw [interior_Icc] at hθ
      rw [(hG θ).deriv, real_inner_comm]
      exact mul_pos zero_lt_two (hpos θ hθ)
  have hR0 : 0 < R := hε.trans_lt hεR
  have hlt : ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 < y ^ 2 → x < y := fun hy e =>
    lt_of_pow_lt_pow_left₀ 2 hy e
  have hperiod : ∀ θ, Diagram.vertProj (M i (θ + 2 * π)) = Diagram.vertProj (M i θ) :=
    fun θ => by rw [M.periodic i θ]
  have hεR2 : ε ^ 2 < R ^ 2 := pow_lt_pow_left₀ hεR hε two_ne_zero
  have hfa : R ^ 2 < G (a - δ) := by
    simp only [G]
    rw [← hperiod]
    exact pow_lt_pow_left₀ (hfar i _ (.inr ⟨by linarith, by linarith⟩)) hR0.le two_ne_zero
  have hfb : R ^ 2 < G (b + δ) :=
    pow_lt_pow_left₀ (hfar i _ (.inr ⟨le_rfl, hgap⟩)) hR0.le two_ne_zero
  obtain ⟨α, hα, eα⟩ := intermediate_value_Ioo' (sub_le_self _ hδ.le : a - δ ≤ a) (hGc _)
    (show R ^ 2 ∈ Ioo (G a) (G (a - δ)) from ⟨by simpa [G, ha] using hεR2, hfa⟩)
  obtain ⟨β, hβ, eβ⟩ := intermediate_value_Ioo (le_add_of_nonneg_right hδ.le : b ≤ b + δ) (hGc _)
    (show R ^ 2 ∈ Ioo (G b) (G (b + δ)) from ⟨by simpa [G, hb] using hεR2, hfb⟩)
  have hαI : α ∈ Icc (a - δ) a := Ioo_subset_Icc_self hα
  have hβI : β ∈ Icc b (b + δ) := Ioo_subset_Icc_self hβ
  refine ⟨i, α, β, hR0, hα.2.trans_le (hab.le.trans hβ.1.le), by linarith [hα.1, hβ.2], fun θ hθ =>
      ?_,
    (sq_eq_sq₀ (norm_nonneg _) hR0.le).1 eα, (sq_eq_sq₀ (norm_nonneg _) hR0.le).1 eβ,
    fun j θ hθ => ?_, fun θ hθ φ hφ e => ?_, (hneg α hα).ne, (hpos β hβ).ne'⟩
  · rcases lt_or_ge θ a with h₁ | h₁
    · exact hlt hR0.le (eα ▸ hanti hαI ⟨hα.1.le.trans hθ.1.le, h₁.le⟩ hθ.1)
    rcases lt_or_ge b θ with h₂ | h₂
    · exact hlt hR0.le (eβ ▸ hmono ⟨h₂.le, hθ.2.le.trans hβ.2.le⟩ hβI hθ.2)
    · exact (hmid θ ⟨h₁, h₂⟩).trans_lt hεR
  · by_cases hji : j = i
    · subst hji
      replace hθ := hθ.resolve_left (not_not.2 rfl)
      rcases lt_or_ge θ (b + δ) with h₁ | h₁
      · exact hlt (norm_nonneg _) (eβ ▸ hmono hβI ⟨hβ.1.le.trans hθ.1.le, h₁.le⟩ hθ.1)
      rcases lt_or_ge (a + 2 * π - δ) θ with h₂ | h₂
      · rw [← sub_add_cancel θ (2 * π), hperiod]
        exact hlt (norm_nonneg _) (eα ▸ hanti ⟨by linarith, (sub_le_iff_le_add.2 hθ.2.le).trans
            hα.2.le⟩ hαI
          (sub_lt_iff_lt_add.2 hθ.2))
      · exact hfar j θ (.inr ⟨h₁, h₂⟩)
    · exact hfar j θ (.inl hji)
  · replace e : Diagram.vertProj (M i θ) = Diagram.vertProj (M i φ) := e
    have eG : G θ = G φ := by simp only [G, e]
    have hzone : ∀ θ ∈ Icc α β, (θ ∈ Ico (a - δ) a ∧ ε < ‖Diagram.vertProj (M i θ)‖) ∨
        θ ∈ Icc a b ∨ (θ ∈ Ioc b (b + δ) ∧ ε < ‖Diagram.vertProj (M i θ)‖) := fun θ hθ => by
      rcases lt_or_ge θ a with h₁ | h₁
      · refine .inl ⟨⟨hα.1.le.trans hθ.1, h₁⟩, hlt (norm_nonneg _) ?_⟩
        have := hanti ⟨hα.1.le.trans hθ.1, h₁.le⟩ ⟨sub_le_self _ hδ.le, le_rfl⟩ h₁
        simpa [G, ha] using this
      rcases lt_or_ge b θ with h₂ | h₂
      · refine .inr (.inr ⟨⟨h₂, hθ.2.trans hβ.2.le⟩, hlt (norm_nonneg _) ?_⟩)
        have := hmono ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩ ⟨h₂.le, hθ.2.trans hβ.2.le⟩ h₂
        simpa [G, hb] using this
      · exact .inr (.inl ⟨h₁, h₂⟩)
    rcases hzone θ hθ with ⟨hθ', hl₁⟩ | hθ' | ⟨hθ', hl₁⟩ <;>
      rcases hzone φ hφ with ⟨hφ', hl₂⟩ | hφ' | ⟨hφ', hl₂⟩
    · exact hanti.injOn (Ico_subset_Icc_self hθ') (Ico_subset_Icc_self hφ') eG
    · exact absurd (e ▸ hl₁) (hmid φ hφ').not_gt
    · exact absurd e (hsep θ hθ' φ hφ')
    · exact absurd (e.symm ▸ hl₂) (hmid θ hθ').not_gt
    · exact hinj hθ' hφ' e
    · exact absurd (e.symm ▸ hl₂) (hmid θ hθ').not_gt
    · exact absurd e.symm (hsep φ hφ' θ hθ')
    · exact absurd (e ▸ hl₁) (hmid φ hφ').not_gt
    · exact hmono.injOn (Ioc_subset_Icc_self hθ') (Ioc_subset_Icc_self hφ') eG

end FloerLinks.SphereLoops

end
