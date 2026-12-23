/-
The tubes about the binding on the double of a page.
-/
import Canon.Lemmas.FloerAnalysis.Contact.LocalDegree
import Canon.Lemmas.Knot.TubeTopology

/-!
# The tubes on the double of a page

The pages of angles `0` and `π` form a surface, on which the points of the tubes about the binding
with real second coordinate are annuli.

## Main results

* `FurtherProofs.ContactClass.exists_tubeChart`: the annuli.
-/

open Set Function Filter Topology Metric FloerAnalysis.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {θ : S → M}

/-- The points of the tubes with real second coordinate are on the two pages and the binding. -/
theorem tube_mem_pages (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) (j : Fin n)
    (t x : ℝ) : (x = 0 → T j (t, (x : ℂ)) ∈ ⋃ i, range (L i)) ∧
      (0 < x → ρ (T j (t, (x : ℂ))) = 1) ∧ (x < 0 → ρ (T j (t, (x : ℂ))) = -1) ∧
      (x ≠ 0 → T j (t, (x : ℂ)) ∉ ⋃ i, range (L i)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h hL => ?_⟩
  · rintro rfl
    exact mem_iUnion.2 ⟨j, t, by rw [Complex.ofReal_zero, T.core]⟩
  · rw [hρ _ _ _ (Complex.ofReal_ne_zero.2 h.ne'), Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
      div_self (Complex.ofReal_ne_zero.2 h.ne')]
  · rw [hρ _ _ _ (Complex.ofReal_ne_zero.2 h.ne), Complex.norm_real, Real.norm_eq_abs, abs_of_neg h,
      Complex.ofReal_neg, div_neg, div_self (Complex.ofReal_ne_zero.2 h.ne)]
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hL
    rw [← T.core] at hs
    exact h (Complex.ofReal_eq_zero.1 (T.injective hs).2.1.symm)

/-- **The annuli about the binding** on the double of a page. -/
theorem exists_tubeChart (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hθ : IsEmbedding θ) (hr : range θ = {q | q ∈ (⋃ i, range (L i)) ∨ ρ q = 1 ∨ ρ q = -1})
    (j : Fin n) : ∃ C : ℂ → S, (∀ w, θ (C w) = T j (w.re, (w.im : ℂ))) ∧
      ∀ w, map C (𝓝 w) = 𝓝 (C w) := by
  have h1 : ∀ w : ℂ, T j (w.re, (w.im : ℂ)) ∈ range θ := fun w => by
    obtain ⟨h0, h1, h2, -⟩ := tube_mem_pages hρ j w.re w.im
    rw [hr]
    rcases lt_trichotomy w.im 0 with h | h | h
    · exact Or.inr (Or.inr (h2 h))
    · exact Or.inl (h0 h)
    · exact Or.inr (Or.inl (h1 h))
  choose C hC using h1
  have hc : Continuous C := hθ.continuous_iff.2 (by
    rw [show θ ∘ C = fun w : ℂ => T j (w.re, (w.im : ℂ)) from funext hC]
    exact (T.continuous j).comp (by fun_prop))
  refine ⟨C, hC, fun w => le_antisymm hc.continuousAt fun U hU => ?_⟩
  obtain ⟨V, hVU, hV, hwV⟩ := _root_.mem_nhds_iff.1 (mem_map.1 hU)
  have hi : InjOn C (V ∩ ball w 1) := fun v hv v' hv' he => by
    have h1 := congrArg θ he
    rw [hC, hC] at h1
    obtain ⟨-, h2, l, hl⟩ := T.injective h1
    have h3 : |v.re - v'.re| < 2 := by
      have h4 := (Complex.abs_re_le_norm (v - v')).trans_lt
        ((dist_eq_norm v v' ▸ dist_triangle_right v v' w).trans_lt (add_lt_add hv.2 hv'.2))
      rw [Complex.sub_re] at h4
      linarith
    refine Complex.ext ?_ (Complex.ofReal_injective h2)
    have hl0 : l = 0 := by
      by_contra hne
      have h5 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hl, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      nlinarith [Real.two_le_pi]
    rw [hl0, Int.cast_zero, zero_mul, sub_eq_zero] at hl
    exact hl
  refine mem_of_superset ((isOpen_image_plane (hV.inter isOpen_ball) hc.continuousOn hi).mem_nhds
    ⟨w, ⟨hwV, mem_ball_self one_pos⟩, rfl⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hVU hv.1

end FurtherProofs.ContactClass

end
