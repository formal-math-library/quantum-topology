import Canon.Lemmas.Port.Topology.InverseOn
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Curves through the end of an arc

A curve that passes through the end of an arc with a velocity that does not vanish leaves the arc.
-/

open Filter Set Topology Function

namespace Published2.Links.Analysis

/-- A curve cannot turn back at the end of an arc: if it passes through the end of an arc, and both
have velocities there that do not vanish, then it leaves the arc. -/
theorem frequently_notMem_arc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c γ : ℝ → V} {t a : ℝ} (hc : DifferentiableAt ℝ c t) (hc0 : deriv c t ≠ 0)
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1)) (ha : a = 0 ∨ a = 1)
    (hγa : DifferentiableAt ℝ γ a) (hγ0 : deriv γ a ≠ 0) (h : c t = γ a) :
    ∃ᶠ s in 𝓝 t, c s ∉ γ '' Icc 0 1 := by
  intro hev
  simp only [not_not] at hev
  -- a functional that sees both velocities
  obtain ⟨ℓ, h1, h2⟩ : ∃ ℓ : V →L[ℝ] ℝ, ℓ (deriv c t) ≠ 0 ∧ ℓ (deriv γ a) ≠ 0 := by
    by_cases h0 : inner ℝ (deriv c t) (deriv γ a) = 0
    · refine ⟨innerSL ℝ (deriv c t + deriv γ a), ?_, ?_⟩
      · simpa [inner_add_left, real_inner_comm (deriv c t) (deriv γ a), h0] using hc0
      · simpa [inner_add_left, h0] using hγ0
    · exact ⟨innerSL ℝ (deriv c t), by simpa using hc0, by simpa using h0⟩
  have hτ : Tendsto (invFunOn γ (Icc 0 1) ∘ c) (𝓝 t) (𝓝 a) := by
    have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> simp
    have h3 := Port.continuousOn_invFunOn isCompact_Icc hγ hinj (γ a) ⟨a, haI, rfl⟩
    rw [ContinuousWithinAt, hinj.leftInvOn_invFunOn haI, ← h] at h3
    exact h3.comp (tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt, hev⟩)
  have key : ∀ {f : ℝ → V} {x : ℝ}, DifferentiableAt ℝ f x → ℓ (deriv f x) ≠ 0 →
      ∀ᶠ y in 𝓝 x, SignType.sign (ℓ (deriv f x) * (ℓ (f y) - ℓ (f x))) = SignType.sign (y - x) := by
    intro f x hf hx
    have hd : HasDerivAt (fun y => ℓ (deriv f x) * (ℓ (f y) - ℓ (f x)))
        (ℓ (deriv f x) * ℓ (deriv f x)) x :=
      ((ℓ.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).sub_const _).const_mul _
    exact eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv ▸ mul_self_pos.2 hx) (by simp)
  have hs := (key hc h1).and ((hτ.eventually (key hγa h2)).and hev)
  obtain ⟨u, ⟨hu1, hu2, hu⟩, hut : t < u⟩ :=
    ((hs.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi t))).exists
  obtain ⟨v, ⟨hv1, hv2, hv⟩, hvt : v < t⟩ :=
    ((hs.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio t))).exists
  rw [sign_pos (sub_pos.2 hut), sign_eq_one_iff] at hu1
  rw [sign_neg (sub_neg.2 hvt), sign_eq_neg_one_iff] at hv1
  simp only [comp_apply, invFunOn_eq hu, invFunOn_eq hv, ← h] at hu2 hv2
  have hne : ℓ (deriv γ a) * (ℓ (c u) - ℓ (c t)) * (ℓ (deriv c t) * (ℓ (c v) - ℓ (c t))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (right_ne_zero_of_mul hu1.ne')) hv1.ne
  have hu3 := invFunOn_mem hu
  have hv3 := invFunOn_mem hv
  rcases ha with rfl | rfl
  · have hu4 := sign_nonneg_iff.1 (hu2.symm ▸ sign_nonneg_iff.2 (sub_nonneg.2 hu3.1))
    have hv4 := sign_nonneg_iff.1 (hv2.symm ▸ sign_nonneg_iff.2 (sub_nonneg.2 hv3.1))
    exact hne (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hu4 hv1.le)
      (by linarith [mul_nonneg hv4 hu1.le]))
  · have hu4 := sign_nonpos_iff.1 (hu2.symm ▸ sign_nonpos_iff.2 (sub_nonpos.2 hu3.2))
    have hv4 := sign_nonpos_iff.1 (hv2.symm ▸ sign_nonpos_iff.2 (sub_nonpos.2 hv3.2))
    exact hne (le_antisymm (by linarith [mul_nonpos_of_nonpos_of_nonneg hv4 hu1.le])
      (mul_nonneg_of_nonpos_of_nonpos hu4 hv1.le))

end Published2.Links.Analysis
