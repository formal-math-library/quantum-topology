/-
Smooth dependence on the parameter of an embedded closed curve.
-/
import Canon.Lemmas.Tangle.MorsePieces.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Round

/-!
# The parameter of a point that moves on a closed curve

A point that moves smoothly on an embedded closed curve of period `2π` has, up to whole turns, a
parameter that moves smoothly: whatever is smooth and periodic in the parameter is smooth in the
moving point.

## Main results

* `Knot.contDiff_comp_curveParameter`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter

namespace Knot

variable {E X F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `γ` be an embedded closed curve of period `2π` and `θ` parameters for which `x ↦ γ (θ x)`
is smooth.  Then `x ↦ G (x, θ x)` is smooth for every smooth `G` of period `2π` in the
parameter. -/
theorem contDiff_comp_curveParameter {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) {θ : X → ℝ}
    (hθ : ContDiff ℝ ∞ fun x => γ (θ x)) {G : X × ℝ → F} (hG : ContDiff ℝ ∞ G)
    (hGper : ∀ x, Function.Periodic (fun t => G (x, t)) (2 * Real.pi)) :
    ContDiff ℝ ∞ fun x => G (x, θ x) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  set t₀ := θ x₀
  set v := deriv γ t₀
  have hu : ContDiff ℝ ∞ fun t => ⟪v, γ t⟫ := contDiff_const.inner ℝ hγ
  have hu0 : deriv (fun t => ⟪v, γ t⟫) t₀ ≠ 0 := by
    have h : HasDerivAt (fun t => ⟪v, γ t⟫) ⟪v, v⟫ t₀ := by
      have hv : HasDerivAt γ v t₀ := (hγ.differentiable (by simp) t₀).hasDerivAt
      simpa using (hasDerivAt_const t₀ v).inner ℝ hv
    rw [h.deriv]
    exact inner_self_ne_zero.2 (hd t₀)
  obtain ⟨σ, p, q, hσ, hp, hpt, htq, hq, hinv, -, -, -, -⟩ :=
    MorsePieces.exists_localInverse hu hu0 Real.pi_pos
  set K := Icc (t₀ - Real.pi) (t₀ + Real.pi) \ Ioo p q
  have hK : IsCompact (γ '' K) :=
    (isCompact_Icc.diff isOpen_Ioo).image hγ.continuous
  have hnot : γ t₀ ∉ γ '' K := by
    rintro ⟨t, ⟨ht, hnb⟩, e⟩
    obtain ⟨k, hk⟩ := hinj t t₀ e
    have hlt : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    exact hnb (by simp [show t = t₀ by simpa [sub_eq_zero] using hk, hpt, htq])
  have hev : ∀ᶠ x in 𝓝 x₀, γ (θ x) ∉ γ '' K :=
    hθ.continuous.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hnot)
  have heq : (fun x => G (x, θ x)) =ᶠ[𝓝 x₀] fun x => G (x, σ ⟪v, γ (θ x)⟫) := by
    filter_upwards [hev] with x hx
    have hpi := Real.two_pi_pos
    set k : ℤ := -round ((θ x - t₀) / (2 * Real.pi))
    have hk : |θ x + k * (2 * Real.pi) - t₀| ≤ Real.pi := by
      have h := abs_sub_round ((θ x - t₀) / (2 * Real.pi))
      have he : θ x + k * (2 * Real.pi) - t₀ = ((θ x - t₀) / (2 * Real.pi) -
          (round ((θ x - t₀) / (2 * Real.pi)) : ℤ)) * (2 * Real.pi) := by
        simp only [k, Int.cast_neg]
        field_simp
        ring
      rw [he, abs_mul, abs_of_pos hpi]
      nlinarith
    have hγk : γ (θ x + k * (2 * Real.pi)) = γ (θ x) := hper.int_mul k (θ x)
    have hb : θ x + k * (2 * Real.pi) ∈ Ioo p q := by
      by_contra hn
      exact hx ⟨_, ⟨⟨by linarith [(abs_le.1 hk).1], by linarith [(abs_le.1 hk).2]⟩, hn⟩, hγk⟩
    have h := hinv _ (Ioo_subset_Icc_self hb)
    simp only [hγk] at h
    rw [h]
    exact ((hGper x).int_mul k (θ x)).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact (hG.comp (contDiff_id.prodMk (hσ.comp (contDiff_const.inner ℝ hθ)))).contDiffAt

end Knot
