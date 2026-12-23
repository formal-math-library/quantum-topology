/-
Paths which are parallel at many times.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parallel paths

At many times one path in a space with an inner product is a multiple of another one, and the factor
is constant to first order there.  Then it is a constant multiple.

## Main result

* `FurtherProofs.Orbifold.exists_forall_eq_smul`
-/

open Set Filter
open scoped Topology RealInnerProductSpace

namespace FurtherProofs.Orbifold

/-- **Paths which are parallel at many times** with a factor which is constant to first order there
are constant multiples of each other. -/
theorem exists_forall_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ → E} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {J : Set ℝ} (hJ : IsOpen J)
    (hJ' : IsPreconnected J) (h0 : ∀ t ∈ J, u t ≠ 0) {p : ℝ → Prop}
    (hp : ∀ t ∈ J, ∃ᶠ s in 𝓝 t, p s) (h1 : ∀ t ∈ J, p t → ∃ c : ℝ, v t = c • u t)
    (h2 : ∀ t ∈ J, p t → ∀ q : ℝ → ℝ, ContDiffAt ℝ 1 q t → (∀ᶠ s in 𝓝 t, v s = q s • u s) →
      deriv q t = 0) : ∃ c : ℝ, ∀ t ∈ J, v t = c • u t := by
  have hJp {t : ℝ} (ht : t ∈ J) := (hp t ht).and_eventually (hJ.mem_nhds ht)
  let q : ℝ → ℝ := fun t => ⟪u t, v t⟫ / ⟪u t, u t⟫
  have hq {t : ℝ} (ht : t ∈ J) : ContDiffAt ℝ 1 q t :=
    (hu.inner ℝ hv).contDiffAt.div (hu.inner ℝ hu).contDiffAt (inner_self_ne_zero.2 (h0 t ht))
  have h3 {t : ℝ} (ht : t ∈ J) : v t = q t • u t := by
    refine tendsto_nhds_unique_of_frequently_eq hv.continuous.continuousAt
      ((hq ht).continuousAt.smul hu.continuous.continuousAt) ((hJp ht).mono fun s ⟨hps, hs⟩ => ?_)
    obtain ⟨c, hc⟩ := h1 s hs hps
    have h4 : q s = c := by
      simp only [q, hc, inner_smul_right]
      exact mul_div_cancel_right₀ _ (inner_self_ne_zero.2 (h0 s hs))
    exact hc.trans (congrArg (· • u s) h4.symm)
  obtain ⟨c, hc⟩ := hJ.exists_is_const_of_deriv_eq_zero hJ'
    (fun t ht => ((hq ht).differentiableAt one_ne_zero).differentiableWithinAt) fun t ht =>
      tendsto_nhds_unique_of_frequently_eq ((ContDiffOn.continuousOn_deriv_of_isOpen
        (fun t ht => (hq ht).contDiffWithinAt) hJ le_rfl).continuousAt (hJ.mem_nhds ht))
        tendsto_const_nhds ((hJp ht).mono fun s ⟨hps, hs⟩ =>
          h2 s hs hps q (hq hs) (mem_of_superset (hJ.mem_nhds hs) fun t ht => h3 ht))
  exact ⟨c, fun t ht => hc t ht ▸ h3 ht⟩

end FurtherProofs.Orbifold
