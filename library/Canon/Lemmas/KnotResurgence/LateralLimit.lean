import Canon.KnotResurgence.Stokes
import Canon.Lemmas.KnotResurgence.LogLaplace

/-!
# Lateral Borel sums are lateral limits

The lateral sums `s₊(f)(τ)` and `s₋(f)(τ)` are the integrals of `e^{-ζ} f̂(ζ τ)` over the rays from
`0` to `e^{iε} ∞` and to `e^{-iε} ∞`, for small `ε > 0`.  They are the lateral limits of the Borel
sums wherever they exist.
-/

open Filter
open scoped Topology

namespace PowerSeries

/-- **The lateral limit is the lateral Borel sum.**  If the integral of `e^{-ζ} f̂(ζ τ)` over the
ray from `0` to `e^{iε} ∞`, which is the Borel sum of `f` at `τ` in the direction `ε`, is `s` for
all small `ε > 0`, that is `s₊(f)(τ) = s`, then `s` is the only lateral limit from above; and
likewise from below, for small `ε < 0` and `s₋(f)(τ) = s`. -/
theorem hasLateralLimit_iff_eq_lateralSum {f : PowerSeries ℂ} {τ s : ℂ} :
    ((∀ᶠ ε in 𝓝[>] 0, HasBorelSumAlong f τ ε s) →
      ∀ s', HasLateralLimit f τ (𝓝[>] 0) s' ↔ s' = s) ∧
    ((∀ᶠ ε in 𝓝[<] 0, HasBorelSumAlong f τ ε s) →
      ∀ s', HasLateralLimit f τ (𝓝[<] 0) s' ↔ s' = s) := by
  have key (l : Filter ℝ) [l.NeBot] (h : ∀ᶠ ε in l, HasBorelSumAlong f τ ε s) (s' : ℂ) :
      HasLateralLimit f τ l s' ↔ s' = s := by
    constructor
    · refine fun h' => eq_of_norm_sub_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (norm_nonneg _))
      obtain ⟨θ, h1, h2⟩ := (h.and (h'.2 ε hε)).exists
      rw [zero_add, norm_sub_rev]
      exact (h2 s h1).le
    · rintro rfl
      exact ⟨(h.mono fun _ hθ => ⟨s', hθ⟩).frequently, fun ε hε => h.mono fun θ hθ x hx => by
        rwa [LogLaplace.sum_unique hx hθ, sub_self, norm_zero]⟩
  exact ⟨key _, key _⟩

end PowerSeries
