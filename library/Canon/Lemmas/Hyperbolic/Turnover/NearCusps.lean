/-
Blocks with cosines near one are nondegenerate.
-/
import Canon.Lemmas.Hyperbolic.Turnover.Block
import Mathlib.Analysis.Complex.Basic

/-!
# Nondegenerate blocks near cusps

When all cosines are near `1` the real Gram determinant of the triangle `01, 02, 12` of a block
is near `-16` and the Gram determinant of its first two axes is near `-4`.

## Main results

* `Hyperbolic.Turnover.exists_radius_nondegenerate`.
-/

open Matrix Filter Topology

noncomputable section

namespace Hyperbolic

namespace Turnover

/-- The real Gram determinant of a block with real cosines. -/
def realBlockGram (c : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 - c 0 1 ^ 2) * (1 - c 0 2 ^ 2) * (1 - c 1 2 ^ 2) +
    2 * (c 0 1 * c 0 2 + c 0 3) * (-(c 1 2 * c 0 1 + c 1 3)) * (c 0 2 * c 1 2 + c 2 3) -
    (1 - c 0 1 ^ 2) * (c 0 2 * c 1 2 + c 2 3) ^ 2 -
    (1 - c 0 2 ^ 2) * (c 1 2 * c 0 1 + c 1 3) ^ 2 -
    (1 - c 1 2 ^ 2) * (c 0 1 * c 0 2 + c 0 3) ^ 2

/-- The Gram determinant for real cosines is real. -/
theorem blockGram_ofReal (c : Fin 4 → Fin 4 → ℝ) :
    blockGram (fun i j => (c i j : ℂ)) = (realBlockGram c : ℂ) := by
  simp [blockGram, realBlockGram]

/-- **Nondegeneracy near cusps.** -/
theorem exists_radius_nondegenerate :
    ∃ η > 0, ∀ c : Fin 4 → Fin 4 → ℝ, (∀ i j, |c i j - 1| < η) →
      realBlockGram c < 0 ∧
        (1 - c 0 1 ^ 2) * (1 - c 0 2 ^ 2) < (c 0 1 * c 0 2 + c 0 3) ^ 2 := by
  have c1 : Continuous realBlockGram := by unfold realBlockGram; fun_prop
  have c2 : Continuous fun c : Fin 4 → Fin 4 → ℝ =>
      (1 - c 0 1 ^ 2) * (1 - c 0 2 ^ 2) - (c 0 1 * c 0 2 + c 0 3) ^ 2 := by fun_prop
  have hev : ∀ᶠ c in 𝓝 (fun _ _ => (1 : ℝ) : Fin 4 → Fin 4 → ℝ), realBlockGram c < 0 ∧
      (1 - c 0 1 ^ 2) * (1 - c 0 2 ^ 2) - (c 0 1 * c 0 2 + c 0 3) ^ 2 < 0 :=
    (c1.continuousAt.eventually_lt_const (by norm_num [realBlockGram])).and
      (c2.continuousAt.eventually_lt_const (by norm_num))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η, hη, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := hball (y := c) (by simpa only [dist_pi_lt_iff hη, Real.dist_eq] using hc)
  exact ⟨h1, by linarith⟩

end Turnover

end Hyperbolic
