/-
Indicial roots at a knot from solutions with values in the Lie algebra.
-/
import Canon.FurtherNotions.NahmPole.KnotIndicialRoot

/-!
# Real solutions at a knot

The solutions behind the indicial roots at a knot take values in the complexified Lie algebra.
Those with values in the Lie algebra itself are among them.

## Main result

* `FurtherNotions.NahmPole.isKnotIndicialRoot_ofReal`: the degree of a homogeneous solution with values
  in the Lie algebra is an indicial root.
-/

open KapustinWitten Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

namespace FurtherNotions.NahmPole

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {A Φ a ϕ : Coord → Fin 4 → Matrix n n ℂ} {γ : ℝ}

/-- The degree of a homogeneous solution with values in the Lie algebra is an indicial root. -/
theorem isKnotIndicialRoot_ofReal (hM : IsModelKnotSolution G t H A Φ)
    (hne : ∃ z : Coord, 0 < z 3 ∧ (a z, ϕ z) ≠ 0)
    (h : ∀ z : Coord, 0 < z 3 → ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ ϕ z ∧
      (∀ μ, a z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
        ϕ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      jetLinearization 1 0 (A z) (Φ z) (jet a z, jet ϕ z) = 0 ∧
      (∀ r : ℝ, a (Function.update z 0 r) = a z ∧ ϕ (Function.update z 0 r) = ϕ z) ∧
      ∀ c : ℝ, 0 < c → a (c • z) = c ^ γ • a z ∧ ϕ (c • z) = c ^ γ • ϕ z)
    (hb : ∀ z : Coord, z 3 = 0 → ![z 1, z 2] ≠ 0 →
      ∃ C : ℝ, ∀ᶠ w in 𝓝[{w | 0 < w 3}] z, ‖a w‖ ≤ C ∧ ‖ϕ w‖ ≤ C) :
    IsKnotIndicialRoot G t H A Φ γ := by
  have hle := Submodule.span_subset_span ℝ ℂ (Gauge.lieAlgebra G)
  refine ⟨hM, a, ϕ, hne, fun z hz => ?_, hb⟩
  obtain ⟨ha, hϕ, hmem, heq, hinv, hdeg⟩ := h z hz
  refine ⟨ha, hϕ, fun μ => (hmem μ).imp (@hle _) (@hle _), heq, hinv, fun c hc => ?_⟩
  simpa only [← Complex.ofReal_cpow hc.le, Complex.coe_smul] using hdeg c hc

end FurtherNotions.NahmPole
