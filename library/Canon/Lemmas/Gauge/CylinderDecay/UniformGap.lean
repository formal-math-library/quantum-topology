/-
A gap that is uniform over the connections with small curvature, from the gap near each flat one.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Compactness

/-!
# The uniform gap

If every flat structure on the bundle is acyclic and each acyclic one has a gap for the
connections near it, then one gap serves all connections with small curvature: otherwise a
sequence of counterexamples would have a subsequence that tends to a flat structure.

## Main result

* `Gauge.CylinderDecay.Model.exists_uniform_gap`.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory

noncomputable section

namespace Gauge.CylinderDecay.Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- The square integrals of rotation and divergence of a one-form over the closed outer boxes. -/
def defect (a u : ι → Fin 3 → Coord → Fib) : ℝ :=
  ∑ γ, ((∑ i, ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖covRot (a γ) (u γ) i x‖ ^ 2) +
    ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2)

/-- The square integrals of rotation and divergence are not negative. -/
theorem defect_nonneg (a u : ι → Fin 3 → Coord → Fib) : 0 ≤ Y.defect a u :=
  Finset.sum_nonneg fun _ _ => add_nonneg
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

/-- **The uniform gap.**  With all flat structures acyclic, and a gap near each acyclic one, the
energy of a form is bounded by a multiple of the square integrals of its rotation and divergence,
for all connections with small curvature. -/
theorem exists_uniform_gap (hY : Y.HasAcyclicFlat)
    (hgap : ∀ c, Y.IsConstCocycle c → Y.IsAcyclic c →
      ∃ ε > 0, ∃ C : ℝ, ∀ (a : ι → Fin 3 → Coord → Fib) (k : ι → Coord → (Fib →L[ℝ] Fib))
        (a' : ι → Fin 3 → Coord → Fib) (u : ι → Fin 3 → Coord → Fib),
        Y.IsConn a → Y.IsForm u → (∀ γ, ContDiff ℝ ∞ (k γ)) → (∀ γ i, ContDiff ℝ ∞ (a' γ i)) →
        (∀ γ, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), IsRot (k γ x) ∧ ∀ i v,
          pd i (k γ) x v + br (a γ i x) (k γ x v) = k γ x (br (a' γ i x) v)) →
        (∀ γ i, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ‖a' γ i x‖ ≤ ε) →
        (∀ γ δ, Y.Meets γ δ → ∀ x ∈ Icc (Y.lo δ) (Y.hi δ),
          ‖Y.g γ δ (Y.τ δ γ x) ∘L k δ x - k γ (Y.τ δ γ x) ∘L c γ δ‖ ≤ ε) →
        Y.energy u ≤ C * Y.defect a u) :
    ∃ ε > 0, ∃ C : ℝ, ∀ a u, Y.IsConn a → Y.IsForm u →
      (∀ γ i, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ‖curv (a γ) i x‖ ≤ ε) →
      Y.energy u ≤ C * Y.defect a u := by
  by_contra h
  push Not at h
  choose a u ha hu hcurv hlt using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat n
  obtain ⟨φ, c, hφ, hc, ⟨f, hf⟩, k, a', hk, ha', hka, hclose⟩ :=
    Y.exists_subseq_presents a ha fun ε hε => by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (eventually_le_nhds hε)] with n hn γ i x hx
      exact (hcurv n γ i x hx).trans hn
  obtain ⟨ε, hε, C, hC⟩ := hgap c hc (hY c f hc hf)
  obtain ⟨n, ⟨h1, h2⟩, hn⟩ := ((hclose ε hε).and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop ⌈C⌉₊))).exists
  have hle := hC (a (φ n)) (k n) (a' n) (u (φ n)) (ha _) (hu _) (hk n) (ha' n) (hka n) h1 h2
  have hCn : C ≤ (φ n : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hn)
  exact absurd (hlt (φ n))
    (not_lt.2 (hle.trans (mul_le_mul_of_nonneg_right hCn (Y.defect_nonneg _ _))))

end Gauge.CylinderDecay.Model

end
