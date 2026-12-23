/-
Subsequences of solutions which converge after gauge transformations, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Convergence

/-!
# Convergent subsequences of solutions over orbifolds

Let the fields of a sequence of solutions come close to that of a solution along a filter, after
gauge transformations.  Then a subsequence converges after gauge transformations.

## Main result

* `FurtherProofs.Orbifold.Problem.SolutionSpace.exists_strictMono_tendsto_smul`
-/

open scoped ENNReal Topology
open Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.Problem.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [Zero Φ] {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))}
  [P.IsInvariant K]

/-- **A subsequence converges after gauge transformations** if the fields come close to the limit
along a filter. -/
theorem exists_strictMono_tendsto_smul {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {y : ℕ → P.SolutionSpace K} {z : P.SolutionSpace K}
    (hy : Tendsto (fun n => (y n).parameter) l (𝓝 z.parameter))
    (h : ∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (y n).field) z.field δ) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → F.boundedGaugeGroup), StrictMono φ ∧
      Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z) := by
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently (P := fun i n =>
    dist (y n).parameter z.parameter < 1 / (i + 1) ∧ ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (y n).field) z.field (i + 1)⁻¹) fun i =>
        ((Metric.tendsto_nhds.1 hy _ Nat.one_div_pos_of_nat).and (h _ (by simp))).frequently
          |>.filter_mono hl
  obtain ⟨g, hg⟩ := exists_tendsto_smul (y := y ∘ φ) (z := z)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h1 n).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat)) fun δ hδ => by
    obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    filter_upwards [eventually_ge_atTop i] with n hn
    refine (h1 n).2.imp fun g hg => ⟨hg.1, hg.2.mono subset_rfl (le_trans ?_ hi.le)⟩
    exact ENNReal.inv_le_inv.2 ((Nat.cast_le.2 hn).trans le_self_add)
  exact ⟨φ, g, hφ, hg⟩

end FurtherProofs.Orbifold.Problem.SolutionSpace
