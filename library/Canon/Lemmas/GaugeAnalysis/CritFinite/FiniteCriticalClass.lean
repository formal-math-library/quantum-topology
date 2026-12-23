/-
Compactness and isolation of critical connections give finitely many critical classes.
-/
import Mathlib.Topology.UniformSpace.UniformConvergence
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.CritFinite.Patch
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver

/-!
# Finitely many critical classes

Suppose that of every sequence of critical points a subsequence is, up to isomorphism, a sequence
of connections on one marked bundle converging uniformly on patches to a critical connection, and
that such a sequence is eventually gauge equivalent to its limit when the limit is non-degenerate.
The perturbation of Floer data is good, so every limit is non-degenerate and there are only
finitely many classes.

## Main definitions

* `GaugeAnalysis.HasCriticalLimits`, `GaugeAnalysis.HasIsolatedCritical`.

## Main results

* `GaugeAnalysis.finite_criticalClass`: finiteness.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M}

/-- Of every sequence of critical points a subsequence is, up to isomorphism, a sequence of
connections on one marked bundle that converges uniformly on the patches to a critical one. -/
def HasCriticalLimits (a : FloerData I S U w) (s : Set (Patch a.atlas)) : Prop :=
  ∀ c : ℕ → a.CriticalPoint, ∃ (φ : ℕ → ℕ) (Q : BifoldBundle a.atlas)
    (L : SpinLift Q (U \ (S ∪ w))) (hL : L.IsMarking U w) (B : FrameOneForm a.atlas)
    (B' : ℕ → FrameOneForm a.atlas)
    (hB' : ∀ n, B' n ∈ criticalForms a.metric a.perturbation L),
    StrictMono φ ∧ B ∈ criticalForms a.metric a.perturbation L ∧
      (∀ n, (Quot.mk _ ⟨⟨Q, B' n, (hB' n).1, L, hL⟩, hB' n⟩ : a.CriticalClass) =
        Quot.mk _ (c (φ n))) ∧
      ∀ p ∈ s, ∀ μ, ∀ r < 1,
        TendstoUniformlyOn (fun n => p.pullForm (B' n) μ) (p.pullForm B μ) atTop (cube 3 r)

/-- Critical connections of one marked bundle that converge uniformly on the patches to a
non-degenerate one are eventually carried to it by gauge transformations of determinant one. -/
def HasIsolatedCritical (a : FloerData I S U w) (s : Set (Patch a.atlas)) : Prop :=
  ∀ (Q : BifoldBundle a.atlas) (L : SpinLift Q (U \ (S ∪ w))), L.IsMarking U w →
    ∀ (B : FrameOneForm a.atlas) (B' : ℕ → FrameOneForm a.atlas),
    B ∈ criticalForms a.metric a.perturbation L →
    IsNondegenerate a.metric a.perturbation L B →
    (∀ n, B' n ∈ criticalForms a.metric a.perturbation L) →
    (∀ p ∈ s, ∀ μ, ∀ r < 1,
      TendstoUniformlyOn (fun n => p.pullForm (B' n) μ) (p.pullForm B μ) atTop (cube 3 r)) →
    ∀ᶠ n in atTop, ∃ τ, Q.IsBundleIso Q τ ∧ Carries τ B (B' n) ∧
      L.IsCompatible L (U \ (S ∪ w)) τ

/-- **There are finitely many critical classes** where critical connections have limits and
non-degenerate ones are isolated. -/
theorem finite_criticalClass {a : FloerData I S U w} {s : Set (Patch a.atlas)}
    (hlim : HasCriticalLimits a s) (hiso : HasIsolatedCritical a s) : Finite a.CriticalClass := by
  refine not_infinite_iff_finite.1 fun hinf => ?_
  have e := Infinite.natEmbedding a.CriticalClass
  obtain ⟨φ, Q, L, hL, B, B', hB', hφ, hB, hclass, htend⟩ := hlim fun n => (e n).out
  have hnd := (Supplements.isGoodOver a.isGood ⟨Q, B, hB.1, L, hL⟩ hB).1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hiso Q L hL B B' hB hnd hB' htend)
  have h : ∀ n ≥ N, e (φ n) = Quot.mk _ ⟨⟨Q, B, hB.1, L, hL⟩, hB⟩ := fun n hn => by
    obtain ⟨τ, hτ, hc, hcomp⟩ := hN n hn
    rw [← Quot.out_eq (e (φ n))]
    exact ((hclass n).symm).trans (Quot.sound ⟨τ, hτ, hc, hcomp⟩).symm
  exact absurd (hφ.injective (e.injective ((h N le_rfl).trans (h (N + 1) N.le_succ).symm)))
    N.lt_succ_self.ne

end GaugeAnalysis
