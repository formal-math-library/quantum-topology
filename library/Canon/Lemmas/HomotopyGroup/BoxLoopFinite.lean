import Canon.Lemmas.HomotopyGroup.BoxLoopRegular
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.DiscreteSubset

/-!
# The zeros of a regular pair are finite in number

Let `(A, q)` be an admissible pair: `A` is a closed subset of the unit cube of `ℝ^k` and
`q : ℝ^k → ℝ^k` is continuous.  If the pair is regular, so that `q` is differentiable with an
invertible derivative at each of its zeros in `A`, then every such zero is isolated among the
zeros of `q`.  The set of zeros of `q` in `A` is closed in the cube, hence compact, and a compact
set of isolated points is finite.

## Main results

* `BoxLoop.IsRegular.eventually_ne`: near a zero of a regular pair the map has no other zero.
* `BoxLoop.isCompact_zeros`: the zeros of an admissible pair form a compact set.
* `BoxLoop.finite_zeros`: a regular admissible pair has finitely many zeros.
-/

open Set Filter
open scoped Topology

namespace BoxLoop

variable {k : ℕ} {A : Set (Fin k → ℝ)} {q : (Fin k → ℝ) → Fin k → ℝ}

/-- A zero in `A` of a regular pair `(A, q)` is isolated among the zeros of `q`: the map `q`
does not vanish at the other points of a neighbourhood of it. -/
theorem IsRegular.eventually_ne (hreg : IsRegular A q) {z : Fin k → ℝ} (hz : z ∈ A)
    (hq : q z = 0) : ∀ᶠ w in 𝓝[≠] z, q w ≠ 0 := by
  obtain ⟨D, hD, hdet⟩ := hreg z hz hq
  have hanti : ∃ C, AntilipschitzWith C D :=
    ⟨_, fun v w => by
      simpa only [ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply] using
        (D.toContinuousLinearEquivOfDetNeZero hdet).antilipschitz v w⟩
  exact hD.eventually_ne hanti

/-- The zeros in `A` of an admissible pair `(A, q)` form a compact set: a closed subset of the
unit cube. -/
theorem isCompact_zeros (h : IsAdmissible A q) : IsCompact (A ∩ q ⁻¹' {0}) :=
  (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1)).of_isClosed_subset
    (h.isClosed.inter (isClosed_singleton.preimage h.continuous))
    (inter_subset_left.trans h.subset)

/-- **Finiteness.** A regular admissible pair `(A, q)` has only finitely many zeros in `A`: they
form a compact set each point of which is isolated. -/
theorem finite_zeros (h : IsAdmissible A q) (hreg : IsRegular A q) : (A ∩ q ⁻¹' {0}).Finite := by
  refine (isCompact_zeros h).finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  rw [← disjoint_iff, disjoint_principal_right]
  filter_upwards [hreg.eventually_ne hz.1 hz.2] with w hw hmem
  exact hw hmem.2

end BoxLoop
