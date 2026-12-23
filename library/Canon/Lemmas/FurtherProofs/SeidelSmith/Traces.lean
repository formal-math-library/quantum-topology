import Canon.SymplecticKhovanov.Braid

/-!
# The configurations of a motion that may be renumbered

A path of unordered configurations is compared with the sets of points of a motion, which may
change the numbering of its points at some times.  For a continuous motion the path is its trace.

## Main definition

* `SeidelSmith.HasTrace`
-/

open Set SymplecticKhovanov

namespace SeidelSmith

variable {m : ℕ} {a b : UnorderedConfigurationSpace (Fin m) ℂ} {γ : ℝ → Fin m → ℂ} {p : Path a b}

/-- At every time the configuration of the path `p` is the set of the points of the motion `γ`,
which need not be continuous as a motion of numbered points. -/
def HasTrace (γ : ℝ → Fin m → ℂ) (p : Path a b) : Prop :=
  ∀ s : unitInterval, IsConfigurationOf (γ s) (p s)

/-- A continuous motion traces the path of its sets of points. -/
theorem HasTrace.isTraceOf (h : HasTrace γ p) (hc : ContinuousOn γ (Icc 0 1)) : IsTraceOf γ p :=
  ⟨hc, h⟩

/-- The trace of a motion consists of its sets of points. -/
theorem _root_.SymplecticKhovanov.IsTraceOf.hasTrace (h : IsTraceOf γ p) : HasTrace γ p :=
  h.2

end SeidelSmith
