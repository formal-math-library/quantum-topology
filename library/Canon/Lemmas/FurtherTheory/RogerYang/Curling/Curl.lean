/-
Curls and one-way Reidemeister moves I.
-/
import Canon.Lemmas.Teichmuller.CutLoop
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Curls

A curl of a closed curve or an arc of a punctured surface is a part of it that runs from a crossing
back to this crossing and can be shrunk to a point.  The one-way Reidemeister move I of Roger and
Yang takes a curl off.

## Main definitions

* `FurtherTheory.RogerYang.IsNullPart ι k s t`: a part of a curve is closed and null-homotopic.
* `FurtherTheory.RogerYang.loopCurl ι`, `FurtherTheory.RogerYang.arcCurl ι`: one-way moves I.
* `FurtherTheory.RogerYang.maxMoves r k`: the greatest number of moves one after another.
-/

open Set Teichmuller

noncomputable section

namespace FurtherTheory.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S]

/-- The part of the curve `k` between the times `s` and `t` is a closed curve of the punctured
surface `S` that is null-homotopic there. -/
def IsNullPart (ι : S → Sbar) (k : ℝ → Sbar) (s t : ℝ) : Prop :=
  ∃ β : C(AddCircle (1 : ℝ), S), β.Nullhomotopic ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ι (β u) = k (s + u * (t - s))

/-- **The one-way Reidemeister move I for closed curves** of period one.  It takes off a curl: a
part of the curve, shorter than a period, that is closed and null-homotopic. -/
def loopCurl (ι : S → Sbar) : SetRel (ℝ → Sbar) (ℝ → Sbar) :=
  {k | ∃ s t, s < t ∧ t < s + 1 ∧ IsNullPart ι k.1 s t ∧ k.2 = cutLoop k.1 s t}

/-- **The one-way Reidemeister move I for arcs** over `[0, 1]`.  It takes off a curl: a part of the
arc that is closed and null-homotopic. -/
def arcCurl (ι : S → Sbar) : SetRel (ℝ → Sbar) (ℝ → Sbar) :=
  {k | ∃ s t, 0 < s ∧ s < t ∧ t < 1 ∧ IsNullPart ι k.1 s t ∧ k.2 = cutArc k.1 s t}

/-- The greatest number of moves of the kind `r` that can be made one after another from `k` on.
For the curls of curves in general position there is such a number; if there were none, it would be
`0` here. -/
def maxMoves {α : Type*} (r : SetRel α α) (k : α) : ℕ :=
  sSup {n | ∃ p : RelSeries r, p.head = k ∧ p.length = n}

end FurtherTheory.RogerYang
