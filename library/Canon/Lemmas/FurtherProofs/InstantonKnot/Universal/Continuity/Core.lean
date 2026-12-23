/-
Forms on spaces of sections are continuous.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SmoothLimit
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Sections which converge with all derivatives

The definition and its lemmas are in `Universal/SmoothLimit.lean`:

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothLimit`: the sections `A i` converge to `B`
  with all derivatives, uniformly on compact sets.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.continuousOn_orderSize`: the
  derivatives of a smooth family are continuous in the parameter and the point.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.isSmoothLimit`: smooth families are
  continuous in the parameter.
-/
