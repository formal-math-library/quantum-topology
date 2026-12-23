/-
The clauses on paths of charts, assembled.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartIsotopy
import Canon.Lemmas.FloerLinks.Ball.ChartPaths
import Canon.Lemmas.FloerLinks.Ball.Comparison

/-!
# Charts of a linked ball are joined by paths

## Main results

* `FloerLinks.Ball.hasChartPaths`: any two charts are joined by a path of charts, along which
  the link moves by an isotopy with a track.
-/

open FoamCat

namespace FloerLinks.Ball

/-- **Charts are joined by paths, along which the link moves by an isotopy with a track.** -/
theorem hasChartPaths : HasChartPaths := fun _ c c' =>
  ⟨exists_chartPath c c', fun _ _ hp => ⟨(exists_isotopy_of_chartPath hp).1,
    fun φ _ => (exists_isotopy_of_chartPath hp).2 φ⟩⟩

end FloerLinks.Ball
