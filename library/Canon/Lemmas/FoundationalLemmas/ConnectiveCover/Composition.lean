import Canon.AlgebraicTopology.StableHomotopy.ConnectiveCover
import Canon.Lemmas.StableHomotopy.Basic

/-!
# Covers of covers

A cover at the level `k` of a cover at a level `l ≤ k` is a cover at the level `k`: the covers
`p≥k E → p≥l E → E` of a spectrum form a tower.

## Main results

* `FoundationalLemmas.ConnectiveCover.isConnectiveCover_comp`
-/

universe u

open CategoryTheory SequentialSpectrum

namespace FoundationalLemmas.ConnectiveCover

variable {X E E' : SequentialSpectrum.{u}} {k l : ℤ}

/-- A cover at the level `k` of a cover at a level `l ≤ k` is a cover at the level `k`. -/
theorem isConnectiveCover_comp {f : X ⟶ E'} {g : E' ⟶ E} (hf : IsConnectiveCover k f)
    (hg : IsConnectiveCover l g) (hlk : l ≤ k) : IsConnectiveCover k (f ≫ g) := by
  refine ⟨hf.subsingleton_homotopyGroup, fun i hi => ?_⟩
  convert (hg.bijective_homotopyGroupMap i (hlk.trans hi)).comp
    (hf.bijective_homotopyGroupMap i hi) using 1
  exact funext fun z => Hom.homotopyGroupMap_comp f g i z

end FoundationalLemmas.ConnectiveCover
