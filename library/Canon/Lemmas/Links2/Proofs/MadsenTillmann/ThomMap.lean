/-
The maps of disc bundles and of Thom spaces over a map of base spaces.
-/
import Canon.CobordismProgram.BaseChange.Proofs.ThomMap
import Canon.Published2.MadsenTillmann

/-!
# Thom spaces over a map of base spaces

A map of base spaces gives a map of disc bundles and a map of Thom spaces. The maps of the program
on cobordisms are the official ones.

## Main results

* `Published2.Links.MadsenTillmann.discMap_eq`: the maps of disc bundles are equal.
* `Published2.Links.MadsenTillmann.thomMap_eq`: the maps of Thom spaces are equal.
-/

namespace Published2.Links.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (f : C(Y, X)) (n : ℕ)

/-- The two maps of disc bundles over a map of base spaces are equal. -/
theorem discMap_eq : CobordismProgram.MadsenTillmann.discMap θ f n =
    Published2.MadsenTillmann.discMap θ f n :=
  rfl

/-- The two maps of Thom spaces over a map of base spaces are equal. -/
theorem thomMap_eq : CobordismProgram.MadsenTillmann.thomMap θ f n =
    Published2.MadsenTillmann.thomMap θ f n :=
  ContinuousMap.ext (Quot.ind fun a => by cases a <;> rfl)

end Published2.Links.MadsenTillmann
