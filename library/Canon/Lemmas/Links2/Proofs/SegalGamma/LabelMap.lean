import Canon.CobordismLow.DimensionOne.Proofs.Lists.Groupoid
import Canon.Published2.SegalGamma.PartialMap

/-!
# The partial map of labels

A morphism from `⟨a⟩` to `⟨b⟩` of Segal's category is a partially defined map from `{1, …, a}` to
`{1, …, b}`. The proofs about lists of points write it as a map with values in `Option (Fin b)`,
where `none` stands for an element at which the partial map is not defined.

## Main results

* `Published2.Links.SegalGamma.labelMap_eq`: it is the official partial map.
-/

open HigherCat

namespace Published2.Links.SegalGamma

/-- **The partial maps agree**: for every morphism `f` of Segal's category the map
`CobordismLow.DimensionOne.Lists.labelMap f` of the proofs is the official partial map of `f`. -/
theorem labelMap_eq {a b : ℕ} (f : @Quiver.Hom HigherCat.SegalGamma _ a b) (i : Fin a) :
    (CobordismLow.DimensionOne.Lists.labelMap f i : Part (Fin b)) =
      Published2.SegalGamma.partialMap f i := by
  change ((finSuccEquiv b (f.hom.toFun i.succ) : Option (Fin b)) : Part (Fin b)) =
    ⟨f.hom.toFun i.succ ≠ 0, fun h => (f.hom.toFun i.succ).pred h⟩
  generalize f.hom.toFun i.succ = x
  induction x using Fin.cases with
  | zero =>
    refine Part.ext' ?_ fun h => ?_
    · simp [finSuccEquiv_zero]
    · simp [finSuccEquiv_zero] at h
  | succ j =>
    refine Part.ext' ?_ fun _ _ => ?_
    · simp [finSuccEquiv_succ]
    · simp [finSuccEquiv_succ]

end Published2.Links.SegalGamma
