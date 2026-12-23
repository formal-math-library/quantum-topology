import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps

/-!
# A kept colour has the clusters of its input

Labels that an operation sends to one cluster come from one cluster.  So the labels of a kept
colour lie in one cluster exactly when those of its input do: no clusters are merged.

## Main results

* `LanglandsTheory.HeckeSteps.isKeptColour_iff`: the clusters correspond in both directions.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace LanglandsTheory.HeckeSteps

variable {X Y : HeckeActionOperad.{w}}

/-- **A kept colour has the clusters of its input**: two of its labels lie in one cluster if and
only if the labels that they come from do. -/
theorem isKeptColour_iff (f : X ⟶ Y) (b : Fin Y.points.index.card) :
    IsKeptColour f b ↔ ∃ a, (∀ a', f.points.index a' = some b ↔ a' = a) ∧
      (X.points.colour a).isHecke = (Y.points.colour b).isHecke ∧
      ∃ h, Function.Bijective (f.points.label a b h) ∧
        ∀ i i', (X.points.colour a).cluster i i' ↔
          (Y.points.colour b).cluster (f.points.label a b h i) (f.points.label a b h i') :=
  ⟨fun ⟨a, ha, hk, h, hb, hc⟩ => ⟨a, ha, hk, h, hb, fun i i' =>
      ⟨hc i i', f.points.reflects a b h i i'⟩⟩,
    fun ⟨a, ha, hk, h, hb, hc⟩ => ⟨a, ha, hk, h, hb, fun i i' => (hc i i').1⟩⟩

end LanglandsTheory.HeckeSteps
