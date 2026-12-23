/-
The curling number of a generalized curve.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.Curl
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneCurves

/-!
# The curling number

The curling number of a closed curve or an arc is the greatest number of one-way Reidemeister moves
I, and one more for a null-homotopic closed curve.  The curling number of a generalized curve is the
sum over its components.

No isotopy is made between two moves.  Otherwise there would be no greatest number, as an isotopy
can make two curls that turn in opposite directions.

## Main definition

* `FurtherTheory.RogerYang.Multicurve.curlingNumber ι γ`
-/

open scoped Manifold

noncomputable section

namespace FurtherTheory.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] {V : Set Sbar}

open Classical in
/-- **The curling number** of the generalized curve `γ`: the sum over its closed curves and arcs of
the greatest numbers of one-way Reidemeister moves I, and one more for every closed curve that is
null-homotopic in the punctured surface. -/
def Multicurve.curlingNumber (ι : S → Sbar) (γ : Multicurve V) : ℕ :=
  (∑ i, (maxMoves (loopCurl ι) (γ.curve (.inl i)) +
    if IsNullPart ι (γ.curve (.inl i)) 0 1 then 1 else 0)) +
  ∑ i, maxMoves (arcCurl ι) (γ.curve (.inr i))

end FurtherTheory.RogerYang
