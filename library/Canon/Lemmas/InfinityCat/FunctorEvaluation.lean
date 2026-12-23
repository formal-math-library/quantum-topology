import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Functors to a cocomplete infinity-category, and their values

For a cocomplete quasicategory `E` the quasicategory `Fun(J, E)` is cocomplete and evaluation at
each vertex preserves small colimits.

## Main results

* `InfinityCat.exists_isColimitCocone_functors`: `Fun(J, E)` is cocomplete.
* `InfinityCat.preservesSmallColimits_evalAt`: evaluations preserve small colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J E : SSet.{u}} [Quasicategory E]

/-- Quasicategories of functors to a cocomplete quasicategory are cocomplete. -/
theorem exists_isColimitCocone_functors (hE : IsCocomplete.{w} E) (K : SSet.{u})
    (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ (ihom J).obj E) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  obtain ⟨h, x, hp, hh, -⟩ := exists_isColimitCocone_evalAt p fun k =>
    hasColimitsOfShape_of_isCocomplete hE hK (p ≫ SSet.evalAt E k)
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.1
  rw [← hc, ← ha] at hh
  exact ⟨c, hh.sset⟩

/-- Evaluation of functors at a vertex preserves small colimits. -/
theorem preservesSmallColimits_evalAt (hE : IsCocomplete.{w} E) (j : J _⦋0⦌) :
    PreservesSmallColimits.{w} (SSet.evalAt E j : (ihom J).obj E ⟶ E) :=
  (preservesSmallColimits_iff _).2 fun _ hK _ _ hh => hh.evalAt
    (fun _ => hasColimitsOfShape_of_isCocomplete hE hK _) j

end InfinityCat
