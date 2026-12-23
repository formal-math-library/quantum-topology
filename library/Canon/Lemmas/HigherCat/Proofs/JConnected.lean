/-
Connected n-fold Segal spaces, as diagrams that are weakly equivalent to the point.
-/
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.Contractible

/-!
# Connected n-fold Segal spaces

An n-fold Segal space `X` is `j`-connected when `X_{1, …, 1, 0, •, …, •}`, with `j` ones, is weakly
equivalent to the point, a constant diagram: the two are joined by levelwise weak homotopy
equivalences.

## Main results

* `HigherCat.isJConnected_iff_eqvGen`: **connectedness** is this weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ}

/-- **An n-uple simplicial space `X` is `j`-connected** exactly when `X_{1, …, 1, 0, •, …, •}`, with
`j` ones, is weakly equivalent to the point, viewed as a constant diagram: levelwise weak homotopy
equivalences in either direction join the two. -/
theorem isJConnected_iff_eqvGen (j : Fin n) (X : NUpleSimplicialSpace.{u} n) : IsJConnected j X ↔
    Relation.EqvGen (fun Y Z : NUpleSimplicialSpace.{u} n => ∃ f : Y ⟶ Z, ∀ K,
      IsWeakEquivalence (f.app K)) ((freezeFunctor j fun _ => ⦋1⦌).op ⋙ X)
        ((Functor.const _).obj (𝟙_ SSet)) := by
  refine ⟨fun h => .rel _ _ ⟨{ app K := toUnit _ }, fun K => h j rfl K.unop⟩, fun h i hi k => ?_⟩
  obtain rfl := Fin.ext hi
  have e : Equivalence fun Y Z : NUpleSimplicialSpace.{u} n => ∀ K,
      IsWeakEquivalence (toUnit (Y.obj K)) ↔ IsWeakEquivalence (toUnit (Z.obj K)) :=
    ⟨fun _ _ => .rfl, fun h K => (h K).symm, fun h h' K => (h K).trans (h' K)⟩
  have h' := e.eqvGen_iff.1 (h.mono fun _ _ ⟨_, hf⟩ K => isWeakEquivalence_toUnit_iff (hf K))
  exact (h' (op k)).2 (toUnit_unit (C := SSet) ▸ isWeakEquivalence_id _)

end HigherCat
