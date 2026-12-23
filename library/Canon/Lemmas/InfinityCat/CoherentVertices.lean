import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# Vertices of coherent nerves

A simplicial functor on the thickening of a point is determined by its one value, so every vertex
of a coherent nerve is the vertex of an object.

## Main results

* `CoherentNerve.eq_vertexOf_obj`, `CoherentNerve.exists_eq_vertexOf`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A vertex of a coherent nerve is the vertex of its value. -/
theorem eq_vertexOf_obj (v : (SimplicialNerve C) _⦋0⦌) : v = vertexOf (v.obj ⟨⟨0⟩⟩) := by
  have : Subsingleton (ULift.{v} (Fin 1)) := ⟨fun a b => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => ?_
  obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : w = Chains.id _ d := Chains.ext fun k => by
    rw [Chains.id_obj]
    ext z
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim ⟨0⟩ z ▸ (w.obj k).left⟩
  exact (congrArg (fun z => (⟨_, _, z⟩ : Σ A B : C, (sHom A B).obj d))
    (map_app_id v _ d)).trans (vertexOf_sigma _ _ _ (Chains.id _ d)).symm

/-- Every vertex of a coherent nerve is the vertex of an object. -/
theorem exists_eq_vertexOf (v : (SimplicialNerve C) _⦋0⦌) : ∃ m : C, v = vertexOf m :=
  ⟨_, eq_vertexOf_obj v⟩

end CoherentNerve
