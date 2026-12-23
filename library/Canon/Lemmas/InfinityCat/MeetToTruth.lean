import Canon.Lemmas.InfinityCat.MeetFamiliesMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesFibration

/-!
# The conjunction of a family of propositions as a map of families

Finite families of propositions carry two tensor products, conjunction and disjunction.  The
functor that replaces every member of a family by the conjunction of all its members goes from
the families with conjunction to the families with disjunction and commutes with the functors
to pointed finite sets.  Forgetting a false member of a family is a coCartesian morphism for
conjunction, and its image is not coCartesian for disjunction: the conjunction of all members
becomes true when the false one is forgotten.  So a map of simplicial sets over the nerve of
pointed finite sets between two symmetric monoidal infinity-categories need not preserve the
coCartesian edges over the maps `ρ^i`.

## Main definitions and results

* `InfinityCat.MeetFam.allHold`: the functor from families of propositions with conjunction to
  families of propositions with disjunction.
* `InfinityCat.MeetFam.not_isCoCartesianEdge_allHold`: the image of the coCartesian edge that
  forgets the false member of the family `(True, False)` is not coCartesian.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace MeetFam

/-- The functor from finite families of propositions, with conjunction as tensor product, to
finite families of propositions, with disjunction as tensor product, that replaces every
member of a family by the conjunction of all its members and keeps the pointed maps of the
morphisms. -/
def allHold : MeetFam Prop ⥤ PropFam.{0} where
  obj X := PropFam.of fun _ : Fin X.card => ∀ a, X.mem a
  map {X Y} f := ⟨f.1, fun _ _ _ hX b =>
    f.2 b (le_push f.1 X.mem (y := True) (fun a _ _ => hX a) trivial)⟩

/-- The nerve of the conjunction functor is a map over the nerve of pointed finite sets. -/
theorem nerveMap_allHold_comp_proj : nerveMap allHold ≫ PropFam.proj.{0} = proj Prop :=
  rfl

/-- The pointed map from `{*, 1, 2}` to `{*, 1}` that sends `1` to `1` and `2` to the base
point, as a function: it forgets the second member of a family of two. -/
def forgetSecond : Fin 2 → Option (Fin 1) :=
  fun a => if a = 0 then some 0 else none

/-- Every point of the target of the map that forgets the second of two members has exactly
one preimage. -/
theorem existsUnique_forgetSecond (b : Fin 1) : ∃! a, forgetSecond a = some b := by
  refine ⟨0, by rw [Subsingleton.elim b 0]; rfl, fun a ha => ?_⟩
  by_contra h
  simp [forgetSecond, h] at ha

/-- The image under the conjunction functor of the coCartesian edge that forgets the false
member of the family `(True, False)` is not coCartesian: its source consists of false
propositions and its target of a true one. -/
theorem not_isCoCartesianEdge_allHold :
    ¬ IsCoCartesianEdge PropFam.proj.{0}
      ((nerveMap allHold).app _ (ComposableArrows.mk₁ (toPush forgetSecond ![True, False]))) := by
  rw [nerveMap_app_mk₁, PropFam.isCoCartesianEdge_iff]
  intro h
  obtain ⟨a, -, ha⟩ := (h (0 : Fin 1)).1 fun b =>
    le_push forgetSecond ![True, False] (y := True) (b := b) (fun a ha => by
      have h0 : a = 0 := by
        by_contra hne
        simp [forgetSecond, hne] at ha
      subst h0
      exact le_rfl) trivial
  exact ha (1 : Fin 2)

end MeetFam

end InfinityCat
