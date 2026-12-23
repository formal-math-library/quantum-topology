/-
The objects and bordisms cut out of long manifolds in the proofs are the official ones.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Nerve
import Canon.Lemmas.Links2.Proofs.LongManifold.Cuts
import Canon.Published2.LongManifold.CutBordism

/-!
# Cutting long manifolds into bordisms

A family of long manifolds that is a product near its cuts is cut into objects and bordisms of the
cobordism category.  In the proofs the object at a cut is given by setting the time of a tangent
vector to that of the cut, officially by translating the vector to that time, and the two objects
are equal.  The bordisms between two cuts are equal too.

## Main results

* `Published2.Links.LongManifold.cutObj_eq`: the objects at the cuts agree.
* `Published2.Links.LongManifold.cutBordism_heq`: the bordisms between the cuts agree.
-/

open Bundle CobordismProgram HigherBord

namespace Published2.Links.LongManifold

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d p l : ℕ}
  (A : CobordismProgram.LongManifold.LongCuts F E d p l) (h : A.IsStraight)

/-- The object of the cobordism category at a cut of a long manifold in the proofs is the official
one, for all families that are products near their cuts. -/
theorem cutObj_eq (i : Fin (p + 1)) :
    A.cutObj h i = (longCutsEquiv A).cutObject (isStraight_longCutsEquiv_iff.1 h) i := by
  refine CobObj.ext rfl (Set.ext fun z => Iff.of_eq (congrArg (· ∈ A.graph) ?_))
  rw [CobordismProgram.LongManifold.graphTranslate_eq_setTime, add_sub_cancel]
  rfl

/-- Bordisms between equal objects with the same graph are equal. -/
theorem heq_of_graph_eq {A₀ A₁ B₀ B₁ : CobObj F E d l} (h₀ : A₀ = B₀) (h₁ : A₁ = B₁)
    {V : CobordismProgram.Bordism A₀ A₁} {W : CobordismProgram.Bordism B₀ B₁}
    (h : V.graph = W.graph) : HEq V W := by
  subst h₀ h₁
  exact heq_of_eq (CobordismProgram.Bordism.ext h)

/-- The bordism between two cuts of a long manifold in the proofs is the official one, for all
families that are products near their cuts; its ends are the equal objects at the cuts. -/
theorem cutBordism_heq {i j : Fin (p + 1)} (hij : ∀ s, A.cuts i s < A.cuts j s) :
    HEq (A.cutBordism h hij)
      ((longCutsEquiv A).cutBordism (isStraight_longCutsEquiv_iff.1 h) hij) :=
  heq_of_graph_eq (cutObj_eq A h i) (cutObj_eq A h j) rfl

end Published2.Links.LongManifold
