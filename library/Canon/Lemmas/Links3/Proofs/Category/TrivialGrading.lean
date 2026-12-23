import Canon.Lemmas.Links3.Proofs.Category.Grading
import Canon.Published3.Category.TrivialGrading

/-!
# Trivial gradings of semisimple tensor categories

A proof calls a grading of a semisimple tensor category trivial when every simple object has
degree `1`.  Officially a grading is trivial when its component of degree `1` is the whole category.
For corresponding gradings the two say the same.

## Main result

* `Published3.Links.GroupGrading.isTrivial_iff`: the trivial gradings of the proof are the official
  ones.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.GroupGrading

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Canon.IsSemisimpleCategory C] {G : Type w} [Group G]

/-- **Trivial gradings.**  All simple objects of a semisimple tensor category have degree `1` in a
grading exactly when the corresponding official grading is trivial. -/
theorem isTrivial_iff (Γ : Canon.Grading C G) :
    Γ.IsTrivial ↔ IsTrivialGrading (toGrading Γ) := by
  refine ⟨fun h => eq_top_iff.2 fun X _ Z _ f _ => h _, fun h s => ?_⟩
  have hs : (toGrading Γ).trivialComponent s.rep := by rw [h]; trivial
  simpa using (Γ.component_simple_iff 1 s.rep).1 hs

end Published3.Links.GroupGrading
