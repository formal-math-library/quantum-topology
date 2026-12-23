import Canon.Lemmas.SharedLemmasB.LieSuperalgebraForms
import Canon.Lemmas.Links3.Proofs.LieSuper.Basic
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Simple

/-!
# Ideals of Lie superalgebras and simple Lie superalgebras

The ideals and the simple algebras among the Lie superalgebras `Canon.FiniteType.LieSuperalgebra`
that some proofs use are those of the official definitions, both for `LieSuperalgebraB`, which
carries its even and its odd part with it, and for `LieSuperalgebra`, on a space with a given
grading.

## Main results

* `Published3.Links.LieSuper.isIdeal_iff`: the ideals.
* `Published3.Links.LieSuper.isSimple_iff`: the simple Lie superalgebras.
* `Published3.Links.LieSuper.isSimple_iff_graded`: the same on a graded space.
-/

namespace Published3.Links.LieSuper

open SharedLemmasB.LieSuperalgebraForms

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
  (g : Canon.FiniteType.LieSuperalgebra K L)

/-- The ideals of a Lie superalgebra are the same in both definitions. -/
theorem isIdeal_iff (I : Submodule K L) : g.IsIdeal I ↔ (official g).IsIdeal I :=
  ⟨fun h => ⟨h.graded, fun x y hy => h.bracket_mem x y hy⟩,
    fun h => ⟨h.1, fun x y hy => h.2 x y hy⟩⟩

/-- A Lie superalgebra is simple in the sense of the proofs exactly when it is simple in the
official sense. -/
theorem isSimple_iff : g.IsSimple ↔ (official g).IsSimple := by
  refine ⟨fun h => ⟨?_, fun I hI => ?_⟩, fun ⟨⟨x, y, hxy⟩, h⟩ => ?_⟩
  · obtain ⟨x, -, y, -, hxy⟩ := h.not_abelian
    exact ⟨x, y, hxy⟩
  · exact h.eq_bot_or_eq I le_top hI.1 fun x _ y hy => hI.2 x y hy
  · exact
      { graded := by simp [Canon.FiniteType.SuperGrading.IsGraded, g.isCompl.sup_eq_top]
        bracket_mem := fun _ _ _ => Submodule.mem_top
        not_abelian := ⟨x, Submodule.mem_top, y, Submodule.mem_top, hxy⟩
        eq_bot_or_eq := fun J _ hJ hb => h J ⟨hJ, fun x y hy => hb x Submodule.mem_top y hy⟩ }

/-- A Lie superalgebra is simple in the sense of the proofs exactly when its bracket, on the space
graded by the even and the odd part, is a simple Lie superalgebra in the official sense. -/
theorem isSimple_iff_graded [DirectSum.Decomposition (official g).part] :
    g.IsSimple ↔ (ofParts (official g)).IsSimple :=
  (isSimple_iff g).trans (SharedLemmasB.LieSuperalgebraForms.isSimple_iff (ofParts (official g)))

end Published3.Links.LieSuper
