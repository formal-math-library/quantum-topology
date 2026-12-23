import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Nerve
import Canon.CobordismProgram.NaturalWeakEquivalence

/-!
# Long manifolds with cuts and the nerve of the cobordism category

The simplicial space `CobordismProgram.LongManifold.longCuts` of long manifolds with cuts and the
nerve `CobordismProgram.cobordismNerve` of the cobordism category are weakly equivalent, through the
long manifolds that are products near their cuts: these include into the former and are cut into
chains of bordisms of the latter.

## Main results

* `Published3.Links.LongManifoldCuts.areWeaklyEquivalent_longCuts`: the weak equivalence.
-/

open CategoryTheory Bundle CobordismProgram CobordismProgram.LongManifold

namespace Published3.Links.LongManifoldCuts

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] (d : ℕ)

/-- **The long manifolds with `p + 1` cuts form a model of the nerve of the cobordism category**:
the two simplicial spaces are naturally weakly equivalent. -/
theorem areWeaklyEquivalent_longCuts :
    AreWeaklyEquivalent ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ longCuts F E d)
      (cobordismNerve F E d) :=
  .trans _ _ _
    (.symm _ _ (.rel _ _ ⟨Functor.whiskerLeft _ (straightInclusion F E d),
      fun _ => isWeakEquivalence_straightInclusion F E d _⟩))
    (.rel _ _ ⟨Functor.whiskerLeft _ (cutNerve F E d),
      fun _ => isWeakEquivalence_cutNerve F E d _⟩)

end Published3.Links.LongManifoldCuts
