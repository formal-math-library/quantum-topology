/-
The two properties that characterise the connected delooping.
-/
import Canon.Lemmas.HigherCat.LoopDelooping

/-!
# The properties of the connected delooping

The connected delooping `B A` of a symmetric monoidal `(∞, n)`-category `A` is characterised up to
equivalence by two properties: it has a single object up to isomorphism, and its loops are `A`.

* `HigherCat.delooping_singleObject_loops`: the bar construction has both.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

/-- **The delooping has a single object and the loops `A`.**  Let `A` be a symmetric monoidal n-fold
Segal space whose levels are Kan complexes.  In every value of its delooping `B A` the space of
objects is contractible, and so is each level whose first index is `0`.  And at any object there is a
map of functors out of `Γ` from the looping `Ω(B A)` to `A` which is an equivalence. -/
theorem delooping_singleObject_loops {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidal A) (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) :
    (∀ (m : SegalGamma) (L : Fin (n + 1) → SimplexCategory), L 0 = ⦋0⦌ →
      IsWeakEquivalence (toUnit (((delooping A).obj m).obj (op L)))) ∧
    ∀ e : ((delooping A).obj (0 : ℕ)).Obj, ∃ f : loopGamma 1 (delooping A) e ⟶ A,
      ∀ m K, IsWeakEquivalence ((f.app m).app K) :=
  ⟨hA.isWeakEquivalence_toUnit_delooping_obj_obj, fun e =>
    ⟨loopDeloopingHom A e, hA.isWeakEquivalence_loopDeloopingHom_app_app kA e⟩⟩

end HigherCat
