/-
Goldman's bracket changes sign when the two curves change places.
-/
import Canon.Lemmas.Goldman.Loops.FreeClass

/-!
# Antisymmetry of Goldman's bracket

At a crossing the sign changes when the two curves change places, and the products in the two
orders are freely homotopic.  Hence the bracket of curves is antisymmetric.

* `Goldman.intersectionSign_swap`, `Goldman.loopBracket_swap`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The class of the product at a crossing does not depend on the order of the curves. -/
theorem mk_productLoop_swap (α β : C^∞⟮𝓡 1, Circle; J, S⟯) {s t : Circle} (h : α s = β t) :
    FreeLoopClass.mk (productLoop β α t s h.symm) = FreeLoopClass.mk (productLoop α β s t h) := by
  have key : ∀ {p q : S} (e : p = q) (L : Path p p) (M : Path q q),
      FreeLoopClass.mk (circleMapOfLoop (M.trans (L.cast e.symm e.symm))) =
        FreeLoopClass.mk (circleMapOfLoop (L.trans (M.cast e e))) := by
    intro p q e L M
    subst e
    exact freeClassOf_trans_comm (Path.Homotopic.Quotient.mk M) (Path.Homotopic.Quotient.mk L)
  exact key h (loopFrom α s) (loopFrom β t)

variable [IsManifold J ∞ S]

/-- The sign of a crossing changes with the order of the curves. -/
theorem intersectionSign_swap (o : Manifold.Orientation J S) (α β : C^∞⟮𝓡 1, Circle; J, S⟯)
    {s t : Circle} (h : α s = β t) :
    intersectionSign o β α t s = -intersectionSign o α β s t := by
  unfold intersectionSign
  have e := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have key : ∀ (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (u v : EuclideanSpace ℝ (Fin 2)),
      (((SignType.sign ((Module.Ray.someVector w) fun i => ![v, u] (Fin.cast e i))) : SignType) : ℤ)
        = -((SignType.sign ((Module.Ray.someVector w) fun i => ![u, v] (Fin.cast e i))) :
          SignType) := by
    intro w u v
    have hne : Fin.cast e.symm (0 : Fin 2) ≠ Fin.cast e.symm 1 := by simp [Fin.ext_iff]
    rw [← SignType.coe_neg, ← Left.sign_neg, ← AlternatingMap.map_swap _ _ hne]
    congr 3
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast e.symm j = i := ⟨Fin.cast e i, by simp⟩
    fin_cases j <;> simp [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [show o.toFun (β t) = o.toFun (α s) by rw [h]]
  exact key _ _ _

/-- **Goldman's bracket is antisymmetric.** -/
theorem loopBracket_swap (o : Manifold.Orientation J S) (α β : C^∞⟮𝓡 1, Circle; J, S⟯) :
    loopBracket o β α = -loopBracket o α β := by
  rw [loopBracket, loopBracket, ← finsum_neg_distrib]
  let e : {st : Circle × Circle // β st.1 = α st.2} ≃ {st : Circle × Circle // α st.1 = β st.2} :=
    { toFun := fun st => ⟨(st.1.2, st.1.1), st.2.symm⟩
      invFun := fun st => ⟨(st.1.2, st.1.1), st.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine finsum_eq_of_bijective e e.bijective fun st => ?_
  show _ = -Finsupp.single (FreeLoopClass.mk (productLoop α β st.1.2 st.1.1 st.2.symm))
    (intersectionSign o α β st.1.2 st.1.1)
  rw [intersectionSign_swap o α β st.2.symm, mk_productLoop_swap α β st.2.symm, Finsupp.single_neg]

end Goldman

end
