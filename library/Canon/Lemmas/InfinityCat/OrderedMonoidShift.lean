import Canon.Lemmas.InfinityCat.LeftModuleFamily.CoCartesianCriterion
import Canon.Lemmas.InfinityCat.LeftModuleFamilyMap
import Canon.Lemmas.InfinityCat.OrderedMonoidSteps

/-!
# Multiplying the objects of an ordered commutative monoid as a module over itself

In an ordered commutative monoid as a module over itself, multiplication of the marked element of a
family by a fixed element is linear.  So it carries left modules to left modules over the same sets
and objects, and keeps their edges to the algebra.

## Main results

* `InfinityCat.OrderedMonoidModule.shiftFunctor`: multiplication of the marked element.
* `InfinityCat.OrderedMonoidModule.exists_shift`: multiplication of left modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Morphisms of ordered elements with equal ends over the same map are equal. -/
theorem OrderedElements.hom_heq {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}}
    {x x' y y' : OrderedElements F} (f : x ⟶ y) (g : x' ⟶ y') (hx : x = x') (hy : y = y')
    (h : HEq f.1 g.1) : HEq f g := by
  subst hx hy
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

namespace OrderedMonoidModule

variable {G : Type u} [CommMonoid G]

/-- Multiply the marked element of a family by `b`. -/
def shiftLast {n : ℕ} (b : G) (v : Fin (n + 1) → G) : Fin (n + 1) → G :=
  Function.update v (Fin.last n) (v (Fin.last n) * b)

/-- The marked element after multiplication. -/
theorem shiftLast_last {n : ℕ} (b : G) (v : Fin (n + 1) → G) :
    shiftLast b v (Fin.last n) = v (Fin.last n) * b :=
  Function.update_self _ _ _

/-- The other elements are kept. -/
theorem shiftLast_castSucc {n : ℕ} (b : G) (v : Fin (n + 1) → G) (j : Fin n) :
    shiftLast b v j.castSucc = v j.castSucc :=
  Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _

variable [PartialOrder G] [MulLeftMono G]

/-- Maps of marked sets commute with multiplication of the marked element. -/
theorem map_shiftLast {x y : MarkedFin.{u} Unit} (f : x ⟶ y) (b : G)
    (v : Fin (x.card + 1) → G) :
    (actionFunctor G).map f (shiftLast b v) = shiftLast b ((actionFunctor G).map f v) := by
  let g : Fin (y.card + 1) → G := (actionFunctor G).map f v
  refine funext fun (j : Fin (y.card + 1)) => ?_
  change ∏ i with MarkedPos.keepMap f i = some j, shiftLast b v i = shiftLast b g j
  induction j using Fin.lastCases with
  | last =>
    have hl : (Fin.last x.card) ∈ ({i | MarkedPos.keepMap f i = some (Fin.last y.card)} :
        Finset (Fin (x.card + 1))) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lastCases_last⟩
    rw [shiftLast, Finset.prod_update_of_mem hl, shiftLast, Function.update_self]
    change _ = (∏ i with MarkedPos.keepMap f i = some (Fin.last y.card), v i) * b
    rw [← Finset.mul_prod_erase _ v hl, Finset.sdiff_singleton_eq_erase]
    exact mul_right_comm _ _ _
  | cast j =>
    rw [shiftLast, shiftLast, Function.update_of_ne (Fin.castSucc_lt_last _).ne]
    refine Finset.prod_congr rfl fun i hi => Function.update_of_ne ?_ _ _
    rintro rfl
    have h := (Finset.mem_filter.1 hi).2
    simp [MarkedPos.keepMap, Fin.ext_iff] at h
    omega

/-- Multiplication of the marked element by `b`, as a functor. -/
def shiftFunctor (b : G) : OrderedElements (actionFunctor G) ⥤ OrderedElements (actionFunctor G) :=
  OrderedElements.lift _ (OrderedElements.π _) (fun x => shiftLast b x.val) fun {x y} f => by
    refine le_of_eq_of_le (b := (shiftLast b ((actionFunctor G).map f.1 x.val) :
      (actionFunctor G).obj y.base)) (map_shiftLast f.1 b x.val) ?_
    intro (j : Fin (y.base.card + 1))
    induction j using Fin.lastCases with
    | last =>
      refine le_of_eq_of_le (shiftLast_last b _) (le_of_le_of_eq ?_ (shiftLast_last b _).symm)
      exact mul_le_mul_left (f.2 (Fin.last _)) b
    | cast j =>
      exact le_of_eq_of_le (shiftLast_castSucc b _ j)
        (le_of_le_of_eq (f.2 j.castSucc) (shiftLast_castSucc b _ j).symm)

/-- Multiplication of the marked element keeps the family in the monoid. -/
theorem shiftFunctor_toOrdered (b : G) :
    shiftFunctor b ⋙ OrderedElementsModule.toOrdered (forgetMap G) =
      OrderedElementsModule.toOrdered (forgetMap G) := by
  have hobj : ∀ x, (shiftFunctor b ⋙ OrderedElementsModule.toOrdered (forgetMap G)).obj x =
      (OrderedElementsModule.toOrdered (forgetMap G)).obj x := fun x => by
    refine congrArg (fun v : Fin x.base.card → G => (⟨FinPtd.of x.base.card, v⟩ :
      OrderedElements (monoidFunctor G))) (funext fun j => ?_)
    exact (map_forgetMarked G _ _ j).trans ((Function.update_of_ne
      (Fin.castSucc_lt_last j).ne _ _).trans (map_forgetMarked G _ x.val j).symm)
  exact CategoryTheory.Functor.hext hobj fun x y f =>
    OrderedElements.hom_heq _ _ (hobj x) (hobj y) HEq.rfl

/-- Multiplication of the marked element keeps coCartesian edges. -/
theorem isCoCartesianEdge_shift (b : G) {e : (nerve (OrderedElements (actionFunctor G))) _⦋1⦌}
    (he : IsCoCartesianEdge (toBase G) e) :
    IsCoCartesianEdge (toBase G) ((nerveMap (shiftFunctor b)).app _ e) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge (toBase G)) (nerveMap_app_mk₁ (shiftFunctor b) f)).mpr
    ((OrderedElements.isCoCartesianEdge_iff _ ((shiftFunctor b).map f)).2 ?_)
  exact (map_shiftLast f.1 b x.val).trans
    (congrArg (shiftLast b) ((OrderedElements.isCoCartesianEdge_iff _ f).1 he))

/-- If multiplication by `b` keeps a family, it keeps the marked element. -/
theorem last_eq_of_shift {n : ℕ} {b : G} {v : Fin (n + 1) → G}
    (h : (nerveEquiv.symm ⟨MarkedFin.of n, v⟩ : (nerve (OrderedElements (actionFunctor G))) _⦋0⦌) =
      (nerveMap (shiftFunctor b)).app (op ⦋0⦌) (nerveEquiv.symm ⟨MarkedFin.of n, v⟩)) :
    v (Fin.last n) = v (Fin.last n) * b := by
  have h' := congrArg nerveEquiv h
  rw [Equiv.apply_symm_apply] at h'
  exact (congrFun (eq_of_heq (OrderedElements.mk.inj h').2) (Fin.last n)).trans (shiftLast_last b v)

/-- **Multiplication of left modules.**  It lies over the same sets and objects, keeps the edges to
the algebra, multiplies the marked element of each family and keeps coCartesian edges. -/
theorem exists_shift (A : (algebraObjects (associativeMonoidal (proj G))) _⦋0⦌) (b : G) :
    ∃ h : leftModuleFamily (proj G) (toBase G) (toAlgebra G) A ⟶
        leftModuleFamily (proj G) (toBase G) (toAlgebra G) A,
      h ≫ leftModuleFamily.toBase (proj G) (toBase G) (toAlgebra G) A =
          leftModuleFamily.toBase (proj G) (toBase G) (toAlgebra G) A ∧
        h ≫ leftModuleFamily.toAlgebra (proj G) (toBase G) (toAlgebra G) A =
          leftModuleFamily.toAlgebra (proj G) (toBase G) (toAlgebra G) A ∧
        (NDelta.{u} 1 ◁ h) ≫ leftModuleFamily.evaluation (proj G) (toBase G) (toAlgebra G) A ≫
            fst _ _ =
          leftModuleFamily.evaluation (proj G) (toBase G) (toAlgebra G) A ≫ fst _ _ ≫
            nerveMap (shiftFunctor b) ∧
        (NDelta.{u} 1 ◁ h) ≫ leftModuleFamily.evaluation (proj G) (toBase G) (toAlgebra G) A ≫
            snd _ _ =
          leftModuleFamily.evaluation (proj G) (toBase G) (toAlgebra G) A ≫ snd _ _ ∧
        ∀ e, IsCoCartesianEdge (leftModuleFamily.toBase (proj G) (toBase G) (toAlgebra G) A) e →
          IsCoCartesianEdge (leftModuleFamily.toBase (proj G) (toBase G) (toAlgebra G) A)
            (h.app _ e) := by
  obtain ⟨h, hb, ha, hv, he⟩ := leftModuleFamily.exists_map (A := A) (isCommutativeModule G)
    (nerveMap (shiftFunctor b)) rfl (congrArg nerveMap (shiftFunctor_toOrdered b))
    fun _ => isCoCartesianEdge_shift b
  refine ⟨h, hb, ha, hv, he, fun e hc => ?_⟩
  refine leftModuleFamily.isCoCartesianEdge_of_components A (isCommutativeModule G) _
    (fun k => ?_) ?_
  · exact (congrArg (IsCoCartesianEdge (toBase G))
      (congrArg (fun φ => φ.app (op ⦋1⦌) ((NDelta.{u} 1).σ 0 k, e)) hv)).mpr
        (isCoCartesianEdge_shift b
          (leftModuleFamily.isCoCartesianEdge_value A (isCommutativeModule G) e hc k))
  · exact (congrArg (fun φ => IsCoCartesianEdge (proj G) (φ.app (op ⦋1⦌) e)) ha).mpr
      (leftModuleFamily.isCoCartesianEdge_toAlgebra A (isCommutativeModule G) e hc)

end OrderedMonoidModule

end InfinityCat
