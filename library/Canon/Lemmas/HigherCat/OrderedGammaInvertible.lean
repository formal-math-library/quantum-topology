import Canon.HigherCat.Adjoints
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# Strict inverses in the functor of a preordered commutative monoid

In the functor from Segal's category attached to a preordered commutative monoid `M`, an
element with a strict inverse gives an invertible object
(`isInvertibleObj_orderedGamma_of_mul_eq_one`): the pair of the element and its inverse is an
object of the level `⟨2⟩` whose product is the unit object on the nose.

The same holds after adding a second direction in which the functor is constant
(`orderedGammaExt`); there the 1-morphisms are the inequalities of `M`, and the `j`-morphisms
with `j ≥ 2` are identities, hence invertible (`isInvertible_cells_orderedGammaExt`).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace TensorCat

section Ordered

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- Two objects of the functor of a preordered commutative monoid with the same underlying
element are equal. -/
theorem orderedGamma.eq_of_element_eq {c c' : ((orderedGamma M).obj (1 : ℕ)).Obj}
    (h : orderedGamma.element c = orderedGamma.element c') : c = c' := by
  rw [← orderedGamma.object_element c, ← orderedGamma.object_element c', h]

omit [Preorder M] [MulLeftMono M] in
/-- The consecutive entries of the chain with the two steps `x` and `y`. -/
theorem MonoidChain.ofList_pair_step (x y : M) (j : Fin 2) :
    (MonoidChain.ofList [x, y] 2).1 j.castSucc j.succ = ![x, y] j := by
  fin_cases j <;> simp [MonoidChain.ofList_apply]

/-- The first factor of the chain with the two steps `x` and `y` is the object of `x`. -/
theorem orderedGamma.objMap_segalMorphism_pair (x y : M) :
    objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 0))
      (orderNerve.vertex (MonoidChain.ofList [x, y] 2)) = orderedGamma.object x :=
  orderedGamma.eq_of_element_eq (((MonoidChain.push_segalMorphism (0 : Fin 2)
    (MonoidChain.ofList [x, y] 2)).trans (MonoidChain.ofList_pair_step x y 0)).trans
      (orderedGamma.element_object x).symm)

/-- The product of the chain with the two steps `x` and `y`, for `x * y = 1`, is the unit
object. -/
theorem orderedGamma.objMap_foldMorphism_pair {x y : M} (h : x * y = 1) :
    objMap ((orderedGamma M).map foldMorphism)
        (orderNerve.vertex (MonoidChain.ofList [x, y] 2)) =
      objMap ((orderedGamma M).map unitMorphism)
        (orderNerve.vertex (MonoidChain.ofList ([] : List M) 0)) := by
  refine orderedGamma.eq_of_element_eq (Eq.trans (b := 1) ?_ (Eq.symm ?_))
  · refine (MonoidChain.push_step _ (MonoidChain.ofList [x, y] 2) (0 : Fin 1)).trans ?_
    rw [Fin.prod_univ_two]
    exact (congrArg₂ (· * ·) (MonoidChain.ofList_pair_step x y 0)
      (MonoidChain.ofList_pair_step x y 1)).trans h
  · refine (MonoidChain.push_step _ (MonoidChain.ofList ([] : List M) 0) (0 : Fin 1)).trans ?_
    simp

/-- In the functor of a preordered commutative monoid, the object of an element `x` with a
strict inverse `y` is invertible: the chain with the steps `x` and `y` is an object of the
level `⟨2⟩` with first factor `x` and with product the unit object. -/
theorem isInvertibleObj_orderedGamma_of_mul_eq_one {x y : M} (h : x * y = 1) :
    IsInvertibleObj (orderedGamma M) (orderedGamma.object x) := by
  refine ⟨_, orderNerve.vertex (MonoidChain.ofList [x, y] 2),
    orderNerve.vertex (MonoidChain.ofList ([] : List M) 0), ?_, isEquivalentObj_self _ _, ?_⟩
  · rw [orderedGamma.objMap_segalMorphism_pair]
    exact isEquivalentObj_self _ _
  · rw [orderedGamma.objMap_foldMorphism_pair h]
    exact isEquivalentObj_self _ _

end Ordered

section Extension

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The functor of a preordered commutative monoid `M` with a second direction in which it is
constant: the symmetric monoidal 2-category whose objects are the elements of `M`, with a
1-morphism from `x` to `y` exactly when `x ≤ y` and with only identity 2-morphisms. -/
def orderedGammaExt : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  orderedGamma M ⋙ (Functor.whiskeringLeft _ _ _).obj (initFunctor 1).op

variable {M}

/-- With a second, constant direction the object of an element with a strict inverse is still
invertible. -/
theorem isInvertibleObj_orderedGammaExt_of_mul_eq_one {x y : M} (h : x * y = 1) :
    IsInvertibleObj (orderedGammaExt M) (orderedGamma.object x) := by
  have h0 : objMap ((orderedGammaExt M).map (SegalGamma.segalMorphism 2 0))
      (orderNerve.vertex (MonoidChain.ofList [x, y] 2)) = orderedGamma.object x :=
    orderedGamma.objMap_segalMorphism_pair x y
  have hf : objMap ((orderedGammaExt M).map foldMorphism)
      (orderNerve.vertex (MonoidChain.ofList [x, y] 2)) =
        objMap ((orderedGammaExt M).map unitMorphism)
          (orderNerve.vertex (MonoidChain.ofList ([] : List M) 0)) :=
    orderedGamma.objMap_foldMorphism_pair h
  refine ⟨_, orderNerve.vertex (MonoidChain.ofList [x, y] 2),
    orderNerve.vertex (MonoidChain.ofList ([] : List M) 0), ?_, isEquivalentObj_self _ _, ?_⟩
  · rw [h0]
    exact isEquivalentObj_self _ _
  · rw [hf]
    exact isEquivalentObj_self _ _

/-- For `j ≥ 2` the first entry of the multi-index `(1, …, 1, a, b, 0, …, 0)` of length `2`
with `j - 1` entries `1` in front is `1`, whatever `a` and `b`. -/
theorem cellIndexFunctor_two_comp_eval_zero (j : ℕ) (hj : 2 ≤ j) :
    cellIndexFunctor j 2 ⋙ initFunctor 1 ⋙ Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 =
      (Functor.const _).obj ⦋1⦌ := by
  have h : ((Fin.castSucc (0 : Fin 1) : Fin 2) : ℕ) + 1 < j := by
    show 0 + 1 < j
    omega
  exact if_pos h

/-- In a simplicial space that is a fixed level of a simplicial space `S`, all the arrows are
identities, hence invertible. -/
theorem isInvertible_curry_of_eq_const (S : SimplicialObject SSet.{u})
    (G : SimplexCategory × SimplexCategory ⥤ SimplexCategory)
    (hG : G = (Functor.const _).obj ⦋1⦌)
    (v : (((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ G.op ⋙ S) ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) : SimplicialObject SSet.{u})) _⦋1⦌)
        _⦋0⦌) :
    IsInvertible (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ G.op ⋙ S) ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) v := by
  subst hG
  have h := isInvertible_degenerate (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
    ((Functor.const (SimplexCategory × SimplexCategory)).obj ⦋1⦌).op ⋙ S) ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) v
  have e : (S.map (𝟙 (op ⦋1⦌))).app (op ⦋0⦌) v = v := by
    rw [S.map_id]
    rfl
  exact e ▸ h

variable (M) in
/-- With a second, constant direction the `j`-morphisms with `j ≥ 2` are identities: every
arrow of the simplicial space in which they are composed is invertible. -/
theorem isInvertible_cells_orderedGammaExt (j : ℕ) (hj : 2 ≤ j)
    (v : ((((orderedGammaExt M).obj (1 : ℕ)).cells j ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) : SimplicialObject SSet.{u}) _⦋1⦌)
        _⦋0⦌) :
    IsInvertible (((orderedGammaExt M).obj (1 : ℕ)).cells j ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) v :=
  isInvertible_curry_of_eq_const (orderSpace (MonoidChain M 1)) _
    (cellIndexFunctor_two_comp_eval_zero j hj) v

end Extension

end HigherCat
