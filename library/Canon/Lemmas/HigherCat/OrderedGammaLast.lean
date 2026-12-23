import Canon.Lemmas.HigherCat.OrderedGammaInvertible

/-!
# A preordered commutative monoid with its order in the second direction

The functor from Segal's category attached to a preordered commutative monoid `M` is placed in
the second of two directions, the first direction being constant (`orderedGammaLast`).  The
result is a functor to 2-uple simplicial spaces in which the morphisms of the first direction
are identities and the inequalities of `M` are the morphisms of the second direction: the
arrows of the simplicial space `X_{1, •}`, where the 2-morphisms are composed.  It is not a
2-fold Segal space, the level `X_{0, •}` being the nerve of the order and not a constant
simplicial space, and serves as a test object for the place of the indices of a `j`-morphism.

An element with a strict inverse gives an invertible object
(`isInvertibleObj_orderedGammaLast_of_mul_eq_one`), and the morphisms of the first direction
are invertible (`isInvertible_cells_one_orderedGammaLast`).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace TensorCat

/-- The functor keeping the last entry of a multi-index of length `2`. -/
def lastFunctor : (Fin 2 → SimplexCategory) ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ => Pi.eval (fun _ : Fin 2 => SimplexCategory) 1

section Last

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The functor of a preordered commutative monoid `M` with a first direction in which it is
constant and the order in the second direction: its objects are the elements of `M`, its
morphisms in the first direction are identities, and its arrows in the second direction, in
the simplicial space `X_{1, •}`, are the inequalities of `M`. -/
def orderedGammaLast : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  orderedGamma M ⋙ (Functor.whiskeringLeft _ _ _).obj lastFunctor.op

variable {M}

/-- With a first, constant direction the object of an element with a strict inverse is still
invertible. -/
theorem isInvertibleObj_orderedGammaLast_of_mul_eq_one {x y : M} (h : x * y = 1) :
    IsInvertibleObj (orderedGammaLast M) (orderedGamma.object x) := by
  have h0 : objMap ((orderedGammaLast M).map (SegalGamma.segalMorphism 2 0))
      (orderNerve.vertex (MonoidChain.ofList [x, y] 2)) = orderedGamma.object x :=
    orderedGamma.objMap_segalMorphism_pair x y
  have hf : objMap ((orderedGammaLast M).map foldMorphism)
      (orderNerve.vertex (MonoidChain.ofList [x, y] 2)) =
        objMap ((orderedGammaLast M).map unitMorphism)
          (orderNerve.vertex (MonoidChain.ofList ([] : List M) 0)) :=
    orderedGamma.objMap_foldMorphism_pair h
  refine ⟨_, orderNerve.vertex (MonoidChain.ofList [x, y] 2),
    orderNerve.vertex (MonoidChain.ofList ([] : List M) 0), ?_, isEquivalentObj_self _ _, ?_⟩
  · rw [h0]
    exact isEquivalentObj_self _ _
  · rw [hf]
    exact isEquivalentObj_self _ _

/-- The last entry of the multi-index `(a, b)` of length `2` of the 1-morphisms is `b`. -/
theorem cellIndexFunctor_one_comp_eval_one :
    cellIndexFunctor 1 2 ⋙ lastFunctor ⋙ Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 =
      CategoryTheory.Prod.snd _ _ :=
  rfl

/-- In a simplicial space that is constant at the level `0` of a simplicial space `S`, all the
arrows are identities, hence invertible. -/
theorem isInvertible_curry_of_eq_snd (S : SimplicialObject SSet.{u})
    (G : SimplexCategory × SimplexCategory ⥤ SimplexCategory)
    (hG : G = CategoryTheory.Prod.snd _ _)
    (v : (((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ G.op ⋙ S) ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) : SimplicialObject SSet.{u})) _⦋1⦌)
        _⦋0⦌) :
    IsInvertible (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ G.op ⋙ S) ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) v := by
  subst hG
  have h := isInvertible_degenerate (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
    (CategoryTheory.Prod.snd SimplexCategory SimplexCategory).op ⋙ S) ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) v
  have e : (S.map (𝟙 (op ⦋0⦌))).app (op ⦋0⦌) v = v := by
    rw [S.map_id]
    rfl
  exact e ▸ h

variable (M) in
/-- With a first, constant direction the 1-morphisms are identities: every arrow of the
simplicial space in which they are composed is invertible. -/
theorem isInvertible_cells_one_orderedGammaLast
    (v : ((((orderedGammaLast M).obj (1 : ℕ)).cells 1 ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) : SimplicialObject SSet.{u}) _⦋1⦌)
        _⦋0⦌) :
    IsInvertible (((orderedGammaLast M).obj (1 : ℕ)).cells 1 ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) v :=
  isInvertible_curry_of_eq_snd (orderSpace (MonoidChain M 1)) _
    cellIndexFunctor_one_comp_eval_one v

end Last

end HigherCat
