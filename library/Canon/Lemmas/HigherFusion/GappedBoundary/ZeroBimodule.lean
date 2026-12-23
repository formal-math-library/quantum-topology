import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.FinBimodEnd
import Canon.TensorCat.TC.Composite

/-!
# Zero bimodule functors

A right exact linear functor out of a relative Deligne tensor product which kills every pure
tensor is zero.  So composites with zero bimodule categories are zero, and functors induced by a
zero functor are zero.  A bimodule functor without transformations other than the identity is zero.

## Main results

* `HigherFusion.isZero_obj_of_isZero_pure`: vanishing is seen on pure tensors.
* `HigherFusion.isZero_composite_of_left`, `HigherFusion.isZero_composite_of_right`,
  `HigherFusion.isZero_induced_of_left`: composites.
* `HigherFusion.isZero_of_equivalence`: zero is invariant under equivalence.
* `HigherFusion.isZero_obj_of_subsingleton_end`: zero functors by their endomorphisms.
-/

open CategoryTheory Limits

namespace HigherFusion

open TensorCat TensorCat.FinBimodCat

universe w v u

variable {k : Type w} [Field k]

/-- A right exact linear functor out of a relative Deligne tensor product vanishes as soon as it
vanishes on pure tensors. -/
theorem isZero_obj_of_isZero_pure {B : Type u} [Category.{v} B] [MonoidalCategory B]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalCategory.MonoidalRightAction B M]
    {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalCategory.MonoidalLeftAction B N]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T)
    {G : P ⥤ L} (hG : IsRightExactLinear k G)
    (h : ∀ m n, IsZero (G.obj ((T.functor.obj m).obj n))) (p : P) : IsZero (G.obj p) := by
  obtain ⟨_, ha⟩ := hL
  subst ha
  have := hT.isEquivalence L
  let G' : (rightExactLinear k P L).FullSubcategory := ⟨G, hG⟩
  let z : G' ⟶ G' := InducedCategory.homMk (0 : G ⟶ G)
  have hz : 𝟙 G' = z := (T.postcompFunctor L).map_injective (by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact (h m n).eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun t : G' ⟶ G' => t.hom.app p) hz

section Composite

variable {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- A composite with a zero bimodule category on the left is zero. -/
theorem isZero_composite_of_left (c : Composite M N P) (h : ∀ m : M.carrier, IsZero m)
    (p : P.carrier) : IsZero p := by
  refine isZero_obj_of_isZero_pure P.isFiniteAbelian.abelian c.isRelativeDeligneProduct
    (G := 𝟭 P.carrier) isRightExactLinear_id (fun m n => ?_) p
  have := (c.functor.isRightExactBilinear.2 n).1
  exact (c.functor.functor.flip.obj n).map_isZero (h m)

/-- A composite with a zero bimodule category on the right is zero. -/
theorem isZero_composite_of_right (c : Composite M N P) (h : ∀ n : N.carrier, IsZero n)
    (p : P.carrier) : IsZero p := by
  refine isZero_obj_of_isZero_pure P.isFiniteAbelian.abelian c.isRelativeDeligneProduct
    (G := 𝟭 P.carrier) isRightExactLinear_id (fun m n => ?_) p
  have := (c.functor.isRightExactBilinear.1 m).1
  exact (c.functor.functor.obj m).map_isZero (h n)

/-- A functor induced by a zero functor on the left is zero. -/
theorem isZero_induced_of_left {c : Composite M N P} {c' : Composite M' N' P'} {F : M ⟶ M'}
    {G : N ⟶ N'} {H : P ⟶ P'} (hi : c.IsInduced c' F G H)
    (hF : ∀ m, IsZero (F.toFunctor.obj m)) (p : P.carrier) : IsZero (H.toFunctor.obj p) := by
  obtain ⟨e, -⟩ := hi
  refine isZero_obj_of_isZero_pure P'.isFiniteAbelian.abelian c.isRelativeDeligneProduct
    H.isRightExactLinear (fun m n => IsZero.of_iso ?_ (e m n)) p
  have := (c'.functor.isRightExactBilinear.2 (G.toFunctor.obj n)).1
  exact (c'.functor.functor.flip.obj (G.toFunctor.obj n)).map_isZero (hF m)

end Composite

/-- A bimodule category equivalent to a zero one is zero. -/
theorem isZero_of_equivalence {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
    (e : Bicategory.Equivalence M N) (h : ∀ m : M.carrier, IsZero m) (n : N.carrier) :
    IsZero n := by
  have := e.hom.isRightExactLinear.1
  refine IsZero.of_iso (Y := e.hom.toFunctor.obj (e.inv.toFunctor.obj n))
    (e.hom.toFunctor.map_isZero (h (e.inv.toFunctor.obj n)))
    { hom := e.counit.inv.1.app n
      inv := e.counit.hom.1.app n
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · exact congrArg (fun t : 𝟙 N ⟶ 𝟙 N => t.1.app n) e.counit.inv_hom_id
  · exact congrArg (fun t : e.inv ≫ e.hom ⟶ e.inv ≫ e.hom => t.1.app n) e.counit.hom_inv_id

/-- A bimodule functor whose only endomorphism is the identity is zero. -/
theorem isZero_obj_of_subsingleton_end {C D : FinTensorCat.{w, v, u} k}
    {M N : FinBimodCat k C D} (F : M ⟶ N) (h : ∀ η : F ⟶ F, η = 𝟙 F) (m : M.carrier) :
    IsZero (F.toFunctor.obj m) := by
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun t : F ⟶ F => t.1.app m) (h 0).symm

end HigherFusion
