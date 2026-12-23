import Canon.LanglandsStatement.StackLine.Operations

/-!
# Signs of products of square roots

The product of square roots of two lines takes the change of sign of either root to that of the
product.  So it is equivariant along the multiplication of signs.

* `LanglandsStatement.squareRootGerbeTensor_negFst`, `squareRootGerbeTensor_negSnd`: the change of
  one sign.
* `LanglandsStatement.squareRootGerbeTensor_negFst_negSnd`: the change of both signs.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry
open rootPairs (fstRoot sndRoot)

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L M : StackLine X}
  (P : (rootPairs L M).obj)

/-- The change of sign of the first root of a pair. -/
def rootPairs.negFst : P ⟶ P :=
  show ClassicalPrestack.FiberProductPoint.Hom P P from
    { fst := (gerbeNeg L).hom.app (fstRoot P)
      snd := 𝟙 (sndRoot P)
      w := (Category.id_comp _).trans (Category.comp_id _).symm }

/-- The change of sign of the second root of a pair. -/
def rootPairs.negSnd : P ⟶ P :=
  show ClassicalPrestack.FiberProductPoint.Hom P P from
    { fst := 𝟙 (fstRoot P)
      snd := (gerbeNeg M).hom.app (sndRoot P)
      w := (Category.id_comp _).trans (Category.comp_id _).symm }

/-- The map of products of roots is negation, if it is on pure tensors. -/
theorem rootPairs.productRoot_eq_neg {P : (rootPairs L M).obj} (m : P ⟶ P)
    (h : ∀ (a : (fstRoot P).root) (c : transportModule (rootPairs.base_eq P) (sndRoot P).root),
      rootPairs.productRoot m (a ⊗ₜ[X.p.obj (fstRoot P).point] c) =
        -(a ⊗ₜ[X.p.obj (fstRoot P).point] c)) :
    rootPairs.productRoot m = -AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a c => exact h a c
  | add u v hu hv => simp only [map_add, hu, hv]

/-- **The change of sign of the first factor** changes the sign of the product. -/
theorem squareRootGerbeTensor_negFst :
    (squareRootGerbeTensor L M).map (rootPairs.negFst P) =
      (gerbeNeg (L.tensor M)).hom.app ((squareRootGerbeTensor L M).obj P) :=
  SquareRootPoint.Hom.ext rfl (rootPairs.productRoot_eq_neg _ fun a c =>
    TensorProduct.neg_tmul a c)

/-- **The change of sign of the second factor** changes the sign of the product. -/
theorem squareRootGerbeTensor_negSnd :
    (squareRootGerbeTensor L M).map (rootPairs.negSnd P) =
      (gerbeNeg (L.tensor M)).hom.app ((squareRootGerbeTensor L M).obj P) :=
  SquareRootPoint.Hom.ext rfl (rootPairs.productRoot_eq_neg _ fun a c =>
    TensorProduct.tmul_neg a c)

/-- **The change of both signs** does not change the product. -/
theorem squareRootGerbeTensor_negFst_negSnd :
    (squareRootGerbeTensor L M).map (rootPairs.negFst P ≫ rootPairs.negSnd P) = 𝟙 _ := by
  rw [CategoryTheory.Functor.map_comp, squareRootGerbeTensor_negFst, squareRootGerbeTensor_negSnd]
  exact SquareRootPoint.Hom.ext (Category.id_comp _) (AddMonoidHom.ext fun x => neg_neg x)

end LanglandsStatement

end
