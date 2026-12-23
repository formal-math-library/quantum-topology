/-
The box as a label and as a point.
-/
import Canon.Homfly.CouponSkein
import Canon.Lemmas.Homfly.SUNSkein.PurifiedPoint
import Canon.Lemmas.Homfly.YoungLabels

/-!
# The box

The diagram of one cell is a label for every `s`, its Young morphism is the identity, and in a
quotient of the completed skein category with coupons its image is the upward point.

* `Homfly.boxLabel`: the box as a label.
* `Homfly.nonempty_boxImage_iso`: the image of a one-cell diagram is the upward point.
-/

open CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace Homfly

variable {k : Type w} [Field k] {N : ℕ}

/-- The box as a label. -/
def boxLabel (s : kˣ) : completionLabels s :=
  ⟨YoungDiagram.ofRowLens [1] (by decide), mem_completionLabels_of_card_le_one (by decide)⟩

/-- In a quotient of the completed skein category the image of the Young morphism of a diagram of
one cell is isomorphic to the upward point with its identity. -/
theorem nonempty_boxImage_iso (x s : kˣ)
    (I : TensorIdeal k (TensorCat.idempotentCompletion (CouponSkeinCategory k N x s)))
    {μ : YoungDiagram} (hμ : μ.cells.card = 1)
    (hy : youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ ≫
        youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ =
      youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ) :
    Nonempty (I.quotientFunctor.obj (TensorCat.idempotentCompletion.mk
        (BraidRep.tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ.cells.card)
        (youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ) hy) ≅
      I.quotientFunctor.obj (TensorCat.idempotentCompletion.mk
        (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) (𝟙 _) (Category.id_comp _))) := by
  let X : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  let E : BraidRep.tensorPow X μ.cells.card ≅ X :=
    eqToIso (congrArg (BraidRep.tensorPow X) hμ) ≪≫ ρ_ X
  have h1 : youngMorphism x s X μ = 𝟙 _ := youngMorphism_of_card_eq_one x s X hμ
  refine ⟨I.quotientFunctor.mapIso
    { hom := ⟨E.hom, ?_⟩, inv := ⟨E.inv, ?_⟩, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · change youngMorphism x s X μ ≫ E.hom ≫ 𝟙 X = E.hom
    rw [h1, Category.id_comp, Category.comp_id]
  · change 𝟙 X ≫ E.inv ≫ youngMorphism x s X μ = E.inv
    rw [h1, Category.id_comp, Category.comp_id]
  · exact Idempotents.Karoubi.hom_ext _ _ (E.hom_inv_id.trans h1.symm)
  · exact Idempotents.Karoubi.hom_ext _ _ E.inv_hom_id

end Homfly

end
