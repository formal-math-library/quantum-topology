import Canon.Lemmas.HandleCalculus.Dichromatic.ImageLoop
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Published2.Dichromatic.Encircle

/-!
# A strand encircled by the image of the Kirby colour: the notion of the proofs and the official one

The proofs about the dichromatic invariant work with `HandleCalculus.imageLoop`, a sum over a finite
set of simple objects of loops closed by a chosen pairing. The official notion is
`Published2.Dichromatic.encircle`.

## Main results

* `Published2.Links.ImageLoop.encircle_eq`: the loop of the trace calculus of the proofs, closed by
  the pairing of the twist, is the official loop around a strand.
* `Published2.Links.ImageLoop.imageLoop_eq_encircle`: the two notions agree for all functors and all
  objects, when the category of the Kirby colour has finitely many simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v v' u u'

namespace Published2.Links.ImageLoop

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]

/-- For all objects `X` and `Y` of a braided category with duals and every automorphism `θ` of the
identity functor, the strand `Y` encircled by a loop coloured `X` that is closed by the pairing of
`θ` is the official one. -/
theorem encircle_eq (θ : 𝟭 D ≅ 𝟭 D) (X Y : D) :
    @Pivotal.encircle D _ _ _ X Xᘁ _ (twistedPairing θ X) Y =
      RibbonCategory.encircle θ (𝟙 X) Y := by
  rw [RibbonCategory.encircle, whiskerLeft_id, Category.id_comp]
  rfl

/-- When `C` has finitely many simple objects up to isomorphism, the loop coloured by the image of
the Kirby colour of `C` under `F` in the sense of the proofs is the official one, around every
object `Y`. -/
theorem imageLoop_eq_encircle (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive D] [Linear k D] (θ : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D) [Fintype (SimpleClass C)] (Y : D) :
    HandleCalculus.imageLoop k θ F Y = Dichromatic.encircle k θ F Y := by
  simp only [HandleCalculus.imageLoop, Dichromatic.encircle, finsum_eq_sum_of_fintype, encircle_eq]

end Published2.Links.ImageLoop
