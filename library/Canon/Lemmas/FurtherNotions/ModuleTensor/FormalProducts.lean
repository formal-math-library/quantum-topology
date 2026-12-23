import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.FurtherNotions.ModuleTensor.SelectedPart
import Canon.Lemmas.FurtherNotions.ModuleTensor.SectionsAlong

/-!
# Formal products of a module

Let `(s, r)` be a module over a symmetric monoidal infinity-category `q`.  A *formal product* on a
finite family `c` of objects of `q` is a part of the family together with an object `x` of the
module: it stands for the product of the members of the part with `x`.  Over the sets with a marked
point, with values in `q`, the formal products form a Cartesian fibration: along a map that sends
some points to the marked one, these are added to the part.

## Main definitions

* `FurtherNotions.formalProducts`: the formal products, with `formalProducts.toBase` and
  `formalProducts.factor`.
* `FurtherNotions.coinduced`: the functors on formal products that compute them.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

section

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ InfinityCat.NMarked.{u} Unit) (r : M ⟶ V)
  (h : r ≫ q = s ≫ InfinityCat.NMarked.collapse)

/-- The coCartesian arrows of the algebra that select members of a family. -/
noncomputable abbrev selectionArrows : SSet.{u} :=
  coCartesianArrowsOver (pullback.snd q (InfinityCat.NMarked.collapse (ι := Unit)))
    (NMarked.selections.{u} Unit)

/-- The formal products: a part of a family and an object of the module with this part. -/
noncomputable abbrev formalProducts : SSet.{u} :=
  pullback (coCartesianArrowsOver.finish (pullback.snd q (InfinityCat.NMarked.collapse (ι := Unit)))
    (NMarked.selections.{u} Unit)) (exchangedToAlgebra q s r h)

namespace formalProducts

/-- The whole family. -/
noncomputable abbrev toBase : formalProducts q s r h ⟶ algebraOverMarked q Unit :=
  pullback.fst _ _ ≫ coCartesianArrowsOver.start _ _

/-- The object of the module, with the selected part of the family. -/
noncomputable abbrev factor : formalProducts q s r h ⟶ M :=
  pullback.snd _ _

end formalProducts

open SatakeTheory SatakeTheory.SectionFamily

/-- The functors on formal products with values in `E`. -/
noncomputable abbrev formalFunctors (E : SSet.{u}) : SSet.{u} :=
  sectionFamily (formalProducts.toBase q s r h) (snd E (formalProducts q s r h))

/-- The module coinduced from `E`: the functors on formal products, over all families, that do not
change when a member of the part is multiplied with the object of the module. -/
noncomputable def coinduced (E : SSet.{u}) : (formalFunctors q s r h E).Subcomplex :=
  InfinityCat.fullSubcomplex _ {φ | ∀ (e : (formalProducts q s r h) _⦋1⦌)
    (he : (formalProducts.toBase q s r h).app _ e =
      (proj _ _).app _ ((formalFunctors q s r h E).σ 0 φ)),
    IsCoCartesianEdge s ((formalProducts.factor q s r h).app _ e) →
      IsInvertibleEdge (Edge.mk' (eval ((formalFunctors q s r h E).σ 0 φ) e he).1)}

end

end FurtherNotions
