import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Transport
import Canon.Lemmas.InfinityCat.CoCartesianFibreProductOver
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.Absorbed

/-!
# Families of objects that act, with an object over their products

Let `r : M ⟶ A` be an infinity-category left tensored over the monoidal infinity-category `A`
underlying a symmetric monoidal one, `q`.  Along a chain of sets with a marked point the other
points are absorbed into it step by step, so a family of objects of `q` over the first set has at
each step the product of the objects absorbed there.  The families with an object of `M` over these
products form a coCartesian fibration over the chains.

## Main definitions and results

* `InfinityCat.ModuleExistence.absorbedObjects`
* `InfinityCat.ModuleExistence.absorbedObjects.isCoCartesianFibration_proj`
* `InfinityCat.ModuleExistence.absorbedObjects.isCoCartesianEdge_proj_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.FirstVertex MonoidalClosed FurtherNotions

noncomputable section

namespace InfinityCat.ModuleExistence

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (r : M ⟶ associativeMonoidalTotal q)

/-- Absorption, as a family of arrows of pointed sets. -/
abbrev pointedAbsorption :
    nerve (NMarked.{u} Unit).Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u} :=
  absorptionArrows ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.collapse

/-- The products to which the objects of a family are absorbed, in the monoidal
infinity-category. -/
def absorbedProducts : coCartesianArrowsOver q pointedAbsorption ⟶ associativeMonoidalTotal q :=
  pullback.lift (coCartesianArrowsOver.finish q pointedAbsorption)
    (coCartesianArrowsOver.proj q pointedAbsorption ≫ reversedShapes _) (by
      rw [coCartesianArrowsOver.finish_comp, Category.assoc, Category.assoc, map_arrowEnd,
        reassoc_of% absorptionArrows_finish, NMarked.cut_collapse])

/-- A family of objects that act and an object of `M` over the products to which they are
absorbed. -/
abbrev absorbedObjects : SSet.{u} :=
  pullback (absorbedProducts q) r

namespace absorbedObjects

/-- The chain of marked sets. -/
abbrev proj : absorbedObjects q r ⟶ nerve (NMarked.{u} Unit).Elements :=
  pullback.fst _ _ ≫ coCartesianArrowsOver.proj q pointedAbsorption

/-- The family of objects that act. -/
abbrev family : absorbedObjects q r ⟶ V :=
  pullback.fst _ _ ≫ coCartesianArrowsOver.start q pointedAbsorption

/-- The object over the products. -/
abbrev object : absorbedObjects q r ⟶ M :=
  pullback.snd _ _

variable {q r}

/-- The absorbed objects as a fibre product over a map of bases. -/
theorem fibreProduct_over (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    IsCoCartesianFibration (proj q r) ∧ ∀ e, IsCoCartesianEdge (proj q r) e ↔
      IsCoCartesianEdge q ((family q r).app _ e) ∧
        IsCoCartesianEdge (r ≫ associativeMonoidal q) ((object q r).app _ e) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have h := isCoCartesianFibration_fibreProduct_over
    (IsPullback.of_hasPullback (absorbedProducts q) r).flip (pullback.lift_snd _ _ _)
    (coCartesianArrowsOver.isCoCartesianFibration_proj hq.1)
    hr.isDeltaMonoidal.isCoCartesianFibration hr.isIsofibration hr.isCoCartesianFibration
    (fun e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.1
      (IsPullback.of_hasPullback q (NDelta.cut 1)) _).1 (by
        rw [← NatTrans.comp_app_apply, absorbedProducts, pullback.lift_fst]
        exact coCartesianArrowsOver.isCoCartesianEdge_finish hq.1
          ((coCartesianArrowsOver.isCoCartesianEdge_proj_iff hq.1 e).1 he)))
    hr.isCoCartesianEdge_map
  refine ⟨h.1, fun e => (h.2 e).trans (and_congr_left' ?_)⟩
  rw [coCartesianArrowsOver.isCoCartesianEdge_proj_iff hq.1, ← NatTrans.comp_app_apply]

/-- The families of objects that act with an object over the products form a coCartesian fibration
over the chains of marked sets. -/
theorem isCoCartesianFibration_proj (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) : IsCoCartesianFibration (proj q r) :=
  (fibreProduct_over hq hr).1

/-- An edge is coCartesian exactly if its edges of families and of objects are. -/
theorem isCoCartesianEdge_proj_iff (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) (e : absorbedObjects q r _⦋1⦌) :
    IsCoCartesianEdge (proj q r) e ↔ IsCoCartesianEdge q ((family q r).app _ e) ∧
      IsCoCartesianEdge (r ≫ associativeMonoidal q) ((object q r).app _ e) :=
  (fibreProduct_over hq hr).2 e

end absorbedObjects

end InfinityCat.ModuleExistence
