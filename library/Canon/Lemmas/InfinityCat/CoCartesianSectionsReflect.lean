import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.EquivalenceOverBase

/-!
# CoCartesian values of coCartesian sections, seen after restriction

Let restriction of coCartesian sections along `a` be an equivalence, the parameters forming the
nerve of a category.  An edge of sections whose values at the image of `a` are coCartesian has
coCartesian values everywhere, as an equivalence over a base reflects coCartesian edges.

## Main results

* `InfinityCat.isCoCartesianEdge_familiesMap_of_restrict`.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S A B : SSet.{max v w}} {D : Type (max v w)} [Category.{v} D] {q : X ⟶ S}
  [Quasicategory S]

/-- **Values of an edge of coCartesian sections are coCartesian if they are so after a restriction
that is an equivalence.** -/
theorem isCoCartesianEdge_familiesMap_of_restrict (hq : IsCoCartesianFibration q)
    (g : B ⊗ nerve D ⟶ S) (a : A ⟶ B) (ha : IsEquivalence (coCartesianSectionsRestrict q g a))
    (ε : (coCartesianSections q g : SSet.{max v w}) _⦋1⦌)
    (h : ∀ y : A _⦋0⦌,
      IsCoCartesianEdge q ((familiesMap q g).app _ (B.σ 0 (a.app _ y), ε)))
    (z : B _⦋0⦌) : IsCoCartesianEdge q ((familiesMap q g).app _ (B.σ 0 z, ε)) := by
  have : Quasicategory (nerve D : SSet.{max v w}) := inferInstance
  have hp := hq.isCoCartesianFibration_familiesProj (g := g)
  have hp' := hq.isCoCartesianFibration_familiesProj (g := a ▷ nerve D ≫ g)
  have he := ha.isEquivalenceOver hp hp' (coCartesianSectionsRestrict_proj q g a)
  have := hp.1
  have := hp'.1
  have : Quasicategory (coCartesianSections q g : SSet.{max v w}) :=
    quasicategory_of_innerFibration (coCartesianSectionsProj q g)
  have : Quasicategory (coCartesianSections q (a ▷ nerve D ≫ g) : SSet.{max v w}) :=
    quasicategory_of_innerFibration (coCartesianSectionsProj q (a ▷ nerve D ≫ g))
  have hε : IsCoCartesianEdge (coCartesianSectionsProj q g) ε := by
    refine he.isCoCartesianEdge_of_app hp (hq.isCoCartesianEdge_familiesProj _ fun y => ?_)
    have e₂ := uncurry_comp_coCartesianSectionsRestrict (q := q) (g := g) a (𝟙 _)
    rw [Category.id_comp, Category.id_comp, uncurry_eq_familiesMap] at e₂
    have e₃ := ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋1⦌))
      (((A.σ 0 y, ε)) : (A ⊗ (coCartesianSections q g : SSet.{max v w}) : SSet.{max v w}) _⦋1⦌)
    refine (congrArg (IsCoCartesianEdge q) e₃).mpr ?_
    have hy := h y
    rw [← σ_naturality_apply] at hy
    exact hy
  exact (hq.isCoCartesianEdge_familiesProj_iff ε).1 hε z

end InfinityCat
