/-
The map between underlying ∞-categories given by a map over the nerve of pointed finite sets.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Maps between underlying ∞-categories

* `InfinityCat.underlyingMap F h`: the map from the underlying ∞-category of `p : P ⟶ N(Fin_*)`
  to the underlying ∞-category of `q : V ⟶ N(Fin_*)` given by a map `F : P ⟶ V` with
  `F ≫ q = p`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {P V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : P ⟶ NFin.{u}}

/-- The map between the underlying ∞-categories given by a map over the nerve of pointed
finite sets. -/
noncomputable def underlyingMap (F : P ⟶ V) (h : F ≫ q = p) :
    (underlying p : SSet.{u}) ⟶ (underlying q : SSet.{u}) :=
  Subcomplex.lift ((underlying p).ι ≫ F) (range_le_fibre q _ _ (by
    rw [Category.assoc, h, fibre_ι_comp]))

@[reassoc]
theorem underlyingMap_ι (F : P ⟶ V) (h : F ≫ q = p) :
    underlyingMap F h ≫ (underlying q).ι = (underlying p).ι ≫ F :=
  Subcomplex.lift_ι _ _

theorem underlyingMap_app_val (F : P ⟶ V) (h : F ≫ q = p) {n : SimplexCategoryᵒᵖ}
    (x : (underlying p : SSet.{u}).obj n) : ((underlyingMap F h).app n x).1 = F.app n x.1 :=
  rfl

end InfinityCat
