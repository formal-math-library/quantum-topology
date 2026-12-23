import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction

/-!
# The right action in a bar construction

The right action of a monoidal infinity-category `B` on itself is given by a subcomplex of its
edges, which is also that of the left action of the reversed infinity-category.  The two-sided bar
constructions formed with these two equal subcomplexes are identified by the identity on edges.

## Main definitions

* `FurtherNotions.ExternalProduct.barOfEq`: the map of bar constructions that two equal subcomplexes of
  edges give.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat

namespace FurtherNotions.ExternalProduct

variable {A B E : SSet.{u}} (f : A ⟶ B) (r : E ⟶ A)

/-- The map of bar constructions that two equal subcomplexes of edges of the first factor give: it
is the identity on edges. -/
noncomputable def barOfEq {S S' : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex} (h : S = S') :
    pullback (pullback.fst f (S.ι ≫ arrowEnd B 1)) r ⟶
      pullback (pullback.fst f (S'.ι ≫ arrowEnd B 1)) r :=
  pullback.map _ _ _ _
    (pullback.map _ _ _ _ (𝟙 A) (Subcomplex.homOfLE h.le) (𝟙 B)
      ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.comp_id _).trans (Subcomplex.homOfLE_ι_assoc _ _).symm))
    (𝟙 E) (𝟙 A) (by rw [Category.comp_id, pullback.lift_fst, Category.comp_id])
    ((Category.comp_id r).trans (Category.id_comp r).symm)

/-- From a subcomplex to itself the map is the identity. -/
@[simp]
theorem barOfEq_rfl {S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex} :
    barOfEq f r (rfl : S = S) = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (pullback.fst _ _ ≫ ·) (pullback.hom_ext ?_ ?_)).trans (Category.comp_id _)
    · rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [pullback.lift_snd, Category.id_comp]
      exact Category.comp_id _
  · rw [barOfEq, pullback.lift_snd, Category.comp_id, Category.id_comp]

variable {S S' : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex} (h : S = S')

/-- The map is the identity on the edges of the first factor. -/
@[reassoc]
theorem barOfEq_fst : barOfEq f r h ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ S'.ι =
    pullback.fst _ _ ≫ pullback.snd _ _ ≫ S.ι := by
  subst h
  rw [barOfEq_rfl, Category.id_comp]

/-- The map is the identity on the second factor. -/
@[reassoc]
theorem barOfEq_snd : barOfEq f r h ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst h
  rw [barOfEq_rfl, Category.id_comp]

/-- The maps in the two directions are inverse to each other. -/
@[reassoc (attr := simp)]
theorem barOfEq_symm : barOfEq f r h.symm ≫ barOfEq f r h = 𝟙 _ := by
  subst h
  rw [barOfEq_rfl, Category.id_comp]

/-- Maps out of the bar construction are naturally equivalent if they are after the map. -/
theorem areNaturallyEquivalent_of_barOfEq {X : SSet.{u}}
    {P P' : pullback (pullback.fst f (S'.ι ≫ arrowEnd B 1)) r ⟶ X}
    (hP : AreNaturallyEquivalent (barOfEq f r h ≫ P) (barOfEq f r h ≫ P')) :
    AreNaturallyEquivalent P P' := by
  subst h
  rwa [barOfEq_rfl, Category.id_comp, Category.id_comp] at hP

end FurtherNotions.ExternalProduct
