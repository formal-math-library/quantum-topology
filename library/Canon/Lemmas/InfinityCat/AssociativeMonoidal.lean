import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut

/-!
# The monoidal infinity-category underlying a symmetric monoidal one

A map to the nerve of pointed finite sets pulls back to the associative ∞-operad and from there,
along the cut functor, to the opposite of the simplex category.  The result is the pullback along
the composite, `InfinityCat.associativeMonoidalTotal`.

## Main results

* `InfinityCat.exists_iso_planarOperad`: the isomorphism, over the opposite of the simplex category
  and over the given infinity-category.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet FurtherTheory.AssociativeCut

namespace InfinityCat

/-- The monoidal infinity-category underlying `q` is the planar ∞-operad of the fibration over the
associative ∞-operad to which `q` pulls back: the two are isomorphic over the opposite of the
simplex category and over `V`. -/
theorem exists_iso_planarOperad {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    ∃ e : associativeMonoidalTotal q ≅ pullback (pullback.snd q forgetMap.{u}) cutNerve.{u},
      e.hom ≫ planarOperadOfFibration (pullback.snd q forgetMap.{u}) =
        associativeMonoidal q ≫ simplexIso.{u}.hom ∧
      e.hom ≫ pullback.fst _ _ ≫ pullback.fst q forgetMap.{u} = pullback.fst q _ := by
  have h : NDelta.cut.{u} 1 ≫ 𝟙 _ = simplexIso.{u}.hom ≫ cutNerve.{u} ≫ forgetMap.{u} := by
    rw [Category.comp_id, simplexMap_comp_cutNerve_comp_forgetMap]
  refine ⟨asIso (pullback.map q _ q _ (𝟙 V) simplexIso.{u}.hom (𝟙 _) (by simp) h) ≪≫
    (pullbackLeftPullbackSndIso q forgetMap.{u} cutNerve.{u}).symm, ?_, ?_⟩
  · simpa [planarOperadOfFibration, associativeMonoidal] using pullback.lift_snd _ _ _
  · simpa [pullback.map] using pullback.lift_fst _ _ _

end InfinityCat
