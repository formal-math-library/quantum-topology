import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Objects of an infinity-category equivalent to a product

If the maps `F i` exhibit `K` as the product of the `Z i` up to equivalence, every family of
objects of the factors comes up to isomorphism from an object of `K`, and objects with isomorphic
components are isomorphic.

## Main results

* `InfinityCat.exists_iso_components_of_isEquivalence`
* `InfinityCat.nonempty_iso_of_components_of_isEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {ι : Type*} {K : SSet.{u}} {Z : ι → SSet.{u}} [HasProduct Z] {F : ∀ i, K ⟶ Z i}
  (h : IsEquivalence (Pi.lift F))

include h

/-- Every family of objects of the factors comes from an object. -/
theorem exists_iso_components_of_isEquivalence (z : ∀ i, (Z i) _⦋0⦌) :
    ∃ x : K _⦋0⦌, ∀ i, Nonempty (hoObj ((F i).app _ x) ≅ hoObj (z i)) := by
  have := isEquivalence_hoFunctor_map h
  let T : (∏ᶜ Z) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (z i))
  let Φ := (hoFunctor.map (Pi.lift F)).toFunctor
  obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (Φ.objPreimage (hoObj T))
  refine ⟨x, fun i => ?_⟩
  have hF : (F i).app (op ⦋0⦌) x = (Pi.π Z i).app _ ((Pi.lift F).app _ x) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) x) (Pi.lift_π F i)).symm
  have hT : z i = (Pi.π Z i).app _ T := by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  exact ⟨eqToIso (congrArg hoObj hF) ≪≫ (hoFunctor.map (Pi.π Z i)).toFunctor.mapIso
    (eqToIso (congrArg Φ.obj hx) ≪≫ Φ.objObjPreimageIso (hoObj T)) ≪≫
      eqToIso (congrArg hoObj hT.symm)⟩

/-- Objects with isomorphic components are isomorphic. -/
theorem nonempty_iso_of_components_of_isEquivalence [∀ i, Quasicategory (Z i)] {x y : K _⦋0⦌}
    (e : ∀ i, Nonempty (hoObj ((F i).app _ x) ≅ hoObj ((F i).app _ y))) :
    Nonempty (hoObj x ≅ hoObj y) := by
  have := isEquivalence_hoFunctor_map h
  obtain ⟨hK, hP, -⟩ := h
  choose g hg using fun i => TwoCells.exists_homMk_eq (e i).some.hom
  have hπ : ∀ i w, (Pi.π Z i).app (op ⦋0⦌) ((Pi.lift F).app _ w) = (F i).app _ w := fun i w =>
    congrArg (fun φ => φ.app (op ⦋0⦌) w) (Pi.lift_π F i)
  let γ : Edge ((Pi.lift F).app _ x) ((Pi.lift F).app _ y) := Edge.mk
    (SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (g i).edge))
    (pi_obj_ext _ _ _ fun i => by
      rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply, hπ]
      exact (g i).src_eq)
    (pi_obj_ext _ _ _ fun i => by
      rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply, hπ]
      exact (g i).tgt_eq)
  have hγ : IsInvertibleEdge γ := isInvertibleEdge_pi γ fun i => by
    refine isInvertibleEdge_of_edge_eq ?_
      ((isInvertibleEdge_iff_isIso_class (g i)).2 ((hg i).symm ▸ (e i).some.isIso_hom))
    change _ = (Pi.π Z i).app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  have := (isInvertibleEdge_iff_isIso_class γ).1 hγ
  exact ⟨(hoFunctor.map (Pi.lift F)).toFunctor.preimageIso
    (@asIso _ _ _ _ _ this)⟩

end InfinityCat
