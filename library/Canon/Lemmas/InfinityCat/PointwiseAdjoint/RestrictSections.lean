import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionFamilies
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Restriction of coCartesian sections, and objects under a vertex after an isomorphism

Restriction along a map `a` of the bases is a map of the coCartesian sections over a vertex of
the parameters, determined by its effect on families; along an isomorphism it is an isomorphism.
An isomorphism of the target carries objects under a vertex to those under its image, with the
same strongly initial ones.

## Main results

* `InfinityCat.fibreSections.exists_restrict`, `InfinityCat.fibreSections.isIso_restrict`.
* `InfinityCat.underObjects.isStronglyInitial_iff_of_isIso`: transfer along an isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace fibreSections

variable {A B X S Z : SSet.{u}} {q : X ⟶ S} {g : B ⊗ Z ⟶ S} {g' : A ⊗ Z ⟶ S} {t : Z _⦋0⦌}
  {a : A ⟶ B}

/-- Restriction of coCartesian sections along a map of the bases. -/
theorem exists_restrict (hga : a ▷ Z ≫ g = g') :
    ∃ G : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
        (fibre (coCartesianSectionsProj q g') t : SSet.{u}),
      ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
        family (φ ≫ G) = a ▷ T ≫ family φ := by
  obtain ⟨G, hG⟩ := exists_family_eq (q := q) (g := g') (t := t)
    (a ▷ _ ≫ family (𝟙 (fibre (coCartesianSectionsProj q g) t : SSet.{u})))
    (by
      rw [Category.assoc, family_over, whiskerRight_fst_assoc, ← hga, ← Category.assoc a]
      refine congrArg (fst A _ ≫ ·) ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
    (fun e y => isCoCartesianEdge_family _ (a.app _ e) y)
  refine ⟨G, fun {T} φ => ?_⟩
  rw [family_comp, hG, whisker_exchange_assoc, ← family_comp, Category.comp_id]

/-- Restriction along an isomorphism of the bases is an isomorphism. -/
theorem isIso_restrict [IsIso a] (hga : a ▷ Z ≫ g = g')
    {G : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
      (fibre (coCartesianSectionsProj q g') t : SSet.{u})}
    (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
      family (φ ≫ G) = a ▷ T ≫ family φ) : IsIso G := by
  obtain ⟨H, hH⟩ := exists_restrict (q := q) (g := g') (g' := g) (t := t) (a := inv a)
    (by rw [← hga, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp])
  refine ⟨H, hom_ext ?_, hom_ext ?_⟩
  · rw [hH, ← Category.id_comp G, hG, ← comp_whiskerRight_assoc, IsIso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  · rw [hG, ← Category.id_comp H, hH, ← comp_whiskerRight_assoc, IsIso.hom_inv_id,
      id_whiskerRight, Category.id_comp]

end fibreSections

namespace underObjects

variable {C C' D : SSet.{u}} {G : D ⟶ C} {c : C _⦋0⦌} (φ : C ⟶ C') [IsIso φ]

/-- An object under a vertex is strongly initial exactly when its image under an isomorphism
is. -/
theorem isStronglyInitial_iff_of_isIso {v : (underObjects G c) _⦋0⦌}
    {v' : (underObjects (G ≫ φ) (φ.app _ c)) _⦋0⦌}
    (hb : (base (G ≫ φ) (φ.app _ c)).app _ v' = (base G c).app _ v)
    (hh : homotopy (SSet.yonedaEquiv.symm v') = homotopy (SSet.yonedaEquiv.symm v) ≫ φ) :
    IsStronglyInitial v' ↔ IsStronglyInitial v := by
  let Φ : underObjects G c ⟶ underObjects (G ≫ φ) (φ.app _ c) :=
    mk (base G c) (homotopy (𝟙 _) ≫ φ)
      (by rw [← Category.assoc, (homotopy_ends _).1, const_comp])
      (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.assoc])
  let Ψ : underObjects (G ≫ φ) (φ.app _ c) ⟶ underObjects G c :=
    mk (base _ _) (homotopy (𝟙 _) ≫ inv φ)
      (by rw [← Category.assoc, (homotopy_ends _).1, const_comp, ← NatTrans.comp_app_apply,
        IsIso.hom_inv_id, NatTrans.id_app, ConcreteCategory.id_apply])
      (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.assoc,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have : IsIso Φ := by
    refine ⟨Ψ, underObjects.hom_ext ?_ ?_, underObjects.hom_ext ?_ ?_⟩
    · rw [Category.assoc, mk_base, mk_base, Category.id_comp]
    · rw [homotopy_comp, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id,
        homotopy_mk, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, mk_base, mk_base, Category.id_comp]
    · rw [homotopy_comp, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id,
        homotopy_mk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  suffices hv : Φ.app _ v = v' from
    hv ▸ isStronglyInitial_app_iff_of_trivialFibration (φ := Φ) (fun _ _ i _ => inferInstance) v
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  refine underObjects.hom_ext ?_ ?_
  · rw [Category.assoc, mk_base, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hb]
  · rw [homotopy_comp, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id, hh]

end underObjects

end InfinityCat
