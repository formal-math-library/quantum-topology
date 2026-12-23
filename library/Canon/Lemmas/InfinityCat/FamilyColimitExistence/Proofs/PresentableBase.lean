import Canon.Lemmas.InfinityCat.FamilyColimitExistence.BaseIso
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.PresentableCartesian

/-!
# Families over a base isomorphic to the nerve of an essentially small category

The Cartesian sections of a family of presentable infinity-categories with colimit preserving
transport form a presentable infinity-category with right adjoint values, for a base isomorphic
to the nerve of a category equivalent to a small one (Lurie, *Higher topos theory*,
Theorem 5.5.3.18).

## Main results

* `InfinityCat.exists_isPresentable_cartesianSections_of_iso`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

variable {B B' : Type u} [Category.{0} B] [Category.{0} B'] [Small.{w} B'] {X S : SSet.{u}}
  {q : X ⟶ S}

/-- **Cartesian sections over a base isomorphic to an essentially small nerve.** -/
theorem exists_isPresentable_cartesianSections_of_iso (φ : S ≅ nerve B) (e : B' ≌ B)
    (hq : IsCoCartesianFibration q)
    (hfib : ∀ s, ∃ _ : (fibre q s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre q s : SSet.{u}))
    (hF : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre q s : SSet.{u}) ⟶ fibre q t),
      IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{w} T) [InnerFibration q] :
    IsPresentable.{w} (cartesianSectionsQCat q).obj ∧
      ∀ s, ∃ (hD : Quasicategory (fibre q s : SSet.{u}))
        (L : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ cartesianSectionsQCat q),
        Nonempty (Adjunction L (ObjectProperty.homMk (cartesianSectionsValue q s))) := by
  have hp := BaseIso.isCoCartesianFibration q φ hq
  have := hp.1
  have hfib' : ∀ t, ∃ _ : (fibre (q ≫ φ.hom) t : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre (q ≫ φ.hom) t : SSet.{u}) := fun t => by
    rw [show t = φ.hom.app _ (φ.inv.app _ t) by
      rw [← NatTrans.comp_app_apply, φ.inv_hom_id]; rfl, fibre_comp_of_isIso q φ.hom]
    exact hfib _
  have hF' : ∀ (s t : (nerve B) _⦋0⦌) (f : Edge s t)
      (T : (fibre (q ≫ φ.hom) s : SSet.{u}) ⟶ fibre (q ≫ φ.hom) t),
      IsAssociatedFunctor (q ≫ φ.hom) f T → SSet.PreservesSmallColimits.{w} T :=
    BaseIso.of_isAssociatedFunctor q φ
      (P := fun {_ _} F => SSet.PreservesSmallColimits.{w} F) hF
  obtain ⟨Θ, hΘ, hval⟩ := BaseIso.exists_isIso_cartesianSections q φ
  have hK := isPresentable_cartesianSections hp hfib' hF' e
  have hP : IsPresentable.{w} (cartesianSectionsQCat q).obj :=
    (isEquivalence_of_isIso Θ).isPresentable_iff.2 hK
  refine ⟨hP, fun s => ?_⟩
  obtain ⟨hD, hs⟩ := hfib s
  suffices key : ∀ (A : X.Subcomplex), A = fibre q s →
      ∀ V : (cartesianSections (q ≫ φ.hom) : SSet.{u}) ⟶ A,
      IsRightMap.{w} V →
      Θ ≫ V ≫ A.ι = cartesianSectionsValue q s ≫ (fibre q s).ι →
      IsRightMap.{w} (cartesianSectionsValue q s) by
    have hr := key _ (fibre_comp_of_isIso q φ.hom s)
      (cartesianSectionsValue (q ≫ φ.hom) (φ.hom.app _ s))
      (isRightMap_cartesianSectionsValue hp hfib' hF' e (φ.hom.app _ s)) (hval s)
    obtain ⟨L', -, ha⟩ := IsRightMap.exists_leftAdjoint hs hP hr
    exact ⟨hD, ObjectProperty.homMk L', ha⟩
  rintro A rfl V hV hΘV
  have : Θ ≫ V = cartesianSectionsValue q s :=
    (cancel_mono (fibre q s).ι).1 ((Category.assoc _ _ _).trans hΘV)
  exact this ▸ isRightMap_comp (isEquivalence_of_isIso Θ).isRightMap hV

end InfinityCat
