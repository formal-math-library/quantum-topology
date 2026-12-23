import Canon.InfinityCat.BeckChevalleyDescent
import Canon.Lemmas.InfinityCat.Proofs.LimitPresentation

/-!
# The totalisation is a limit of infinity-categories

The totalisation of an augmented cosimplicial infinity-category is defined as an infinity-category
of coCartesian sections.  It is the limit, in the infinity-category of infinity-categories, of
every diagram on the simplex category that classifies the fibration, the projections being the
evaluations of sections.

## Main results

* `InfinityCat.exists_isEquivalence_totalization`

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

variable {X : SSet.{u}}

/-- A limit of a restricted diagram of infinity-categories is the infinity-category of sections over
the smaller shape of every fibration that the diagram classifies. -/
theorem exists_isEquivalence_sections_restrict {A K : SSet.{u}} [Quasicategory A] (π : K ⟶ A)
    {D : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ CatInfty.{u}} {q : X ⟶ A} {e : catElements D ⟶ X}
    (he : IsClassifyingEquivalence D q e)
    (c : DiagramLimit (SSet.uliftFunctor.{u + 1, u}.map π ≫ D)) :
    ∃ θ : (CatInfty.obj c.apex).obj ⟶
        (coCartesianSections q (fst K (Δ[0] : SSet.{u}) ≫ π) : SSet.{u}),
      IsEquivalence θ ∧ ∀ k : K _⦋0⦌, AreNaturallyEquivalentOver q
        (θ ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u}) ≫ π) k)
        ((CatInfty.functor (c.leg ⟨k⟩)).hom ≫ catElements.inclusion D (π.app _ k) ≫ e) := by
  have h : SSet.uliftFunctor.{u + 1, u}.map (𝟙 A) ≫ D = D := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have ha : IsEquivalence (coCartesianSectionsRestrict (catElements.proj D)
      (fst K (Δ[0] : SSet.{u}) ≫ π) (𝟙 K)) := by
    have := (isCoCartesianFibration_catElementsProj D).1
    have := HomInitial.quasicategory_point.{u}
    have hg : fst K (Δ[0] : SSet.{u}) ≫ π = 𝟙 K ▷ Δ[0] ≫ fst K (Δ[0] : SSet.{u}) ≫ π := by
      rw [id_whiskerRight, Category.id_comp]
    have hr : coCartesianSectionsRestrict (catElements.proj D) (fst K (Δ[0] : SSet.{u}) ≫ π) (𝟙 K) =
        Subcomplex.homOfLE (congrArg (coCartesianSections (catElements.proj D)) hg).le := by
      refine (cancel_mono (Subcomplex.ι _)).1 ((Subcomplex.lift_ι _ _).trans ?_)
      rw [Subcomplex.homOfLE_ι, MonoidalClosed.pre_id, NatTrans.id_app, id_whiskerRight,
        Category.comp_id]
    exact hr ▸ isEquivalence_homOfLE_of_eq hg _
  have key : ∀ (E : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ CatInfty.{u}),
      SSet.uliftFunctor.{u + 1, u}.map (𝟙 A) ≫ D = E → ∀ e : catElements E ⟶ X,
      IsClassifyingEquivalence E q e → ∃ θ : (CatInfty.obj c.apex).obj ⟶
        (coCartesianSections q (fst K (Δ[0] : SSet.{u}) ≫ π) : SSet.{u}),
      IsEquivalence θ ∧ ∀ k : K _⦋0⦌, ∃ l : Edge c.apex (E.app _ ⟨π.app _ k⟩),
        l.edge = (c.leg ⟨k⟩).edge ∧ AreNaturallyEquivalentOver q
          (θ ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u}) ≫ π) k)
          ((CatInfty.functor l).hom ≫ catElements.inclusion E (π.app _ k) ≫ e) := by
    rintro E rfl e he
    exact exists_isEquivalence_sections_of_limit (a := 𝟙 K) (b := π)
      ((Category.id_comp _).trans (Category.comp_id _).symm) he ha c
  obtain ⟨θ, hθ, hθe⟩ := key D h e he
  refine ⟨θ, hθ, fun k => ?_⟩
  obtain ⟨l, hl, hle⟩ := hθe k
  obtain rfl : l = c.leg ⟨k⟩ := Edge.ext hl
  exact hle

variable {p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)} [InnerFibration p]

/-- **The totalisation is the limit.** Let the diagram `D` of infinity-categories classify the
augmented cosimplicial infinity-category `p`.  Every limit of `D` over the simplex category is
equivalent to the totalisation of `p`, and its projection to a term is the value of sections. -/
theorem exists_isEquivalence_totalization
    {D : SSet.uliftFunctor.{u + 1, u}.obj (nerve AugDelta.{u}) ⟶ CatInfty.{u}}
    {e : catElements D ⟶ X} (he : IsClassifyingEquivalence D p e)
    (c : DiagramLimit (SSet.uliftFunctor.{u + 1, u}.map AugDelta.inclusion.{u} ≫ D)) :
    ∃ θ : CatInfty.obj c.apex ⟶ totalization p, IsEquivalence θ.hom ∧
      ∀ n : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌, AreNaturallyEquivalentOver p
        (θ.hom ≫ coCartesianSectionsEval p (AugDelta.inclusion.{u} ▷ Δ[0] ≫ fst _ _) n)
        ((CatInfty.functor (c.leg ⟨n⟩)).hom ≫
          catElements.inclusion D (AugDelta.inclusion.{u}.app _ n) ≫ e) := by
  obtain ⟨θ, hθ, hθe⟩ := exists_isEquivalence_sections_restrict AugDelta.inclusion he c
  have h : fst (nerve (AsSmall.{u} SimplexCategory)) (Δ[0] : SSet.{u}) ≫ AugDelta.inclusion =
      AugDelta.inclusion ▷ Δ[0] ≫ fst _ _ := (whiskerRight_fst _ _).symm
  have hle := (congrArg (coCartesianSections p) h).le
  have := HomInitial.quasicategory_point.{u}
  refine ⟨ObjectProperty.homMk (θ ≫ Subcomplex.homOfLE hle),
    hθ.comp (isEquivalence_homOfLE_of_eq h hle), hθe⟩

end InfinityCat
