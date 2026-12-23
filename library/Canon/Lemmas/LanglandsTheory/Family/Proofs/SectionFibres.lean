import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback

/-!
# Sections of modules at one position

The coCartesian sections of the modules over dg algebras along a map of spaces, taken at one
position, form a stable infinity-category, and pullback along maps of spaces is exact there.

See more: Lurie, *Higher algebra*, Theorem 1.1.4.4.

## Main results

* `LanglandsTheory.isStableCategory_fibre_sectionsOn`
* `LanglandsTheory.preservesColimitsOfShape_fibre_sectionsPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {K K' : SSet.{u + 1}}

variable (k) in
/-- The modules over dg algebras at one position form a coCartesian fibration. -/
theorem isCoCartesianFibration_moduleOneProj : IsCoCartesianFibration (moduleOneProj k) :=
  (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj

/-- A finite shape is small. -/
theorem small_of_finite (L : SSet.{u + 1}) [L.Finite] (n : SimplexCategoryᵒᵖ) :
    Small.{u} (L.obj n) :=
  Countable.toSmall _

/-- Along every edge of algebras a transport of modules preserves small colimits and zero
objects. -/
theorem exists_moduleTransport {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t) :
    ∃ F : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) ⟶
        InfinityCat.fibre (moduleOneProj k) t,
      IsAssociatedFunctor (moduleOneProj k) f F ∧
        (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L F) ∧
        ∀ v, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) v →
          IsZeroVertex (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) (F.app _ v) :=
  have := quasicategory_dgAlgebra k
  exists_isAssociatedFunctor_moduleOne exists_isPresentable_moduleCategory
    (isCoCartesianFibration_moduleFamilyProj k) (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange f

/-- **The sections at one position are stable.** -/
theorem isStableCategory_fibre_sectionsOn (a : K ⟶ DGAlgebra k) :
    IsStableCategory (InfinityCat.fibre
      (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) :
        SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Ψ, -⟩ := exists_iso_fibre_coCartesianSections
    (isCoCartesianFibration_moduleFamilyProj k) (NFin.pt.{u + 1} 1) a
  refine isStableCategory_of_iso Ψ (isStableCategory_coCartesianSections
    (q := moduleOneProj k) (isCoCartesianFibration_moduleOneProj k) rfl
    (isStableCategory_moduleOne fun R => isStableCategory_moduleCategory R)
    (fun v => exists_isFinalCone_moduleOne exists_isPresentable_moduleCategory v
      (small_of_finite _))
    (fun v => hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory v
      (small_of_finite _))
    fun f => ?_)
  obtain ⟨F, hF, hFc, hF₀⟩ := exists_moduleTransport f
  exact ⟨F, hF, hFc _ (small_of_finite _), hF₀⟩

variable {a : K ⟶ DGAlgebra k} {a' : K' ⟶ DGAlgebra k} (f : K' ⟶ K) (hf : f ≫ a = a')

/-- The value of a pulled back family is the value at the image. -/
theorem sectionsPullback_eval {B E P P' : SSet.{u}} {p : E ⟶ B ⊗ NFin.{u}} {b : P ⟶ B}
    {b' : P' ⟶ B} (g : P' ⟶ P) (hg : g ≫ b = b') (x : P' _⦋0⦌) :
    sectionsPullback p g hg ≫ coCartesianSectionsEval p (b' ▷ NFin.{u}) x =
      coCartesianSectionsEval p (b ▷ NFin.{u}) (g.app _ x) := by
  have h : sectionsPullback p g hg ≫ (coCartesianSections p (b' ▷ NFin.{u})).ι ≫ fst _ _ =
      ((coCartesianSections p (b ▷ NFin.{u})).ι ≫ fst _ _) ≫ (MonoidalClosed.pre g).app E := by
    rw [reassoc_of% (sectionsPullback_ι p g hg), whiskerRight_fst, Category.assoc]
  rw [coCartesianSectionsEval, coCartesianSectionsEval, comp_lift_assoc, comp_const,
    Category.comp_id, ← const_comp, ← lift_whiskerRight_assoc, ← MonoidalClosed.uncurry_pre_app,
    ← h, MonoidalClosed.uncurry_natural_left (sectionsPullback p g hg),
    lift_whiskerLeft_assoc, Category.id_comp]

/-- Pullback at one position preserves colimits of small shapes. -/
theorem preservesColimitsOfShape_fibre_sectionsPullback
    {q : sectionsOn (moduleFamilyProj k) a ⟶ NFin.{u + 1}}
    (hq : coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}) = q)
    (G : (InfinityCat.fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ InfinityCat.fibre
      (coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1))
    (hG : G ≫ (InfinityCat.fibre _ _).ι =
      (InfinityCat.fibre q _).ι ≫ sectionsPullback (moduleFamilyProj k) f hf)
    {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) :
    InfinityCat.PreservesColimitsOfShape L G := by
  subst hq
  have := quasicategory_dgAlgebra k
  refine preservesColimitsOfShape_coCartesianSectionsRestrict
    (isCoCartesianFibration_moduleFamilyProj k) _
    (fun v => hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory v hL)
    (fun e => ?_) f hf G fun x => ?_
  · obtain ⟨F, hF, hFc, -⟩ := exists_moduleTransport e
    exact ⟨F, hF, hFc L hL⟩
  · rw [← Category.assoc, hG, Category.assoc]
    exact congrArg ((InfinityCat.fibre _ _).ι ≫ ·) (sectionsPullback_eval f hf x)

end LanglandsTheory

end
