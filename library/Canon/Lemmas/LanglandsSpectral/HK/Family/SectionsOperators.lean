import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# Sections with all tuples as categories of operators

For a family of symmetric monoidal infinity-categories the homotopy category of the coCartesian
sections along a space, with all tuples, is a category of operators, and pullback along a map of
spaces preserves universal arrows.  The value of a section on a map of parts that keeps the level
is a universal arrow.

## Main results

* `LanglandsSpectral.isOperatorCategory_sectionsIndex`
* `LanglandsSpectral.sectionsOperatorMap`
* `LanglandsSpectral.PartTransport.isUniversalArrow_valueHom_of_level_eq`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {B E K K' : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}}
  (hq : IsCoCartesianFamily p)

/-- The coCartesian sections along a space, with all tuples, as a symmetric monoidal
infinity-category. -/
abbrev sectionsCategory (a : K ⟶ B) : SymmetricMonoidalInfinityCategory.{w} :=
  ⟨sectionsOn p a, coCartesianSectionsProj p (a ▷ NFin.{w}), hq.isSymmetricMonoidal_sections a⟩

include hq in
/-- **Sections along a space form a category of operators.** -/
theorem isOperatorCategory_sectionsIndex (a : K ⟶ B) :
    IsOperatorCategory (sectionsIndex p a) :=
  isOperatorCategory_homotopyIndex (sectionsCategory hq a)

include hq in
/-- Pullback of sections is symmetric monoidal. -/
theorem isSymMonFunctor_sectionsPullback {a : K ⟶ B} {a' : K' ⟶ B} (f : K' ⟶ K)
    (hf : f ≫ a = a') :
    IsSymMonFunctor (coCartesianSectionsProj p (a ▷ NFin.{w}))
      (coCartesianSectionsProj p (a' ▷ NFin.{w})) (sectionsPullback p f hf) := by
  have key : ∀ (g : K' ⊗ NFin.{w} ⟶ B ⊗ NFin.{w}) (_ : f ▷ _ ≫ a ▷ _ = g)
      (s : (coCartesianSections p (a ▷ NFin.{w}) : SSet.{w}) ⟶ coCartesianSections p g),
      s ≫ (coCartesianSections p g).ι =
          (coCartesianSections p _).ι ≫ (MonoidalClosed.pre f).app E ▷ NFin.{w} →
        IsSymMonFunctor (coCartesianSectionsProj p (a ▷ NFin.{w})) (coCartesianSectionsProj p g)
          s := by
    rintro g rfl s hs
    obtain rfl : s = coCartesianSectionsRestrict p (a ▷ NFin.{w}) f := by
      rw [← cancel_mono (coCartesianSections p _).ι, hs, coCartesianSectionsRestrict,
        SSet.Subcomplex.lift_ι]
    exact hq.isSymMonFunctor_restrict a f
  exact key _ (by rw [← MonoidalCategory.comp_whiskerRight, hf]) _ (sectionsPullback_ι p f hf)

/-- Pullback of sections as a map of categories of operators. -/
def sectionsOperatorMap {a : K ⟶ B} {a' : K' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a') :
    OperatorMap (sectionsIndex p a) (sectionsIndex p a') :=
  ofSymMon (C := sectionsCategory hq a) (D := sectionsCategory hq a')
    (f := sectionsPullback p f hf) (isSymMonFunctor_sectionsPullback hq f hf)

/-- Its functor is pullback on homotopy categories. -/
theorem sectionsOperatorMap_functor {a : K ⟶ B} {a' : K' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a') :
    (sectionsOperatorMap hq f hf).functor = sectionsFunctor p f hf :=
  rfl

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s)

include hq in
/-- **The arrow of sections of a map of parts that keeps the level is universal.** -/
theorem PartTransport.isUniversalArrow_valueHom_of_level_eq {x y : SubOperation π σ} {f : x ⟶ y}
    (h : PartTransport ω β f) (hl : x.level = y.level) :
    IsUniversalArrow (PartSections.index ω β p x) (h.valueHom hs) := by
  refine isUniversalArrow_edgeClass (sectionsCategory hq (partSpace.base ω β x))
    (e := h.valueEdge hs) ?_
  have := quasicategory_tensor_NFin B
  refine (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_
  have hu := congrArg (fun r => r.app (op ⦋1⦌)
      ((partSpace ω x).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))
    (uncurry_partsValue (partEdge f) h.path h.path_toOperation _ h.path_base hs)
  rw [uncurry_eq_familiesMap] at hu
  refine Eq.mpr (congrArg (IsCoCartesianEdge p) hu) (hs.2 _ ?_)
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω)
        (snd _ _ ≫ partEdge f) h.path _ :
        partsPoints (partEdge f) h.path h.path_toOperation ≫ _ = _) (op ⦋1⦌))
      (((partSpace ω x).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) :
        (partSpace ω x ⊗ (Δ[1] : SSet.{w})) _⦋1⦌)
  refine (congrArg SubOperation.IsLevelEdge h₁).mpr ?_
  change SubOperation.IsLevelEdge ((partEdge f).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  exact hl

end LanglandsSpectral
