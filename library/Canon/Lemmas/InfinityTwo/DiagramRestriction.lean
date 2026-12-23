import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.MarkedDescent.Equivalence
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityTwo.SimplexChains

/-!
# Restriction of diagrams

The diagrams of shape `K` in a simplicial object of quasicategories are the coCartesian sections of
its total space over the simplices of `K`. Restriction along a monomorphism of shapes is an
isofibration.

## Main results

* `AdditionalLemmas.InfinityTwo.isCoCartesianFibration_totalSpace`
* `AdditionalLemmas.InfinityTwo.isIsofibration_diagrams_map`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.MarkedPair

namespace AdditionalLemmas.InfinityTwo

variable {T : SimplicialObject SSet.{u}}

/-- The total space of a simplicial object of quasicategories is a coCartesian fibration. -/
theorem isCoCartesianFibration_totalSpace (hT : ∀ a, Quasicategory (T.obj a)) :
    IsCoCartesianFibration (totalSpace.proj T) := by
  have := Monadicity.isCoCartesianFibration_proj_comp (F := seqDiagram T) (fun i => hT _) (𝟙 _)
  rwa [Category.comp_id] at this

variable {X B K K' : SSet.{u}} {q : X ⟶ B}

/-- Restriction of coCartesian sections along a monomorphism is an isofibration. -/
theorem isIsofibration_coCartesianSectionsRestrictTo [Quasicategory B]
    (hq : IsCoCartesianFibration q) {g : K ⊗ (Δ[0] : SSet.{u}) ⟶ B}
    {g₁ : K' ⊗ (Δ[0] : SSet.{u}) ⟶ B}
    (a : K' ⟶ K) [Mono a] (h : a ▷ _ ≫ g = g₁) :
    InfinityCat.IsIsofibration (coCartesianSectionsRestrictTo q a h) := by
  have := HomInitial.quasicategory_point.{u}
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let r := coCartesianSectionsRestrictTo q a h
  have hr : r ≫ coCartesianSectionsProj q g₁ = coCartesianSectionsProj q g :=
    coCartesianSectionsRestrictTo_proj a h
  let F : (sectionsAt q g pt : SSet.{u}) ⟶ (sectionsAt q g₁ pt : SSet.{u}) := fibreMap r hr pt
  have hF : F ≫ (sectionsAt q g₁ pt).ι = (sectionsAt q g pt).ι ≫ r := Subcomplex.lift_ι _ _
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g) pt
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g₁) pt
  have hF' : InfinityCat.IsIsofibration F :=
    isIsofibration_restrict hq h (whiskerLeft_sectionFamily_of_pre (by
      rw [reassoc_of% hF, ← Category.assoc r, coCartesianSectionsRestrictTo_ι, Category.assoc,
        whiskerRight_fst, Category.assoc, Category.assoc]))
  have := hF'.1
  have := hF'.2.1
  have e : r = inv (sectionsAt q g pt).ι ≫ F ≫ (sectionsAt q g₁ pt).ι := by
    rw [hF, IsIso.inv_hom_id_assoc]
  have hX : Quasicategory (coCartesianSections q g : SSet.{u}) :=
    quasicategory_of_iso (asIso (sectionsAt q g pt).ι)
  change InfinityCat.IsIsofibration r
  exact e ▸ (isIsofibration_isoMap _).trans (hF'.trans (isIsofibration_isoMap _))

/-- A monomorphism of simplicial sets gives one of the nerves of the categories of simplices. -/
instance mono_simplicesMap {K L : SSet.{u}} (f : K ⟶ L) [Mono f] : Mono (simplicesMap f) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun s t h => ?_
  let s' : ComposableArrows K.Elements d.unop.len := s
  let t' : ComposableArrows K.Elements d.unop.len := t
  have h : s' ⋙ CategoryOfElements.map f = t' ⋙ CategoryOfElements.map f := h
  refine simplexChain_ext (s := s') (t := t') (congrArg (· ⋙ CategoryOfElements.π L) h) ?_
  have key : ∀ p p' : K.Elements,
      (CategoryOfElements.map f).obj p = (CategoryOfElements.map f).obj p' → p = p' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain rfl : a = b := congrArg Sigma.fst h
    exact congrArg (Sigma.mk a) ((mono_iff_injective (f.app a)).1 inferInstance
      (eq_of_heq (Sigma.mk.inj h).2))
  exact key _ _ (Functor.congr_obj h 0)

/-- Restriction of diagrams along a monomorphism is an isofibration. -/
theorem isIsofibration_diagrams_map (hT : ∀ a, Quasicategory (T.obj a)) {K L : SSet.{u}} (f : K ⟶ L)
    [Mono f] : InfinityCat.IsIsofibration ((diagrams T).map f.op) := by
  exact isIsofibration_coCartesianSectionsRestrictTo (isCoCartesianFibration_totalSpace hT) _
    (simplicesMap_proj f)

end AdditionalLemmas.InfinityTwo
