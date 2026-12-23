import Canon.Lemmas.InfinityCat.FamilyTensor.Evaluation
import Canon.Lemmas.InfinityCat.FamilyTensor.Restriction

/-!
# Global sections of a family pulled to other parameters

For a coCartesian family over `S` and maps `g : K ⟶ P`, `f : P ⟶ S`, the coCartesian sections
along `f` go symmetric monoidally to the global sections of the family over `K` along `g ≫ f`, a
section to the one with the same values.

## Main results

* `InfinityCat.familyOver.exists_pulledSections`: the functor, given by its family.
* `InfinityCat.familyOver.sectionMap_toTotal_pulled`: its values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S]
  (hq : IsCoCartesianFamily q) (f : P ⟶ S) (g : K ⟶ P)

/-- **Sections along `f` pull to the global sections over `K`.** -/
theorem exists_pulledSections :
    ∃ ρ : (coCartesianSections q (f ▷ NFin.{u}) : SSet.{u}) ⟶
        (sectionsCategory hq (g ≫ f) (𝟙 K)).total,
      IsSymMonFunctor (coCartesianSectionsProj q (f ▷ NFin.{u}))
        (sectionsCategory hq (g ≫ f) (𝟙 K)).proj ρ ∧
      K ◁ ρ ≫ familiesMap q ((𝟙 K) ▷ NFin.{u} ≫ (g ≫ f) ▷ NFin.{u}) =
        g ▷ _ ≫ familiesMap q (f ▷ NFin.{u}) := by
  have := quasicategory_tensor_NFin S
  let G := f ▷ NFin.{u}
  let C : SSet.{u} := (coCartesianSections q G : SSet.{u})
  obtain ⟨ρ, hρ, hρp⟩ := exists_hom_coCartesianSections (q := q)
    (g := (𝟙 K) ▷ NFin.{u} ≫ (g ≫ f) ▷ NFin.{u}) (g ▷ C ≫ familiesMap q G)
    (coCartesianSectionsProj q G)
    (by
      rw [Category.assoc, familiesMap_comp, ← whisker_exchange_assoc,
        MonoidalCategory.id_whiskerRight, Category.id_comp, comp_whiskerRight])
    (fun e y => isCoCartesianEdge_familiesMap (g.app _ e) y)
  have hfam := (uncurry_eq_familiesMap _).symm.trans hρ
  refine ⟨ρ, ⟨hρp, fun e he => (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun k => ?_⟩, hfam⟩
  have hk := (hq.1.isCoCartesianEdge_familiesProj_iff e).1 he (g.app _ k)
  rw [← σ_naturality_apply] at hk
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr hk
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hfam (op ⦋1⦌))
    ((K.σ 0 k, e) : (K ⊗ C : SSet.{u}) _⦋1⦌)

variable {hq f g} {ρ : (coCartesianSections q (f ▷ NFin.{u}) : SSet.{u}) ⟶
    (sectionsCategory hq (g ≫ f) (𝟙 K)).total}
  (hρ : ρ ≫ (sectionsCategory hq (g ≫ f) (𝟙 K)).proj = coCartesianSectionsProj q (f ▷ NFin.{u}))
  (hfam : K ◁ ρ ≫ familiesMap q ((𝟙 K) ▷ NFin.{u} ≫ (g ≫ f) ▷ NFin.{u}) =
    g ▷ _ ≫ familiesMap q (f ▷ NFin.{u}))

include hfam in
/-- **The pulled section has the same values.** -/
theorem sectionMap_toTotal_pulled
    (b : (underlying (coCartesianSectionsProj q (f ▷ NFin.{u})) : SSet.{u}) _⦋0⦌) :
    sectionMap q (g ≫ f) (NFin.pt 1) (𝟙 K)
        ((InfinityCat.underlyingMap ρ hρ).app _ b) ≫ toTotal q (g ≫ f) (NFin.pt 1) =
      g ≫ CartesianMonoidalCategory.lift (𝟙 P) (SSet.const b.1) ≫
        familiesMap q (f ▷ NFin.{u}) := by
  have hb : ((InfinityCat.underlyingMap ρ hρ).app _ b).1 = ρ.app _ b.1 := by
    have h := underlyingMap_ι ρ hρ
    exact congrArg (fun m : (underlying (coCartesianSectionsProj q (f ▷ NFin.{u})) : SSet.{u}) ⟶
      (sectionsCategory hq (g ≫ f) (𝟙 K)).total => m.app (op ⦋0⦌) b) h
  rw [sectionMap, Category.assoc, sectionFamily_toTotal]
  change CartesianMonoidalCategory.lift (𝟙 K) _ ≫
    K ◁ (sectionsAt q _ (NFin.pt 1)).ι ≫ familiesMap q _ = _
  rw [lift_whiskerLeft_assoc, const_comp]
  change CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (((InfinityCat.underlyingMap ρ hρ).app
    _ b).1)) ≫ _ = _
  rw [hb, ← const_comp b.1 ρ, ← lift_whiskerLeft_assoc, hfam, lift_whiskerRight_assoc,
    Category.id_comp, ← Category.assoc g, comp_lift, Category.comp_id, comp_const]

end InfinityCat.familyOver

end
