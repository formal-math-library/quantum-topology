import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows to a product of functors

A pair of universal arrows is universal to the product of the two functors: a family under the
pair is a pair of families, so an extension in each factor gives one in the product.

## Main results

* `InfinityCat.IsUniversalArrow.prodMk`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A pair of universal arrows is universal to the product of the functors. -/
theorem IsUniversalArrow.prodMk {C₁ C₂ D₁ D₂ : SSet.{u}} [Quasicategory C₁] [Quasicategory C₂]
    [Quasicategory D₁] [Quasicategory D₂] {G₁ : D₁ ⟶ C₁} {G₂ : D₂ ⟶ C₂} {c₁ : C₁ _⦋0⦌}
    {c₂ : C₂ _⦋0⦌} {d₁ : D₁ _⦋0⦌} {d₂ : D₂ _⦋0⦌} {e₁ : Edge c₁ (G₁.app _ d₁)}
    {e₂ : Edge c₂ (G₂.app _ d₂)} (h₁ : IsUniversalArrow G₁ e₁) (h₂ : IsUniversalArrow G₂ e₂)
    {e : Edge ((c₁, c₂) : (C₁ ⊗ C₂) _⦋0⦌) ((G₁ ⊗ₘ G₂).app _ (d₁, d₂))}
    (he : e.edge = (e₁.edge, e₂.edge)) : IsUniversalArrow (G₁ ⊗ₘ G₂) e := by
  have := quasicategory_tensorObj C₁ C₂
  have := quasicategory_tensorObj D₁ D₂
  refine underObjects.isUniversalArrow_of_isStronglyInitial ?_
  let G := G₁ ⊗ₘ G₂
  let c : (C₁ ⊗ C₂) _⦋0⦌ := (c₁, c₂)
  let p₁ : underObjects G c ⟶ underObjects G₁ c₁ :=
    underObjects.mk (underObjects.base G c ≫ fst _ _)
      (underObjects.homotopy (𝟙 _) ≫ fst _ _)
      (by rw [reassoc_of% (underObjects.homotopy_ends _).1, const_comp]; rfl)
      (by
        rw [reassoc_of% (underObjects.homotopy_ends _).2]
        simp [G])
  let p₂ : underObjects G c ⟶ underObjects G₂ c₂ :=
    underObjects.mk (underObjects.base G c ≫ snd _ _)
      (underObjects.homotopy (𝟙 _) ≫ snd _ _)
      (by rw [reassoc_of% (underObjects.homotopy_ends _).1, const_comp]; rfl)
      (by
        rw [reassoc_of% (underObjects.homotopy_ends _).2]
        simp [G])
  have hp : ∀ {Z : SSet.{u}} (f : Z ⟶ underObjects G c),
      underObjects.homotopy (f ≫ p₁) = underObjects.homotopy f ≫ fst _ _ ∧
      underObjects.homotopy (f ≫ p₂) = underObjects.homotopy f ≫ snd _ _ ∧
      (f ≫ p₁) ≫ underObjects.base _ _ = (f ≫ underObjects.base G c) ≫ fst _ _ ∧
      (f ≫ p₂) ≫ underObjects.base _ _ = (f ≫ underObjects.base G c) ≫ snd _ _ := fun {Z} f => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← Category.assoc,
        ← underObjects.homotopy_comp, Category.comp_id]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← Category.assoc,
        ← underObjects.homotopy_comp, Category.comp_id]
    · rw [Category.assoc, underObjects.mk_base, Category.assoc]
    · rw [Category.assoc, underObjects.mk_base, Category.assoc]
  have hv₁ : p₁.app _ (underObjects.ofEdge e) = underObjects.ofEdge e₁ := by
    refine (SSet.yonedaEquiv_comp _ p₁).symm.trans
      (congrArg SSet.yonedaEquiv (underObjects.hom_ext ?_ ?_))
    · rw [(hp _).2.2.1, underObjects.mk_base, underObjects.mk_base]
      rfl
    · rw [(hp _).1, underObjects.homotopy_mk, underObjects.homotopy_mk, Category.assoc,
        SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun t => snd _ _ ≫ SSet.yonedaEquiv.symm t)
        (congrArg Prod.fst he)
  have hv₂ : p₂.app _ (underObjects.ofEdge e) = underObjects.ofEdge e₂ := by
    refine (SSet.yonedaEquiv_comp _ p₂).symm.trans
      (congrArg SSet.yonedaEquiv (underObjects.hom_ext ?_ ?_))
    · rw [(hp _).2.2.2, underObjects.mk_base, underObjects.mk_base]
      rfl
    · rw [(hp _).2.1, underObjects.homotopy_mk, underObjects.homotopy_mk, Category.assoc,
        SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun t => snd _ _ ≫ SSet.yonedaEquiv.symm t)
        (congrArg Prod.snd he)
  intro n σ hσ
  obtain ⟨l₁, hl₁⟩ := underObjects.isStronglyInitial_of_isUniversalArrow h₁ n (σ ≫ p₁)
    (by rw [NatTrans.comp_app_apply, hσ, hv₁])
  obtain ⟨l₂, hl₂⟩ := underObjects.isStronglyInitial_of_isUniversalArrow h₂ n (σ ≫ p₂)
    (by rw [NatTrans.comp_app_apply, hσ, hv₂])
  refine ⟨underObjects.mk (lift (l₁ ≫ underObjects.base _ _) (l₂ ≫ underObjects.base _ _))
    (lift (underObjects.homotopy l₁) (underObjects.homotopy l₂)) ?_ ?_,
    underObjects.hom_ext ?_ ?_⟩
  · rw [comp_lift, (underObjects.homotopy_ends l₁).1, (underObjects.homotopy_ends l₂).1]
    rfl
  · rw [comp_lift, (underObjects.homotopy_ends l₁).2, (underObjects.homotopy_ends l₂).2,
      lift_map]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (underObjects.mk_base _ _ _ _)).trans
      ((comp_lift _ _ _).trans ?_))
    refine (congrArg₂ lift ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl₁))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl₂))).trans ?_
    rw [(hp σ).2.2.1, (hp σ).2.2.2]
    exact (comp_lift _ _ _).symm.trans ((congrArg (_ ≫ ·) lift_fst_snd).trans (Category.comp_id _))
  · refine (underObjects.homotopy_comp _ _).trans ((congrArg (_ ≫ ·)
      (underObjects.homotopy_mk _ _ _ _)).trans ((comp_lift _ _ _).trans ?_))
    refine (congrArg₂ lift ((underObjects.homotopy_comp _ _).symm.trans
      (congrArg (fun t => underObjects.homotopy t) hl₁)) ((underObjects.homotopy_comp _ _).symm.trans
      (congrArg (fun t => underObjects.homotopy t) hl₂))).trans ?_
    rw [(hp σ).1, (hp σ).2.1]
    exact (comp_lift _ _ _).symm.trans ((congrArg (_ ≫ ·) lift_fst_snd).trans (Category.comp_id _))

end InfinityCat
