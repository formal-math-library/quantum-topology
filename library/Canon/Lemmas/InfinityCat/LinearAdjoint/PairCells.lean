import Canon.Lemmas.InfinityCat.TwoCellsEquivalence

/-!
# 2-cells between families of pairs

Two families of objects of quasicategories that are equivalent to products, with an arrow between
the factors given through an adjunction, are joined by a 2-cell, and this 2-cell has an adjoint
transpose along any functor that commutes with a square up to an invertible 2-cell.

## Main results

* `InfinityCat.TwoCells.exists_pairCell`: the 2-cell between the families.
* `InfinityCat.TwoCells.exists_transposeCell`: the transpose.
* `InfinityCat.TwoCells.exists_copairCell`, `InfinityCat.TwoCells.exists_cotransposeCell`: the
  same for left adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {B P P' Q Q' : SSet.QCat.{u}} {F₁ : P ⟶ P'} {F₀ : Q ⟶ Q'}

/-- An invertible homotopy gives an invertible 2-cell. -/
theorem exists_iso_twoCell {C D : SSet.QCat.{u}} {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) (hh : IsInvertibleTransformation h) :
    ∃ e : f ≅ g, e.hom = twoCell h h₀ h₁ :=
  haveI := isIso_twoCell h h₀ h₁ hh
  ⟨asIso (twoCell h h₀ h₁), rfl⟩

/-- A family `σ` over `B` with constant transport `G n` and a family `σ'` over `B` with constant
transport `n` are joined by a 2-cell over `B` whose transport is the counit at `n`. -/
theorem exists_pairCell {ρ : P ⟶ B} {ρ' : P' ⟶ B} (hρ : F₁ ≫ ρ' = ρ) {T : P ⟶ Q} {T' : P' ⟶ Q'}
    (he : IsEquivalence (lift ρ'.hom T'.hom)) (μ : F₁ ≫ T' ⟶ T ≫ F₀) {G : Q' ⟶ Q}
    (adj : InfinityCat.Adjunction F₀ G) (n : Q'.obj _⦋0⦌) {σ : B ⟶ P} {σ' : B ⟶ P'}
    (i : σ ≫ ρ ≅ 𝟙 B) (i' : σ' ≫ ρ' ≅ 𝟙 B)
    (j : σ ≫ T ⟶ ObjectProperty.homMk (SSet.const (G.hom.app _ n)))
    (j' : σ' ≫ T' ≅ ObjectProperty.homMk (SSet.const n)) :
    ∃ γ : σ ≫ F₁ ⟶ σ', ∀ a : B.obj _⦋0⦌,
      IsIso ((HoCat.functor ρ').map ((toHo.map γ).app (HomotopyCategory.mk a))) ∧
      ∀ (hm : (toHo.obj (ObjectProperty.homMk (SSet.const (G.hom.app _ n)) : B ⟶ Q)).obj
          (HomotopyCategory.mk a) = (HoCat.functor G).obj (HomotopyCategory.mk n))
        (hn : (toHo.obj (ObjectProperty.homMk (SSet.const n) : B ⟶ Q')).obj
          (HomotopyCategory.mk a) = HomotopyCategory.mk n),
      (HoCat.functor T').map ((toHo.map γ).app (HomotopyCategory.mk a)) ≫
          (toHo.map j'.hom).app (HomotopyCategory.mk a) ≫ eqToHom hn =
        (toHo.map μ).app (HomotopyCategory.mk (σ.hom.app _ a)) ≫
          (HoCat.functor F₀).map ((toHo.map j).app (HomotopyCategory.mk a) ≫ eqToHom hm) ≫
            adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk n) := by
  let Φ : P' ⟶ timesQCat B Q' := ObjectProperty.homMk (lift ρ'.hom T'.hom)
  let π₁ : timesQCat B Q' ⟶ B := ObjectProperty.homMk (fst _ _)
  let π₂ : timesQCat B Q' ⟶ Q' := ObjectProperty.homMk (snd _ _)
  have e₁ : ((σ ≫ F₁) ≫ Φ) ≫ π₁ = σ ≫ ρ := by
    subst hρ
    rfl
  let cn : B ⟶ Q' := ObjectProperty.homMk (SSet.const n)
  have e₃ : (ObjectProperty.homMk (SSet.const (G.hom.app _ n)) : B ⟶ Q) ≫ F₀ = cn ≫ G ≫ F₀ :=
    ObjectProperty.hom_ext _ (congrArg (· ≫ F₀.hom) (const_comp n G.hom).symm)
  let εc : G ≫ F₀ ⟶ 𝟙 Q' := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
  let c₁ : ((σ ≫ F₁) ≫ Φ) ≫ π₁ ⟶ (σ' ≫ Φ) ≫ π₁ :=
    eqToHom e₁ ≫ i.hom ≫ i'.inv ≫ eqToHom (show σ' ≫ ρ' = (σ' ≫ Φ) ≫ π₁ from rfl)
  let c₂ : ((σ ≫ F₁) ≫ Φ) ≫ π₂ ⟶ (σ' ≫ Φ) ≫ π₂ :=
    eqToHom (show ((σ ≫ F₁) ≫ Φ) ≫ π₂ = σ ≫ F₁ ≫ T' from rfl) ≫ Bicategory.whiskerLeft σ μ ≫
      eqToHom (Category.assoc σ T F₀).symm ≫ Bicategory.whiskerRight j F₀ ≫ eqToHom e₃ ≫
        Bicategory.whiskerLeft cn εc ≫ eqToHom (Category.comp_id cn) ≫ j'.inv ≫
          eqToHom (show σ' ≫ T' = (σ' ≫ Φ) ≫ π₂ from rfl)
  obtain ⟨c, hc₁, hc₂⟩ := exists_twoCell_pair (f := (σ ≫ F₁) ≫ Φ) (g := σ' ≫ Φ) c₁ c₂
  obtain ⟨γ, hγ⟩ := exists_whiskerRight_eq (Φ := Φ) he c
  refine ⟨γ, fun a => ?_⟩
  let γa := (toHo.map γ).app (HomotopyCategory.mk a)
  have hΦ : (HoCat.functor Φ).map γa = (toHo.map c).app (HomotopyCategory.mk a) := by
    rw [← hγ]
    exact (toHo_whiskerRight_app γ Φ a).symm
  have h₁ : (HoCat.functor ρ').map γa = (toHo.map c₁).app (HomotopyCategory.mk a) := by
    refine ((functor_comp_map Φ π₁ γa).trans (congrArg _ hΦ)).trans ?_
    rw [← hc₁]
    exact (toHo_whiskerRight_app c π₁ a).symm
  have h₂ : (HoCat.functor T').map γa = (toHo.map c₂).app (HomotopyCategory.mk a) := by
    refine ((functor_comp_map Φ π₂ γa).trans (congrArg _ hΦ)).trans ?_
    rw [← hc₂]
    exact (toHo_whiskerRight_app c π₂ a).symm
  refine ⟨?_, fun hm hn => ?_⟩
  · rw [h₁]
    exact ((toHo.mapIso (eqToIso e₁ ≪≫ i ≪≫ i'.symm ≪≫
      eqToIso (show σ' ≫ ρ' = (σ' ≫ Φ) ≫ π₁ from rfl))).app _).isIso_hom
  refine (congrArg (· ≫ _) h₂).trans ?_
  have hcounit : ∀ {k : ((truncation 2).obj Q'.obj).HomotopyCategory}
      (hk : k = HomotopyCategory.mk n) (h : (HoCat.functor F₀).obj ((HoCat.functor G).obj k) =
        (HoCat.functor F₀).obj ((HoCat.functor G).obj (HomotopyCategory.mk n))),
      eqToHom h ≫ adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk n) =
        adj.homotopyCategoryAdjunction.counit.app k ≫ eqToHom hk := by
    rintro k rfl h
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id]
    exact Category.id_comp _
  have hinv : (toHo.map j'.inv).app (HomotopyCategory.mk a) ≫
      (toHo.map j'.hom).app (HomotopyCategory.mk a) = 𝟙 _ :=
    (toHo.mapIso j').inv_hom_id_app _
  have hcomp : (toHo.map c₂).app (HomotopyCategory.mk a) = _ :=
    (toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
      ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_whiskerLeft_app σ μ a)
        ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
          ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_whiskerRight_app j F₀ a)
            ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app e₃ _)
              ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
                ((toHo_whiskerLeft_app cn εc a).trans (toHo_twoCell_app adj.counit
                  adj.ι₀_counit adj.ι₁_counit _))
                ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
                  ((toHo_comp_app _ _ _).trans
                    (congrArg₂ (· ≫ ·) rfl (toHo_eqToHom_app _ _))))))))))))))))
  refine (congrArg (· ≫ _) hcomp).trans ?_
  have key : ∀ {V : Type u} [Category.{u} V] {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V} (f : v₀ ⟶ v₁)
      (g : v₁ ⟶ v₂) (e : v₂ ⟶ v₃) (h : v₃ ⟶ v₄) (k : v₄ ⟶ v₅) (l : v₅ ⟶ v₄) (c : v₄ ⟶ v₆)
      (_ : k ≫ l = 𝟙 v₄),
      (𝟙 v₀ ≫ f ≫ 𝟙 v₁ ≫ g ≫ e ≫ h ≫ 𝟙 v₄ ≫ k ≫ 𝟙 v₅) ≫ l ≫ c = f ≫ g ≫ e ≫ h ≫ c := by
    intro V _ v₀ v₁ v₂ v₃ v₄ v₅ v₆ f g e h k l c hkl
    simp [reassoc_of% hkl]
  refine (key _ _ _ _ _ _ _ hinv).trans (congrArg (_ ≫ ·) ?_)
  have hm' : (HoCat.functor F₀).map ((toHo.map j).app (HomotopyCategory.mk a) ≫ eqToHom hm) =
      (HoCat.functor F₀).map ((toHo.map j).app (HomotopyCategory.mk a)) ≫
        eqToHom (congrArg (HoCat.functor F₀).obj hm) :=
    ((HoCat.functor F₀).map_comp _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _))
  refine Eq.trans ?_ (congrArg (· ≫ adj.homotopyCategoryAdjunction.counit.app
    (HomotopyCategory.mk n)) hm').symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((HoCat.functor F₀).map ((toHo.map j).app (HomotopyCategory.mk a)) ≫ ·) ?_
  have hc := hcounit hn ((congrArg (fun k => (HoCat.functor F₀).obj ((HoCat.functor G).obj k)) hn))
  refine (congrArg (_ ≫ ·) hc.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))

/-- The transpose along an adjunction of a 2-cell read through an invertible square. -/
theorem exists_transposeCell {D : P ⟶ Q} {D' : P' ⟶ Q'} (μ : F₁ ≫ D' ≅ D ≫ F₀)
    {G : Q' ⟶ Q} (adj : InfinityCat.Adjunction F₀ G) {σ : B ⟶ P} {σ' : B ⟶ P'}
    (γ : σ ≫ F₁ ⟶ σ') :
    ∃ (H : B.obj ⊗ Δ[1] ⟶ Q.obj) (H₀ : ι₀ ≫ H = (σ ≫ D).hom)
      (H₁ : ι₁ ≫ H = ((σ' ≫ D') ≫ G).hom), ∀ a : B.obj _⦋0⦌,
      (toHo.map μ.hom).app (HomotopyCategory.mk (σ.hom.app _ a)) ≫
          (adj.homotopyCategoryAdjunction.homEquiv
            (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a)))
            (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a)))).symm
            (HoCat.component H H₀ H₁ a) =
        (HoCat.functor D').map ((toHo.map γ).app (HomotopyCategory.mk a)) := by
  let ηc : 𝟙 Q ⟶ F₀ ≫ G := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
  let θ : (σ ≫ D) ≫ F₀ ⟶ σ' ≫ D' :=
    eqToHom (Category.assoc σ D F₀) ≫ Bicategory.whiskerLeft σ μ.inv ≫
      eqToHom (Category.assoc σ F₁ D').symm ≫ Bicategory.whiskerRight γ D'
  let β : σ ≫ D ⟶ (σ' ≫ D') ≫ G :=
    eqToHom (Category.comp_id (σ ≫ D)).symm ≫ Bicategory.whiskerLeft (σ ≫ D) ηc ≫
      eqToHom (Category.assoc (σ ≫ D) F₀ G).symm ≫ Bicategory.whiskerRight θ G
  obtain ⟨H, H₀, H₁, hH⟩ := exists_twoCell_eq β
  refine ⟨H, H₀, H₁, fun a => ?_⟩
  let θa := (toHo.map θ).app (HomotopyCategory.mk a)
  have hθ : θa = (toHo.map μ.inv).app (HomotopyCategory.mk (σ.hom.app _ a)) ≫
      (HoCat.functor D').map ((toHo.map γ).app (HomotopyCategory.mk a)) := by
    have key : ∀ {V : Type u} [Category.{u} V] {v₀ v₁ v₂ : V} (f : v₀ ⟶ v₁) (g : v₁ ⟶ v₂),
        𝟙 v₀ ≫ f ≫ 𝟙 v₁ ≫ g = f ≫ g := by intros; simp
    refine ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
      ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_whiskerLeft_app σ μ.inv a)
        ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
          (toHo_whiskerRight_app γ D' a))))))).trans ?_
    exact key _ _
  have hβ : HoCat.component H H₀ H₁ a =
      (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a)))
        (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a)))) θa := by
    have key : ∀ {V : Type u} [Category.{u} V] {v₀ v₁ v₂ : V} (f : v₀ ⟶ v₁) (g : v₁ ⟶ v₂),
        𝟙 v₀ ≫ f ≫ 𝟙 v₁ ≫ g = f ≫ g := by intros; simp
    refine (toHo_twoCell_app H H₀ H₁ a).symm.trans ((congrArg (fun m => (toHo.map m).app _)
      hH).trans (Eq.trans ?_ (adj.homotopyCategoryAdjunction.homEquiv_unit
        (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a)))
        (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a))) θa).symm))
    refine ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
      ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
        ((toHo_whiskerLeft_app (σ ≫ D) ηc a).trans
          (toHo_twoCell_app adj.unit adj.ι₀_unit adj.ι₁_unit _))
        ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
          (toHo_whiskerRight_app θ G a))))))).trans ?_
    exact key _ _
  refine (congrArg (_ ≫ ·) ((congrArg _ hβ).trans
    ((Equiv.symm_apply_apply _ θa).trans hθ))).trans ?_
  exact ((toHo.mapIso μ).app _).hom_inv_id_assoc _

/-- A family `σ'` over `B` with constant transport `n` and a family `σ` over `B` with constant
transport `L n` are joined by a 2-cell over `B` whose transport is the unit at `n`. -/
theorem exists_copairCell {ρ : P ⟶ B} {ρ' : P' ⟶ B} (hρ : F₁ ≫ ρ' = ρ) {T : P ⟶ Q} {T' : P' ⟶ Q'}
    (he : IsEquivalence (lift ρ'.hom T'.hom)) (μ : F₁ ≫ T' ≅ T ≫ F₀) {L : Q' ⟶ Q}
    (adj : InfinityCat.Adjunction L F₀) (n : Q'.obj _⦋0⦌) {σ : B ⟶ P} {σ' : B ⟶ P'}
    (i : σ ≫ ρ ≅ 𝟙 B) (i' : σ' ≫ ρ' ≅ 𝟙 B)
    (j : σ ≫ T ≅ ObjectProperty.homMk (SSet.const (L.hom.app _ n)))
    (j' : σ' ≫ T' ⟶ ObjectProperty.homMk (SSet.const n)) :
    ∃ γ : σ' ⟶ σ ≫ F₁, ∀ a : B.obj _⦋0⦌,
      IsIso ((HoCat.functor ρ').map ((toHo.map γ).app (HomotopyCategory.mk a))) ∧
      ∀ (hm : (toHo.obj (ObjectProperty.homMk (SSet.const (L.hom.app _ n)) : B ⟶ Q)).obj
          (HomotopyCategory.mk a) = (HoCat.functor L).obj (HomotopyCategory.mk n))
        (hn : (toHo.obj (ObjectProperty.homMk (SSet.const n) : B ⟶ Q')).obj
          (HomotopyCategory.mk a) = HomotopyCategory.mk n),
      (HoCat.functor T').map ((toHo.map γ).app (HomotopyCategory.mk a)) ≫
          (toHo.map μ.hom).app (HomotopyCategory.mk (σ.hom.app _ a)) ≫
            (HoCat.functor F₀).map ((toHo.map j.hom).app (HomotopyCategory.mk a) ≫ eqToHom hm) =
        ((toHo.map j').app (HomotopyCategory.mk a) ≫ eqToHom hn) ≫
          adj.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk n) := by
  let Φ : P' ⟶ timesQCat B Q' := ObjectProperty.homMk (lift ρ'.hom T'.hom)
  let π₁ : timesQCat B Q' ⟶ B := ObjectProperty.homMk (fst _ _)
  let π₂ : timesQCat B Q' ⟶ Q' := ObjectProperty.homMk (snd _ _)
  have e₁ : ((σ ≫ F₁) ≫ Φ) ≫ π₁ = σ ≫ ρ := by
    subst hρ
    rfl
  let cn : B ⟶ Q' := ObjectProperty.homMk (SSet.const n)
  have e₃ : cn ≫ L ≫ F₀ = (ObjectProperty.homMk (SSet.const (L.hom.app _ n)) : B ⟶ Q) ≫ F₀ :=
    ObjectProperty.hom_ext _ (congrArg (· ≫ F₀.hom) (const_comp n L.hom))
  let ηc : 𝟙 Q' ⟶ L ≫ F₀ := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
  let c₁ : (σ' ≫ Φ) ≫ π₁ ⟶ ((σ ≫ F₁) ≫ Φ) ≫ π₁ :=
    eqToHom (show (σ' ≫ Φ) ≫ π₁ = σ' ≫ ρ' from rfl) ≫ i'.hom ≫ i.inv ≫ eqToHom e₁.symm
  let c₂ : (σ' ≫ Φ) ≫ π₂ ⟶ ((σ ≫ F₁) ≫ Φ) ≫ π₂ :=
    eqToHom (show (σ' ≫ Φ) ≫ π₂ = σ' ≫ T' from rfl) ≫ j' ≫ eqToHom (Category.comp_id cn).symm ≫
      Bicategory.whiskerLeft cn ηc ≫ eqToHom e₃ ≫ Bicategory.whiskerRight j.inv F₀ ≫
        eqToHom (Category.assoc σ T F₀) ≫ Bicategory.whiskerLeft σ μ.inv ≫
          eqToHom (show σ ≫ F₁ ≫ T' = ((σ ≫ F₁) ≫ Φ) ≫ π₂ from rfl)
  obtain ⟨c, hc₁, hc₂⟩ := exists_twoCell_pair (f := σ' ≫ Φ) (g := (σ ≫ F₁) ≫ Φ) c₁ c₂
  obtain ⟨γ, hγ⟩ := exists_whiskerRight_eq (Φ := Φ) he c
  refine ⟨γ, fun a => ?_⟩
  let γa := (toHo.map γ).app (HomotopyCategory.mk a)
  have hΦ : (HoCat.functor Φ).map γa = (toHo.map c).app (HomotopyCategory.mk a) := by
    rw [← hγ]
    exact (toHo_whiskerRight_app γ Φ a).symm
  have h₁ : (HoCat.functor ρ').map γa = (toHo.map c₁).app (HomotopyCategory.mk a) := by
    refine ((functor_comp_map Φ π₁ γa).trans (congrArg _ hΦ)).trans ?_
    rw [← hc₁]
    exact (toHo_whiskerRight_app c π₁ a).symm
  have h₂ : (HoCat.functor T').map γa = (toHo.map c₂).app (HomotopyCategory.mk a) := by
    refine ((functor_comp_map Φ π₂ γa).trans (congrArg _ hΦ)).trans ?_
    rw [← hc₂]
    exact (toHo_whiskerRight_app c π₂ a).symm
  refine ⟨?_, fun hm hn => ?_⟩
  · rw [h₁]
    exact ((toHo.mapIso (eqToIso (show (σ' ≫ Φ) ≫ π₁ = σ' ≫ ρ' from rfl) ≪≫ i' ≪≫ i.symm ≪≫
      eqToIso e₁.symm)).app _).isIso_hom
  refine (congrArg (· ≫ _) h₂).trans ?_
  have hunit : ∀ {k : ((truncation 2).obj Q'.obj).HomotopyCategory}
      (hk : k = HomotopyCategory.mk n) (h : (HoCat.functor F₀).obj ((HoCat.functor L).obj k) =
        (HoCat.functor F₀).obj ((HoCat.functor L).obj (HomotopyCategory.mk n))),
      eqToHom hk ≫ adj.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk n) =
        adj.homotopyCategoryAdjunction.unit.app k ≫ eqToHom h := by
    rintro k rfl h
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
    exact (Category.comp_id _).symm
  have hinv : (toHo.map μ.inv).app (HomotopyCategory.mk (σ.hom.app _ a)) ≫
      (toHo.map μ.hom).app (HomotopyCategory.mk (σ.hom.app _ a)) = 𝟙 _ :=
    (toHo.mapIso μ).inv_hom_id_app _
  have hjinv : (HoCat.functor F₀).map ((toHo.map j.inv).app (HomotopyCategory.mk a)) ≫
      (HoCat.functor F₀).map ((toHo.map j.hom).app (HomotopyCategory.mk a)) = 𝟙 _ :=
    ((HoCat.functor F₀).mapIso ((toHo.mapIso j).app _)).inv_hom_id
  have hcomp : (toHo.map c₂).app (HomotopyCategory.mk a) = _ :=
    (toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
      ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) rfl
        ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
          ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
            ((toHo_whiskerLeft_app cn ηc a).trans (toHo_twoCell_app adj.unit
              adj.ι₀_unit adj.ι₁_unit _))
            ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app e₃ _)
              ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_whiskerRight_app j.inv F₀ a)
                ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
                  ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
                    (toHo_whiskerLeft_app σ μ.inv a) (toHo_eqToHom_app _ _))))))))))))))))
  refine (congrArg (· ≫ _) hcomp).trans ?_
  have key : ∀ {V : Type u} [Category.{u} V] {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V} (f : v₀ ⟶ v₁)
      (g : v₁ ⟶ v₂) (e : v₂ ⟶ v₃) (k : v₃ ⟶ v₄) (k' : v₄ ⟶ v₃) (m : v₄ ⟶ v₅) (m' : v₅ ⟶ v₄)
      (c : v₃ ⟶ v₆) (_ : k ≫ k' = 𝟙 v₃) (_ : m ≫ m' = 𝟙 v₄),
      (𝟙 v₀ ≫ f ≫ 𝟙 v₁ ≫ g ≫ e ≫ k ≫ 𝟙 v₄ ≫ m ≫ 𝟙 v₅) ≫ m' ≫ k' ≫ c = f ≫ g ≫ e ≫ c := by
    intro V _ v₀ v₁ v₂ v₃ v₄ v₅ v₆ f g e k k' m m' c hk hm
    simp [reassoc_of% hm, reassoc_of% hk]
  have hm' : (HoCat.functor F₀).map ((toHo.map j.hom).app (HomotopyCategory.mk a) ≫ eqToHom hm) =
      (HoCat.functor F₀).map ((toHo.map j.hom).app (HomotopyCategory.mk a)) ≫
        eqToHom (congrArg (HoCat.functor F₀).obj hm) :=
    ((HoCat.functor F₀).map_comp _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _))
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hm')).trans ?_
  refine (key _ _ _ _ _ _ _ _ hjinv hinv).trans ?_
  have hc := hunit hn ((congrArg (fun k => (HoCat.functor F₀).obj ((HoCat.functor L).obj k)) hn))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ hc.symm)
  exact congrArg (_ ≫ ·) (eqToHom_trans _ _)

/-- The transpose, along an adjunction with the left adjoint varying, of a 2-cell read through an
invertible square. -/
theorem exists_cotransposeCell {D : P ⟶ Q} {D' : P' ⟶ Q'} (μ : F₁ ≫ D' ≅ D ≫ F₀)
    {L : Q' ⟶ Q} (adj : InfinityCat.Adjunction L F₀) {σ : B ⟶ P} {σ' : B ⟶ P'}
    (γ : σ' ⟶ σ ≫ F₁) :
    ∃ (H : B.obj ⊗ Δ[1] ⟶ Q.obj) (H₀ : ι₀ ≫ H = ((σ' ≫ D') ≫ L).hom)
      (H₁ : ι₁ ≫ H = (σ ≫ D).hom), ∀ a : B.obj _⦋0⦌,
      (adj.homotopyCategoryAdjunction.homEquiv
          (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a)))
          (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a)))) (HoCat.component H H₀ H₁ a) =
        (HoCat.functor D').map ((toHo.map γ).app (HomotopyCategory.mk a)) ≫
          (toHo.map μ.hom).app (HomotopyCategory.mk (σ.hom.app _ a)) := by
  let εc : F₀ ≫ L ⟶ 𝟙 Q := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
  let θ : σ' ≫ D' ⟶ (σ ≫ D) ≫ F₀ :=
    Bicategory.whiskerRight γ D' ≫ eqToHom (Category.assoc σ F₁ D') ≫
      Bicategory.whiskerLeft σ μ.hom ≫ eqToHom (Category.assoc σ D F₀).symm
  let β : (σ' ≫ D') ≫ L ⟶ σ ≫ D :=
    Bicategory.whiskerRight θ L ≫ eqToHom (Category.assoc (σ ≫ D) F₀ L) ≫
      Bicategory.whiskerLeft (σ ≫ D) εc ≫ eqToHom (Category.comp_id (σ ≫ D))
  obtain ⟨H, H₀, H₁, hH⟩ := exists_twoCell_eq β
  refine ⟨H, H₀, H₁, fun a => ?_⟩
  let θa := (toHo.map θ).app (HomotopyCategory.mk a)
  have key : ∀ {V : Type u} [Category.{u} V] {v₀ v₁ v₂ : V} (f : v₀ ⟶ v₁) (g : v₁ ⟶ v₂),
      f ≫ 𝟙 v₁ ≫ g ≫ 𝟙 v₂ = f ≫ g := by intros; simp
  have hθ : θa = (HoCat.functor D').map ((toHo.map γ).app (HomotopyCategory.mk a)) ≫
      (toHo.map μ.hom).app (HomotopyCategory.mk (σ.hom.app _ a)) := by
    refine ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_whiskerRight_app γ D' a)
      ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
        ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_whiskerLeft_app σ μ.hom a)
          (toHo_eqToHom_app _ _))))))).trans ?_
    exact key _ _
  have hβ : HoCat.component H H₀ H₁ a =
      (adj.homotopyCategoryAdjunction.homEquiv
        (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a)))
        (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a)))).symm θa := by
    refine (toHo_twoCell_app H H₀ H₁ a).symm.trans ((congrArg (fun m => (toHo.map m).app _)
      hH).trans (Eq.trans ?_ (adj.homotopyCategoryAdjunction.homEquiv_counit
        (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a)))
        (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a))) θa).symm))
    refine ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_whiskerRight_app θ L a)
      ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_eqToHom_app _ _)
        ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
          ((toHo_whiskerLeft_app (σ ≫ D) εc a).trans
            (toHo_twoCell_app adj.counit adj.ι₀_counit adj.ι₁_counit _))
          (toHo_eqToHom_app _ _))))))).trans ?_
    exact key _ _
  exact (congrArg _ hβ).trans ((Equiv.apply_symm_apply _ θa).trans hθ)

end InfinityCat.TwoCells
