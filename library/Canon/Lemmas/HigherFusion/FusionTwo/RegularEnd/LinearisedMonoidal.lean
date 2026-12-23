/-
The endofunctors of a linearised monoidal category, as a monoidal 2-category.
-/
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.Presemisimple.LinearisationDim
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearisedEvaluation
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Evaluation

/-!
# Endofunctors of a linearised monoidal category form that category

Over the field with two elements let a monoidal category `D`, linearised, act on itself. Evaluation
at the unit is a monoidal homomorphism from `End` with composition in diagrammatic order to the
linearisation of `D`, with comparison `c ⊗ G(I) ⟶ G(c)` at `c = F(I)`, and it is an equivalence of
linear 2-categories.

## Main results

* `HigherFusion.LinearisedEndo.evalHomomorphism`: evaluation as a monoidal homomorphism.
* `HigherFusion.LinearisedEndo.isLinearBiequivalence_eval`: it is an equivalence.
-/

namespace HigherFusion.LinearisedEndo

open CategoryTheory Bicategory MonoidalCategory Linearisation CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable [Fact (Nat.Prime 2)] [Subsingleton (ZMod 2)ˣ] (D : Type) [SmallCategory D]
  [MonoidalCategory D]

attribute [local instance] Linearisation.isIso_bicategoricalComp

/-- Evaluation at the unit. -/
noncomputable abbrev evalUnitFunctor : RegularEnd D ⥤ᵖ CategoryTheory.Linearisation (ZMod 2) D :=
  LinearModuleEnd.evaluation (ZMod 2) (regularModule D) ⟨𝟙_ D⟩

variable {D}

/-- The morphism `c ⊗ F(I) ⟶ F(c)` of a module endofunctor. -/
def strengthAt (X : RegularEnd D) (c : D) : c ⊗ (X.1.obj ⟨𝟙_ D⟩).as ⟶ (X.1.obj ⟨c⟩).as :=
  (X.1.χApp ⟨c⟩ ⟨𝟙_ D⟩).as ≫ (underlying X.1).map (ρ_ c).hom

/-- These morphisms are invertible. -/
instance isIso_strengthAt (X : RegularEnd D) (c : D) : IsIso (strengthAt X c) := by
  have : IsIso (X.1.χApp ⟨c⟩ ⟨𝟙_ D⟩).as := by
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := X.1.isEquivalence_χApp ⟨c⟩ ⟨𝟙_ D⟩
    exact ⟨g.as, (as_eq_of_iso η).symm, as_eq_of_iso ε⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this ((underlying X.1).map_isIso _)

/-- The morphisms `c ⊗ F(I) ⟶ F(c)` are natural in `c` and commute with the comparisons. -/
theorem strengthAt_natural (X : RegularEnd D) :
    (∀ {c c' : D} (g : c ⟶ c'), g ▷ (X.1.obj ⟨𝟙_ D⟩).as ≫ strengthAt X c' =
        strengthAt X c ≫ (X.1.map (⟨g⟩ : (⟨c⟩ : CategoryTheory.Linearisation (ZMod 2) D) ⟶ ⟨c'⟩)).as) ∧
      ∀ c m : D, (α_ c m (X.1.obj ⟨𝟙_ D⟩).as).inv ≫ strengthAt X (c ⊗ m) =
        (𝟙 c ⊗ₘ strengthAt X m) ≫ (X.1.χApp ⟨c⟩ ⟨m⟩).as :=
  natural_strength (underlying X.1) (fun a b => (X.1.χApp ⟨a⟩ ⟨b⟩).as)
    (fun f x => as_eq_of_iso (X.1.χNat ⟨f⟩ ⟨x⟩))
    (fun a b c => (as_eq_of_iso (X.1.ω ⟨a⟩ ⟨b⟩ ⟨c⟩)).symm)

/-- A 1-cell of `End` is determined at `c` by its value at the unit. -/
theorem hom_strengthAt {X Y : RegularEnd D} (T : X ⟶ Y) (c : D) :
    (𝟙 c ⊗ₘ (T.hom.trans.app ⟨𝟙_ D⟩).as) ≫ strengthAt Y c =
      strengthAt X c ≫ (T.hom.trans.app ⟨c⟩).as := by
  have h₁ : (X.1.χApp ⟨c⟩ ⟨𝟙_ D⟩).as ≫ (T.hom.trans.app ⟨c ⊗ 𝟙_ D⟩).as =
      (𝟙 c ⊗ₘ (T.hom.trans.app ⟨𝟙_ D⟩).as) ≫ (Y.1.χApp ⟨c⟩ ⟨𝟙_ D⟩).as :=
    as_eq_of_iso (T.hom.comparison ⟨c⟩ ⟨𝟙_ D⟩)
  have h₂ : (underlying X.1).map (ρ_ c).hom ≫ (T.hom.trans.app ⟨c⟩).as =
      (T.hom.trans.app ⟨c ⊗ 𝟙_ D⟩).as ≫ (underlying Y.1).map (ρ_ c).hom :=
    as_eq_of_iso (T.hom.trans.naturality
      (⟨(ρ_ c).hom⟩ : (⟨c ⊗ 𝟙_ D⟩ : CategoryTheory.Linearisation (ZMod 2) D) ⟶ ⟨c⟩))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)))

/-- A 2-cell of `End` has one scalar at all objects. -/
theorem scalar_app {X Y : RegularEnd D} {T T' : X ⟶ Y} (Γ : T ⟶ T')
    (c : CategoryTheory.Linearisation (ZMod 2) D) :
    scalar (Γ.hom.1.as.app c) = scalar (Γ.hom.1.as.app ⟨𝟙_ D⟩) := by
  have h₁ := congrArg scalar (Γ.hom.2 c ⟨𝟙_ D⟩)
  have h₂ := congrArg scalar (Γ.hom.1.as.naturality
    (⟨(ρ_ c.as).hom⟩ : (⟨c.as ⊗ 𝟙_ D⟩ : CategoryTheory.Linearisation (ZMod 2) D) ⟶ c))
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
    scalar_eq_one_of_isIso (T.hom.comparison c ⟨𝟙_ D⟩).hom,
    scalar_eq_one_of_isIso (T'.hom.comparison c ⟨𝟙_ D⟩).hom,
    scalar_eq_one_of_isIso (T.hom.trans.naturality _).hom,
    scalar_eq_one_of_isIso (T'.hom.trans.naturality _).hom, one_mul, mul_one] at h₁ h₂
  exact h₂.trans (h₁.trans (one_mul _))

variable (D)

/-- The comparison `F(I) ⊗ G(I) ≅ (F ⊗ G)(I)` of evaluation. -/
noncomputable def evalTensor :
    ((evalUnitFunctor D).prod (evalUnitFunctor D)).comp (monoidalBicategory (ZMod 2) D).tensor ≌
      (LinearModuleEnd.monoidal (ZMod 2) (regularModule D)).tensor.comp (evalUnitFunctor D) :=
  equivOfNatIso (fun p => @asIso _ _ _ _ _ (isIso_strengthAt p.2 (p.1.1.obj ⟨𝟙_ D⟩).as))
    (fun {p q} f => by
      show ((f.1.hom.trans.app ⟨𝟙_ D⟩).as ⊗ₘ (f.2.hom.trans.app ⟨𝟙_ D⟩).as) ≫
          strengthAt q.2 (q.1.1.obj ⟨𝟙_ D⟩).as =
        strengthAt p.2 (p.1.1.obj ⟨𝟙_ D⟩).as ≫ (p.2.1.map (f.1.hom.trans.app ⟨𝟙_ D⟩)).as ≫
          (f.2.hom.trans.app (q.1.1.obj ⟨𝟙_ D⟩)).as
      rw [MonoidalCategory.tensorHom_def, Category.assoc, ← id_tensorHom]
      erw [hom_strengthAt f.2]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((strengthAt_natural p.2).1 _)).trans (Category.assoc _ _ _)))
    (fun {p q f g} η => by
      show scalar (η.1.hom.1.as.app ⟨𝟙_ D⟩) * scalar (η.2.hom.1.as.app ⟨𝟙_ D⟩) =
        scalar (p.2.1.map₂ (η.1.hom.1.as.app ⟨𝟙_ D⟩)) *
          scalar (η.2.hom.1.as.app (q.1.1.obj ⟨𝟙_ D⟩))
      rw [scalar_app η.2 (q.1.1.obj ⟨𝟙_ D⟩), scalar_map₂_regular])

/-- The associativity cell of evaluation. -/
noncomputable def evalAssocCell (E F G : RegularEnd D) :
    TensorComparison.AssocCell (evalTensor D).hom E F G :=
  cellOfEq (by
    let e := (E.1.obj ⟨𝟙_ D⟩).as
    let d := (F.1.obj ⟨𝟙_ D⟩).as
    show (strengthAt F e ⊗ₘ 𝟙 (G.1.obj ⟨𝟙_ D⟩).as) ≫ strengthAt G (F.1.obj ⟨e⟩).as ≫ 𝟙 _ =
      (α_ e d (G.1.obj ⟨𝟙_ D⟩).as).hom ≫ (𝟙 e ⊗ₘ strengthAt G d) ≫
        ((G.1.χApp ⟨e⟩ ⟨d⟩).as ≫ (underlying G.1).map (F.1.χApp ⟨e⟩ ⟨𝟙_ D⟩).as) ≫
          (underlying G.1).map ((underlying F.1).map (ρ_ e).hom)
    rw [Category.comp_id, tensorHom_id, (strengthAt_natural G).1]
    have h : (α_ e d (G.1.obj ⟨𝟙_ D⟩).as).hom ≫ (𝟙 e ⊗ₘ strengthAt G d) ≫
        (G.1.χApp ⟨e⟩ ⟨d⟩).as = strengthAt G (e ⊗ d) :=
      (congrArg (_ ≫ ·) ((strengthAt_natural G).2 e d).symm).trans (Iso.hom_inv_id_assoc _ _)
    refine (((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _)).trans ?_)
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    refine (congrArg (_ ≫ ·) ((underlying G.1).map_comp (F.1.χApp ⟨e⟩ ⟨𝟙_ D⟩).as
      ((underlying F.1).map (ρ_ e).hom))).trans ?_
    exact (Category.assoc _ _ _).symm)

/-- The left unit cell of evaluation. -/
noncomputable def evalLeftCell (F : RegularEnd D) :
    TensorComparison.LeftUnitCell
      (S := (LinearModuleEnd.monoidal (ZMod 2) (regularModule D)).toTensorAssociator)
      (U := (LinearModuleEnd.monoidal (ZMod 2) (regularModule D)).tensorUnit)
      (U' := (monoidalBicategory (ZMod 2) D).tensorUnit) (evalTensor D).hom (𝟙 _) F :=
  cellOfEq (by
    show (λ_ (F.1.obj ⟨𝟙_ D⟩).as).hom =
      (𝟙 (𝟙_ D) ⊗ₘ 𝟙 _) ≫ strengthAt F (𝟙_ D) ≫ 𝟙 _
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id, strengthAt,
      show (ρ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom from unitors_equal.symm]
    exact as_eq_of_iso (F.1.γ ⟨𝟙_ D⟩))

/-- The right unit cell of evaluation. -/
noncomputable def evalRightCell (F : RegularEnd D) :
    TensorComparison.RightUnitCell
      (S := (LinearModuleEnd.monoidal (ZMod 2) (regularModule D)).toTensorAssociator)
      (U := (LinearModuleEnd.monoidal (ZMod 2) (regularModule D)).tensorUnit)
      (U' := (monoidalBicategory (ZMod 2) D).tensorUnit) (evalTensor D).hom (𝟙 _) F :=
  cellOfEq (by
    show (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ≫ (ρ_ (F.1.obj ⟨𝟙_ D⟩).as).hom) ≫ 𝟙 _ =
      (ρ_ (F.1.obj ⟨𝟙_ D⟩).as).hom
    simp)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the unit as a monoidal homomorphism: composition in diagrammatic order goes to
the tensor product in the same order. -/
noncomputable def evalHomomorphism :
    MonoidalHomomorphism (LinearModuleEnd.monoidal (ZMod 2) (regularModule D))
      (monoidalBicategory (ZMod 2) D) where
  toPseudofunctor := evalUnitFunctor D
  χ := evalTensor D
  ι := Bicategory.Equivalence.id _
  ω := evalAssocCell D
  ω_naturality := fun {_ _ _ _ _ _} _ _ _ => eq_of_isIso _ _
  γ := evalLeftCell D
  γ_naturality := fun {_ _} _ => eq_of_isIso _ _
  δ := evalRightCell D
  δ_naturality := fun {_ _} _ => eq_of_isIso _ _
  hta1 := fun _ _ _ _ => by
    dsimp only [TensorComparison.hta1Left, TensorComparison.hta1Right]
    exact eq_of_isIso _ _
  hta2 := fun _ _ => by
    dsimp only [TensorComparison.hta2Left, TensorComparison.hta2Right]
    exact eq_of_isIso _ _

variable {D}

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism between the values at the unit is the value of a 1-cell of `End`. -/
theorem exists_hom_at_unit {X Y : RegularEnd D}
    (f : (X.1.obj ⟨𝟙_ D⟩).as ⟶ (Y.1.obj ⟨𝟙_ D⟩).as) :
    ∃ T : X ⟶ Y, (T.hom.trans.app ⟨𝟙_ D⟩).as = f := by
  obtain ⟨T, hT⟩ := exists_hom X Y
    (fun c => inv (strengthAt X c.as) ≫ c.as ◁ f ≫ strengthAt Y c.as)
    (fun {c c'} g => by
      rw [← cancel_epi (strengthAt X c.as)]
      erw [← reassoc_of% (strengthAt_natural X).1 g.as]
      rw [
        IsIso.hom_inv_id_assoc, ← MonoidalCategory.whisker_exchange_assoc, (strengthAt_natural Y).1 g.as,
        Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
      rfl)
    (fun c m => by
      show (X.1.χApp c m).as ≫ inv (strengthAt X (c.as ⊗ m.as)) ≫
          (c.as ⊗ m.as) ◁ f ≫ strengthAt Y (c.as ⊗ m.as) =
        (𝟙 c.as ⊗ₘ (inv (strengthAt X m.as) ≫ m.as ◁ f ≫ strengthAt Y m.as)) ≫
          (Y.1.χApp c m).as
      rw [← cancel_epi (𝟙 c.as ⊗ₘ strengthAt X m.as)]
      erw [← reassoc_of% (strengthAt_natural X).2 c.as m.as]
      rw [IsIso.hom_inv_id_assoc, ← Category.assoc (𝟙 c.as ⊗ₘ strengthAt X m.as),
        tensorHom_comp_tensorHom, Category.id_comp, IsIso.hom_inv_id_assoc, id_tensorHom,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hY := (strengthAt_natural Y).2 c.as m.as
      rw [id_tensorHom] at hY
      erw [← hY]
      simp)
  refine ⟨T, (hT _).trans ?_⟩
  show inv (strengthAt X (𝟙_ D)) ≫ 𝟙_ D ◁ f ≫ strengthAt Y (𝟙_ D) = f
  have h : ∀ Z : RegularEnd D, strengthAt Z (𝟙_ D) = (λ_ (Z.1.obj ⟨𝟙_ D⟩).as).hom := fun Z => by
    rw [strengthAt, show (ρ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom from unitors_equal.symm]
    exact (as_eq_of_iso (Z.1.γ ⟨𝟙_ D⟩)).symm
  rw [IsIso.inv_comp_eq, h, h, MonoidalCategory.leftUnitor_naturality]

variable (D)

/-- Evaluation at the unit is an equivalence of bicategories. -/
theorem isEquivalence_eval : (evalUnitFunctor D).IsEquivalence := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun t => ?_) fun X Y => ?_
  · refine ⟨translateEnd t.as, ⟨(λ_ t.as).hom⟩, ⟨(λ_ t.as).inv⟩, ⟨cellOfEq ?_⟩, ⟨cellOfEq ?_⟩⟩
    · exact (λ_ t.as).hom_inv_id.symm
    · exact (λ_ t.as).inv_hom_id
  · have hf := LinearModuleEnd.evaluation_mapFunctor_fullyFaithful (ZMod 2) X Y
    have : ((evalUnitFunctor D).mapFunctor X Y).EssSurj := ⟨fun g => by
      obtain ⟨T, hT⟩ := exists_hom_at_unit g.as
      exact ⟨T, ⟨cellOfEq hT⟩⟩⟩
    exact { full := hf.1, faithful := hf.2 }

/-- The linearisation is a linear monoidal 2-category acting linearly on itself. -/
theorem regularModule_isLinear : (regularModule D).IsLinear (ZMod 2) :=
  ⟨fun η θ θ' r => hom_ext (by
      show scalar η * (scalar θ + r * scalar θ') =
        scalar η * scalar θ + r * (scalar η * scalar θ')
      ring),
    fun η η' θ r => hom_ext (by
      show (scalar η + r * scalar η') * scalar θ =
        scalar η * scalar θ + r * (scalar η' * scalar θ)
      ring)⟩

/-- Evaluation at the unit is an equivalence of linear 2-categories. -/
theorem isLinearBiequivalence_eval :
    letI := CategoryTheory.Linearisation.locallyLinear (ZMod 2) D
    letI := regularModule_isLinear D
    IsLinearBiequivalence (ZMod 2) (evalHomomorphism D).toPseudofunctor :=
  letI := CategoryTheory.Linearisation.locallyLinear (ZMod 2) D
  letI := regularModule_isLinear D
  { isLinear :=
      { additive := fun _ _ => { map_add := rfl }
        linear := fun _ _ => { map_smul := fun _ _ => rfl } }
    isEquivalence := isEquivalence_eval D }

/-- `End` of the regular module of a linearised monoidal category is monoidally equivalent to it,
composition in diagrammatic order going to the tensor product in the same order. -/
theorem areMonoidallyEquivalent_regularEnd :
    letI := CategoryTheory.Linearisation.locallyLinear (ZMod 2) D
    letI := regularModule_isLinear D
    AreMonoidallyEquivalent (ZMod 2) (LinearModuleEnd.monoidal (ZMod 2) (regularModule D))
      (monoidalBicategory (ZMod 2) D) :=
  ⟨evalHomomorphism D, isLinearBiequivalence_eval D⟩

end HigherFusion.LinearisedEndo
