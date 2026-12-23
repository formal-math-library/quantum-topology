import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.CategoryTheory.Monoidal.FreeAb
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Enlargement of a ribbon category by finite families

The matrices over the integral combinations of morphisms of a ribbon category `C` form a ribbon
category. `HigherFusion.Enlargement C` is its full subcategory on the expressions built from
objects and finite families of objects of `C` by tensor products and duals, so its objects and
morphisms lie in the universes of those of `C`.

* `HigherFusion.Enlargement.incl`: the faithful braided functor from `C`.
* `HigherFusion.Enlargement.isRibbon_twist`,
  `HigherFusion.Enlargement.isRibbonFunctor_incl`: the ribbon structure.
* `HigherFusion.Enlargement.exists_splitMonos`: any finite family of objects of `C` consists of
  retracts of one object of the enlargement.
-/

open CategoryTheory MonoidalCategory

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon CategoryTheory.Mat_.embeddingFunctorMonoidal
  CategoryTheory.Mat_.embeddingBraided

noncomputable section

universe v u

namespace HigherFusion

/-- Expressions in objects and finite families of objects, with tensor products and duals. -/
inductive FamilyExpr (C : Type u) : Type u
  /-- An object. -/
  | of (x : C)
  /-- The sum of a finite family of objects. -/
  | family {n : ℕ} (x : Fin n → C)
  /-- The unit object. -/
  | unit
  /-- A tensor product. -/
  | tensor (s t : FamilyExpr C)
  /-- A dual. -/
  | dual (s : FamilyExpr C)

namespace FamilyExpr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The matrix object that an expression stands for. -/
def eval : FamilyExpr C → Mat_ (FreeAb C)
  | .of x => (Mat_.embedding (FreeAb C)).obj ⟨x⟩
  | .family (n := n) x => ⟨Fin n, fun k => ⟨x k⟩⟩
  | .unit => 𝟙_ (Mat_ (FreeAb C))
  | .tensor s t => eval s ⊗ eval t
  | .dual s => (eval s)ᘁ

end FamilyExpr

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The enlargement of a ribbon category by finite families. -/
abbrev Enlargement : Type u :=
  InducedCategory (Mat_ (FreeAb C)) (FamilyExpr.eval (C := C))

namespace Enlargement

/-- The inclusion into the matrices. -/
abbrev toMat : Enlargement C ⥤ Mat_ (FreeAb C) :=
  inducedFunctor _

instance monoidalStruct : MonoidalCategoryStruct (Enlargement C) where
  tensorObj s t := FamilyExpr.tensor s t
  whiskerLeft s _ _ f := InducedCategory.homMk (FamilyExpr.eval s ◁ f.hom)
  whiskerRight f t := InducedCategory.homMk (f.hom ▷ FamilyExpr.eval t)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := FamilyExpr.unit
  associator s t r := InducedCategory.isoMk
    (α_ (FamilyExpr.eval s) (FamilyExpr.eval t) (FamilyExpr.eval r))
  leftUnitor s := InducedCategory.isoMk (λ_ (FamilyExpr.eval s))
  rightUnitor s := InducedCategory.isoMk (ρ_ (FamilyExpr.eval s))

/-- The inclusion into the matrices keeps all of the tensor structure. -/
def inducingData : Monoidal.InducingFunctorData (toMat C) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq s t₁ t₂ f := by
    change (FamilyExpr.eval s ◁ f.hom) = 𝟙 _ ≫ (FamilyExpr.eval s ◁ f.hom) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whiskerRight_eq {s₁ s₂} f t := by
    change (f.hom ▷ FamilyExpr.eval t) = 𝟙 _ ≫ (f.hom ▷ FamilyExpr.eval t) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  tensorHom_eq f g := by
    change (f.hom ⊗ₘ g.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  associator_eq s t r := by
    change (α_ (FamilyExpr.eval s) (FamilyExpr.eval t) (FamilyExpr.eval r)).hom =
      (𝟙 _ ≫ (𝟙 (FamilyExpr.eval s ⊗ FamilyExpr.eval t) ⊗ₘ 𝟙 (FamilyExpr.eval r))) ≫
        (α_ (FamilyExpr.eval s) (FamilyExpr.eval t) (FamilyExpr.eval r)).hom ≫
          ((𝟙 (FamilyExpr.eval s) ⊗ₘ 𝟙 (FamilyExpr.eval t ⊗ FamilyExpr.eval r)) ≫ 𝟙 _)
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq s := by
    change (λ_ (FamilyExpr.eval s)).hom =
      (𝟙 _ ≫ (𝟙 (𝟙_ (Mat_ (FreeAb C))) ⊗ₘ 𝟙 (FamilyExpr.eval s))) ≫
        (λ_ (FamilyExpr.eval s)).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq s := by
    change (ρ_ (FamilyExpr.eval s)).hom =
      (𝟙 _ ≫ (𝟙 (FamilyExpr.eval s) ⊗ₘ 𝟙 (𝟙_ (Mat_ (FreeAb C))))) ≫
        (ρ_ (FamilyExpr.eval s)).hom
    simp only [id_tensorHom_id, Category.id_comp]

instance monoidal : MonoidalCategory (Enlargement C) :=
  Monoidal.induced (toMat C) (inducingData C)

instance toMatMonoidal : (toMat C).Monoidal :=
  Monoidal.fromInducedMonoidal (toMat C) (inducingData C)

instance braided : BraidedCategory (Enlargement C) :=
  BraidedCategory.ofFaithful (toMat C)
    (fun s t => InducedCategory.isoMk (β_ (FamilyExpr.eval s) (FamilyExpr.eval t)))
    (fun s t => by
      change 𝟙 _ ≫ (β_ (FamilyExpr.eval s) (FamilyExpr.eval t)).hom = _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      rfl)

instance hasRightDual (s : Enlargement C) : HasRightDual s where
  rightDual := FamilyExpr.dual s
  exact :=
    { coevaluation' := InducedCategory.homMk
        (η_ (FamilyExpr.eval s) (FamilyExpr.eval s)ᘁ)
      evaluation' := InducedCategory.homMk
        (ε_ (FamilyExpr.eval s) (FamilyExpr.eval s)ᘁ)
      coevaluation_evaluation' := InducedCategory.hom_ext
        (ExactPairing.coevaluation_evaluation (FamilyExpr.eval s) (FamilyExpr.eval s)ᘁ)
      evaluation_coevaluation' := InducedCategory.hom_ext
        (ExactPairing.evaluation_coevaluation (FamilyExpr.eval s) (FamilyExpr.eval s)ᘁ) }

instance rightRigid : RightRigidCategory (Enlargement C) where

variable {C}

/-- A natural automorphism of the identity functor, extended to the enlargement. -/
def twist (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (Enlargement C) ≅ 𝟭 (Enlargement C) :=
  NatIso.ofComponents
    (fun s => InducedCategory.isoMk ((Mat_.twist (FreeAb.twist θ)).app (FamilyExpr.eval s)))
    (fun f => InducedCategory.hom_ext ((Mat_.twist (FreeAb.twist θ)).hom.naturality f.hom))

/-- The extension of a ribbon structure is one. -/
theorem isRibbon_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbon (twist θ) := by
  obtain ⟨h₁, h₂⟩ := Mat_.isRibbon_twist (FreeAb.isRibbon_twist hθ)
  exact ⟨fun s t => InducedCategory.hom_ext (h₁ (FamilyExpr.eval s) (FamilyExpr.eval t)),
    fun s => InducedCategory.hom_ext (h₂ (FamilyExpr.eval s))⟩

variable (C)

/-- A morphism as a combination with one term. -/
def toFreeAb : C ⥤ FreeAb C where
  obj x := ⟨x⟩
  map f := FreeAb.single f
  map_id x := FreeAb.single_id ⟨x⟩
  map_comp f g := (FreeAb.single_comp_single f g).symm

instance toFreeAbMonoidal : (toFreeAb C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f _ => by
        simp [toFreeAb]
      μIso_hom_natural_right := fun _ f => by
        simp [toFreeAb]
      associativity := fun _ _ _ => by simp [toFreeAb]; rfl
      left_unitality := fun _ => by simp [toFreeAb]; rfl
      right_unitality := fun _ => by simp [toFreeAb]; rfl }

instance toFreeAbBraided : (toFreeAb C).Braided where
  braided x y := by
    change 𝟙 _ ≫ FreeAb.single (β_ x y).hom = _ ≫ 𝟙 _
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The inclusion of the category into the matrices. -/
abbrev intoMat : C ⥤ Mat_ (FreeAb C) :=
  toFreeAb C ⋙ Mat_.embedding (FreeAb C)

/-- The inclusion of the category into its enlargement. -/
def incl : C ⥤ Enlargement C where
  obj x := FamilyExpr.of x
  map f := InducedCategory.homMk ((intoMat C).map f)
  map_id x := InducedCategory.hom_ext ((intoMat C).map_id x)
  map_comp f g := InducedCategory.hom_ext ((intoMat C).map_comp f g)

instance inclMonoidal : (incl C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (Functor.Monoidal.εIso (intoMat C))
      μIso := fun x y => InducedCategory.isoMk (Functor.Monoidal.μIso (intoMat C) x y)
      μIso_hom_natural_left := fun f z => InducedCategory.hom_ext
        (Functor.LaxMonoidal.μ_natural_left (intoMat C) f z)
      μIso_hom_natural_right := fun z f => InducedCategory.hom_ext
        (Functor.LaxMonoidal.μ_natural_right (intoMat C) z f)
      associativity := fun x y z => InducedCategory.hom_ext
        (Functor.LaxMonoidal.associativity (intoMat C) x y z)
      left_unitality := fun x => InducedCategory.hom_ext
        (Functor.LaxMonoidal.left_unitality (intoMat C) x)
      right_unitality := fun x => InducedCategory.hom_ext
        (Functor.LaxMonoidal.right_unitality (intoMat C) x) }

instance inclBraided : (incl C).Braided where
  braided x y := InducedCategory.hom_ext (Functor.LaxBraided.braided (F := intoMat C) x y)

instance faithful_incl : (incl C).Faithful where
  map_injective {x y f g} h := by
    have h' : (intoMat C).map f = (intoMat C).map g := congrArg (fun t => t.hom) h
    exact FreeAb.single_injective ((Mat_.embedding (FreeAb C)).map_injective h')

variable {C}

/-- The inclusion keeps the ribbon structure. -/
theorem isRibbonFunctor_incl {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbonFunctor (incl C) θ (twist θ) :=
  ⟨hθ, isRibbon_twist hθ, fun x => InducedCategory.hom_ext (by
    change (Mat_.embedding (FreeAb C)).map (FreeAb.single (θ.hom.app x)) = _
    ext ⟨⟩ ⟨⟩
    exact (Mat_.mono_apply_self (M := (Mat_.embedding (FreeAb C)).obj ⟨x⟩)
      (N := (Mat_.embedding (FreeAb C)).obj ⟨x⟩) id
      (fun _ => FreeAb.single (θ.hom.app x)) PUnit.unit).symm)⟩

omit [BraidedCategory C] in
/-- A member of a family is a retract of the object of the family. -/
theorem exists_splitMono_family {n : ℕ} (x : Fin n → C) (k : Fin n) :
    ∃ (i : (incl C).obj (x k) ⟶ (FamilyExpr.family x : Enlargement C))
      (p : @Quiver.Hom (Enlargement C) _ (FamilyExpr.family x) ((incl C).obj (x k))),
      i ≫ p = 𝟙 _ := by
  let M : Mat_ (FreeAb C) := FamilyExpr.eval (FamilyExpr.family x)
  refine ⟨InducedCategory.homMk fun _ j => (𝟙 M : M ⟶ M) k j,
    InducedCategory.homMk fun j _ => (𝟙 M : M ⟶ M) j k, InducedCategory.hom_ext ?_⟩
  ext ⟨⟩ ⟨⟩
  have h : (𝟙 M ≫ 𝟙 M : M ⟶ M) k k = (𝟙 M : M ⟶ M) k k :=
    congrFun (congrFun (Category.id_comp (𝟙 M)) k) k
  exact h.trans ((Mat_.id_apply_self M k).trans
    (Mat_.id_apply_self ((Mat_.embedding (FreeAb C)).obj ⟨x k⟩) PUnit.unit).symm)

omit [BraidedCategory C] in
/-- Any finite family of objects consists of retracts of one object of the enlargement. -/
theorem exists_splitMonos {κ : Type} [Finite κ] (x : κ → C) :
    ∃ (z : Enlargement C) (i : ∀ k, (incl C).obj (x k) ⟶ z)
      (p : ∀ k, z ⟶ (incl C).obj (x k)), ∀ k, i k ≫ p k = 𝟙 _ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  choose i p hip using exists_splitMono_family (x ∘ e.symm)
  have h (k : κ) : (incl C).obj ((x ∘ e.symm) (e k)) = (incl C).obj (x k) := by simp
  exact ⟨_, fun k => eqToHom (h k).symm ≫ i (e k), fun k => p (e k) ≫ eqToHom (h k),
    fun k => by simp [reassoc_of% hip (e k)]⟩

end Enlargement

end HigherFusion
