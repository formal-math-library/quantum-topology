/-
A fusion category under the endomorphisms of the unit as the points of an object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.EssSurj

/-!
# Fusion categories as categories of points

Let `I` be the unit of a fusion 2-category. A fusion category `P` with a linear monoidal functor
from the endomorphisms of `I` is a module category over them. So it is the category of 1-morphisms
from `I` to some object `a`, and composing with an endomorphism `p` is tensoring with the image
of `p`.

* `FurtherProofs.EmergentFermions.tensorAction`: the action of the endomorphisms on `P`.
* `FurtherProofs.EmergentFermions.exists_points_equivalence`: the identification with the
  1-morphisms to an object.
-/

universe w₀ w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {I : M}

section Action

variable {P : Type*} [Category.{w} P] [MonoidalCategory P] (F : EndMonoidal I ⥤ P) [F.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-- `EndCat I` acts on a monoidal category under the endomorphisms of `I` by tensor products. -/
@[reducible]
def tensorAction : MonoidalRightAction (Bicategory.EndCat I) P where
  actionObj z x := F.obj x.hom ⊗ z
  actionHomRight z x y f := F.map (X := x.hom) (Y := y.hom) f ▷ z
  actionHomLeft f x := F.obj x.hom ◁ f
  actionAssocIso z x y := whiskerRightIso (μIso F y.hom x.hom).symm z ≪≫ α_ _ _ _
  actionUnitIso z := whiskerRightIso (εIso F).symm z ≪≫ λ_ z
  actionHom_def _ _ := rfl
  actionHomRight_id x z := by
    change F.map (𝟙 x.hom) ▷ z = 𝟙 (F.obj x.hom ⊗ z)
    simp
  id_actionHomLeft x z := whiskerLeft_id (F.obj x.hom) z
  actionHom_comp {x x' x'' c c' c''} f₁ f₂ g₁ g₂ := by
    change F.obj x.hom ◁ (f₁ ≫ f₂) ≫
        F.map (X := x.hom) (Y := x''.hom) (g₁ ≫ g₂) ▷ c'' =
      (F.obj x.hom ◁ f₁ ≫ F.map (X := x.hom) (Y := x'.hom) g₁ ▷ c') ≫
        F.obj x'.hom ◁ f₂ ≫ F.map (X := x'.hom) (Y := x''.hom) g₂ ▷ c''
    rw [F.map_comp, Category.assoc, ← whisker_exchange_assoc]
    simp
  actionAssocIso_hom_naturality {c c' x₁ y₁ x₂ y₂} f g h := by
    have key {x₁ y₁ x₂ y₂ : EndMonoidal I} (g : x₁ ⟶ y₁) (h : x₂ ⟶ y₂) :
        (F.obj (x₂ ⊗ x₁) ◁ f ≫ F.map (x₂ ◁ g ≫ h ▷ y₁) ▷ c') ≫
            δ F y₂ y₁ ▷ c' ≫ (α_ _ _ _).hom =
          (δ F x₂ x₁ ▷ c ≫ (α_ _ _ _).hom) ≫ F.obj x₂ ◁ (F.obj x₁ ◁ f ≫ F.map g ▷ c') ≫
            F.map h ▷ (F.obj y₁ ⊗ c') := by
      have h1 : F.map (x₂ ◁ g ≫ h ▷ y₁) ≫ δ F y₂ y₁ =
          δ F x₂ x₁ ≫ F.obj x₂ ◁ F.map g ≫ F.map h ▷ F.obj y₁ := by simp
      rw [Category.assoc, ← comp_whiskerRight_assoc, h1]
      simp only [comp_whiskerRight, Category.assoc]
      rw [whisker_exchange_assoc]
      simp
    exact key (x₁ := x₁.hom) (y₁ := y₁.hom) (x₂ := x₂.hom) (y₂ := y₂.hom) g h
  actionUnitIso_hom_naturality {c c'} f := by
    change (η F ▷ c ≫ (λ_ c).hom) ≫ f = F.obj (𝟙_ (EndMonoidal I)) ◁ f ≫ η F ▷ c' ≫ (λ_ c').hom
    rw [whisker_exchange_assoc]
    simp
  actionHomRight_whiskerRight {y y'} f z c := by
    have key {y y' : EndMonoidal I} (f : y ⟶ y') (z : EndMonoidal I) :
        F.map (z ◁ f) ▷ c = (δ F z y ▷ c ≫ (α_ _ _ _).hom) ≫ F.obj z ◁ (F.map f ▷ c) ≫
          (α_ _ _ _).inv ≫ μ F z y' ▷ c := by
      simp only [map_whiskerLeft, comp_whiskerRight, whisker_assoc, Category.assoc]
    exact key (y := y.hom) (y' := y'.hom) f z.hom
  whiskerRight_actionHomLeft x {y y'} f c := by
    have key {y y' : EndMonoidal I} (f : y ⟶ y') (x : EndMonoidal I) :
        F.map (f ▷ x) ▷ c = (δ F y x ▷ c ≫ (α_ _ _ _).hom) ≫ F.map f ▷ (F.obj x ⊗ c) ≫
          (α_ _ _ _).inv ≫ μ F y' x ▷ c := by
      simp only [map_whiskerRight, comp_whiskerRight, whiskerRight_tensor, Category.assoc,
        Iso.hom_inv_id_assoc]
    exact key (y := y.hom) (y' := y'.hom) f x.hom
  actionHom_associator x y z c := by
    have key (x y z : EndMonoidal I) :
        F.map (α_ z y x).inv ▷ c ≫ (δ F (z ⊗ y) x ▷ c ≫ (α_ _ _ _).hom) ≫
            δ F z y ▷ (F.obj x ⊗ c) ≫ (α_ _ _ _).hom =
          (δ F z (y ⊗ x) ▷ c ≫ (α_ _ _ _).hom) ≫
            F.obj z ◁ (δ F y x ▷ c ≫ (α_ _ _ _).hom) := by
      have h := congrArg (· ▷ c) (Functor.OplaxMonoidal.associativity_inv F z y x)
      simp only [comp_whiskerRight] at h
      rw [Category.assoc, ← associator_naturality_left_assoc, ← reassoc_of% h]
      simp
    exact key x.hom y.hom z.hom
  actionHom_leftUnitor x c := by
    have key (x : EndMonoidal I) : F.map (ρ_ x).hom ▷ c =
        (δ F x (𝟙_ (EndMonoidal I)) ▷ c ≫ (α_ _ _ _).hom) ≫
          F.obj x ◁ (η F ▷ c ≫ (λ_ c).hom) := by
      simp only [map_rightUnitor, comp_whiskerRight, whisker_assoc, Category.assoc,
        whiskerLeft_comp, triangle_assoc_comp_right]
    exact key x.hom
  actionHom_rightUnitor x c := by
    have key (x : EndMonoidal I) : F.map (λ_ x).hom ▷ c =
        (δ F (𝟙_ (EndMonoidal I)) x ▷ c ≫ (α_ _ _ _).hom) ≫
          η F ▷ (F.obj x ⊗ c) ≫ (λ_ _).hom := by
      simp only [map_leftUnitor, comp_whiskerRight, whiskerRight_tensor, Category.assoc,
        Iso.hom_inv_id_assoc, leftUnitor_whiskerRight]
    exact key x.hom

end Action

section Module

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {P : Type max v w} [Category.{w} P] [MonoidalCategory P] [Preadditive P] [Linear k P]
  [TensorCat.IsFusion k P] (F : EndMonoidal I ⥤ P) [F.Monoidal] [F.Additive] [F.Linear k]

variable (k) in
/-- A fusion category under the endomorphisms of `I` as a module category over `EndCat I`. -/
def tensorModule [MonoidalPreadditive (Bicategory.EndCat I)]
    [MonoidalLinear k (Bicategory.EndCat I)] :
    SemisimpleModuleCat.{w, max v w} k (Bicategory.EndCat I) :=
  have := TensorCat.IsMultitensor.monoidalPreadditiveB k (C := P)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := P)
  { carrier := P
    action := tensorAction F
    isLinearRightAction :=
      letI := tensorAction F
      { add_actionHomLeft := fun f g c => MonoidalPreadditive.whiskerLeft_add f g
        smul_actionHomLeft := fun r _ _ f c => MonoidalLinear.whiskerLeft_smul _ r f
        actionHomRight_add := fun c x y f g => by
          change F.map (X := x.hom) (Y := y.hom) (f + g) ▷ c =
            F.map (X := x.hom) (Y := y.hom) f ▷ c + F.map (X := x.hom) (Y := y.hom) g ▷ c
          rw [F.map_add, MonoidalPreadditive.add_whiskerRight]
        actionHomRight_smul := fun r c x y f => by
          change F.map (X := x.hom) (Y := y.hom) (r • f) ▷ c =
            r • F.map (X := x.hom) (Y := y.hom) f ▷ c
          rw [F.map_smul, MonoidalLinear.smul_whiskerRight] } }

end Module

section Points

open Bicategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {MC : MonoidalBicategory M} {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {P : Type max v w} [Category.{w} P] [MonoidalCategory P] [Preadditive P] [Linear k P]
  [TensorCat.IsFusion k P]

/-- **A fusion category under the endomorphisms of the unit is the category of points of an
object**, in which tensoring with an image is composing. -/
theorem exists_points_equivalence (hC : IsFusionTwoCategory k MC)
    (F : EndMonoidal MC.tensorUnit.unit ⥤ P) [F.Monoidal] [F.Additive] [F.Linear k] :
    ∃ (a : M) (Φ : (MC.tensorUnit.unit ⟶ a) ⥤ P) (_ : Φ.IsEquivalence)
      (m : ∀ (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a),
        F.obj p ⊗ Φ.obj g ≅ Φ.obj (p ≫ g)),
      (∀ {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : p ⟶ q)
        (g : MC.tensorUnit.unit ⟶ a),
        F.map (X := p) (Y := q) η ▷ Φ.obj g ≫ (m q g).hom = (m p g).hom ≫ Φ.map (η ▷ g)) ∧
      (∀ (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) {g g' : MC.tensorUnit.unit ⟶ a}
        (ζ : g ⟶ g'), F.obj p ◁ Φ.map ζ ≫ (m p g').hom = (m p g).hom ≫ Φ.map (p ◁ ζ)) ∧
      ∀ (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a),
        μ F p q ▷ Φ.obj g ≫ (m (p ≫ q) g).hom ≫ Φ.map (α_ p q g).hom =
          (MonoidalCategory.associator _ _ _).hom ≫ F.obj p ◁ (m q g).hom ≫
            (m p (q ≫ g)).hom := by
  have := hC.isLinear.toLocallyLinear
  have hB := hC.isFiniteSemisimpleTwoCategory
  have := EndCat.monoidalPreadditive (a := MC.tensorUnit.unit) k
  have := EndCat.monoidalLinear (a := MC.tensorUnit.unit) k
  have := EndCat.isMultifusion (a := MC.tensorUnit.unit) hB
  obtain ⟨a, ⟨e⟩⟩ := hB.exists_homModule_equivalence MC.tensorUnit.unit (tensorModule k F)
  let G := e.hom.functor
  let H := e.inv.functor
  let η : 𝟭 _ ≅ G ⋙ H :=
    ⟨e.unit.hom.1, e.unit.inv.1, congrArg Subtype.val e.unit.hom_inv_id,
      congrArg Subtype.val e.unit.inv_hom_id⟩
  let ε : H ⋙ G ≅ 𝟭 _ :=
    ⟨e.counit.hom.1, e.counit.inv.1, congrArg Subtype.val e.counit.hom_inv_id,
      congrArg Subtype.val e.counit.inv_hom_id⟩
  have : G.IsEquivalence := (CategoryTheory.Equivalence.mk G H η ε).isEquivalence_functor
  let T : (MC.tensorUnit.unit ⟶ a) ⥤ HomCat MC.tensorUnit.unit a :=
    { obj g := HomCat.of g
      map ζ := ζ }
  have : T.IsEquivalence :=
    (CategoryTheory.Equivalence.mk T HomCat.forget (Iso.refl _) (Iso.refl _)).isEquivalence_functor
  let Φ : (MC.tensorUnit.unit ⟶ a) ⥤ P := T ⋙ G
  have hΦ : Φ.IsEquivalence := Functor.isEquivalence_trans T G
  refine ⟨a, Φ, hΦ, fun p g => Functor.RightLinear.μᵣIso G (HomCat.of g) (EndCat.of p),
    fun {p q} η g => ?_, fun p {g g'} ζ => ?_, fun p q g => ?_⟩
  · exact Functor.LaxRightLinear.μᵣ_naturality_right G (HomCat.of g) (c := EndCat.of p)
      (c' := EndCat.of q) η
  · exact Functor.LaxRightLinear.μᵣ_naturality_left G (d := HomCat.of g) (d' := HomCat.of g') ζ
      (EndCat.of p)
  · have key {Z : P} (t : F.obj p ⊗ F.obj q ⊗ Φ.obj g ⟶ Z) :
        μ F p q ▷ Φ.obj g ≫
            (δ F p q ▷ Φ.obj g ≫ (MonoidalCategory.associator _ _ _).hom) ≫ t =
          (MonoidalCategory.associator _ _ _).hom ≫ t := by
      rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.μ_δ,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    exact (congrArg (μ F p q ▷ Φ.obj g ≫ ·)
      (Functor.LaxRightLinear.μᵣ_associativity G (HomCat.of g) (EndCat.of q) (EndCat.of p))).trans
        (key _)

end Points

end FurtherProofs.EmergentFermions
