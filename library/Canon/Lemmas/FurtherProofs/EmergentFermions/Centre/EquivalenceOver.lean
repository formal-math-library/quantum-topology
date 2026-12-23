/-
Equivalences of half-braided objects.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CompatibleCells

/-!
# Equivalences of half-braided objects

A 1-morphism of the Drinfeld centre that is an equivalence below is an equivalence of the centre,
and an adjoint equivalence below whose 1-morphism is one of the centre is one of the centre. So
2-morphisms of the centre may be tested after whiskering with an equivalence on either side.

## Main definitions and results

* `FurtherProofs.EmergentFermions.equivalenceOver`: adjoint equivalences over one below.
* `FurtherProofs.EmergentFermions.isEquivalence_of_below`: equivalences of half-braided objects.
* `FurtherProofs.EmergentFermions.cellCompatible_of_whiskerRight`: 2-morphisms of the centre after
  whiskering on the right.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

/-- The component at an object of an adjoint equivalence of pseudofunctors. -/
def appEquivalence {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}
    (e : Bicategory.Equivalence F G) (X : B) : Bicategory.Equivalence (F.obj X) (G.obj X) where
  hom := e.hom.app X
  inv := e.inv.app X
  unit :=
    { hom := e.unit.hom.as.app X
      inv := e.unit.inv.as.app X
      hom_inv_id := congrArg (fun m => m.as.app X) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app X) e.unit.inv_hom_id }
  counit :=
    { hom := e.counit.hom.as.app X
      inv := e.counit.inv.as.app X
      hom_inv_id := congrArg (fun m => m.as.app X) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app X) e.counit.inv_hom_id }
  left_triangle := Iso.ext (Equivalence.appAdjunction e X).left_triangle

/-- A square between inverses is determined by that between the 1-morphisms. -/
theorem core_inverseSquare {p q r s : C} {u : p ⟶ q} {v : r ⟶ s} {f : p ⟶ r} {f' : q ⟶ s}
    {g : r ⟶ p} {g' : s ⟶ q} {η : 𝟙 p ≅ f ≫ g} {η' : 𝟙 q ≅ f' ≫ g'} {N : u ≫ f' ≅ f ≫ v}
    {I : v ≫ g' ≅ g ≫ u}
    (h : u ◁ η'.hom ≫ (α_ _ _ _).inv ≫ N.hom ▷ g' ≫ (α_ _ _ _).hom ≫ f ◁ I.hom ≫ (α_ _ _ _).inv =
      ((ρ_ u).hom ≫ (λ_ u).inv) ≫ η.hom ▷ u) :
    f ◁ I.hom = (α_ _ _ _).inv ≫ N.inv ▷ g' ≫ (α_ _ _ _).hom ≫ u ◁ η'.inv ≫ (ρ_ u).hom ≫
      (λ_ u).inv ≫ η.hom ▷ u ≫ (α_ _ _ _).hom := by
  have h' := congrArg (fun z => z ≫ (α_ f g u).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [← h']
  simp

/-- An inverse below of a 1-morphism of the centre, as a 1-morphism of the centre. -/
def invHom {X Y : HalfBraided MC} (f : X ⟶ Y) {g : Y.obj ⟶ X.obj}
    (η : 𝟙 X.obj ≅ TwoHalfBraiding.Hom.hom f ≫ g) (ε : g ≫ TwoHalfBraiding.Hom.hom f ≅ 𝟙 Y.obj) :
    Y ⟶ X :=
  ⟨g, (exists_cell_of_inverse f η ε).choose, (exists_cell_of_inverse f η ε).choose_spec.1,
    (exists_cell_of_inverse f η ε).choose_spec.2.1⟩

/-- The unit of an inverse of a 1-morphism of the centre. -/
def invUnit {X Y : HalfBraided MC} (f : X ⟶ Y) {g : Y.obj ⟶ X.obj}
    (η : 𝟙 X.obj ≅ TwoHalfBraiding.Hom.hom f ≫ g) (ε : g ≫ TwoHalfBraiding.Hom.hom f ≅ 𝟙 Y.obj) :
    𝟙 X ≅ f ≫ invHom f η ε :=
  HalfBraided.isoMk η (exists_cell_of_inverse f η ε).choose_spec.2.2

/-- The counit of an adjunction of an equivalence is determined by its unit. -/
theorem core_whiskerLeft_counit {p q : C} {f : p ⟶ q} {g : q ⟶ p} {η : 𝟙 p ≅ f ≫ g}
    {ε : g ≫ f ≅ 𝟙 q} (h : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm) :
    f ◁ ε.hom = (α_ f g f).inv ≫ η.inv ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
  have h' : η.hom ▷ f ⊗≫ f ◁ ε.hom = (λ_ f).hom ≫ (ρ_ f).inv := congrArg Iso.hom h
  rw [← h']
  simp [bicategoricalComp]

/-- The counit of an inverse of a 1-morphism of the centre that is adjoint to it below. -/
def invCounit {X Y : HalfBraided MC} (f : X ⟶ Y) {g : Y.obj ⟶ X.obj}
    (η : 𝟙 X.obj ≅ TwoHalfBraiding.Hom.hom f ≫ g) (ε : g ≫ TwoHalfBraiding.Hom.hom f ≅ 𝟙 Y.obj)
    (h : leftZigzagIso η ε = λ_ _ ≪≫ (ρ_ _).symm) : invHom f η ε ≫ f ≅ 𝟙 Y :=
  HalfBraided.isoMk ε (cellCompatible_of_whiskerLeft ⟨g, ⟨η⟩, ⟨ε⟩⟩ (TwoHalfBraiding.Hom.cell f)
    ((congrArg (CellCompatible _ _) (core_whiskerLeft_counit h)).mpr
      ((α_ f (invHom f η ε) f).inv ≫ (invUnit f η ε).inv ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv).2))

/-- An adjoint equivalence below is one of the centre if its 1-morphism is. -/
def equivalenceOver {X Y : HalfBraided MC} (e : Bicategory.Equivalence X.obj Y.obj)
    (γ : CellOver MC.toTensorAssociator X.braiding.app Y.braiding.app e.hom)
    (h : CellNatural X.braiding.squares Y.braiding.squares γ)
    (h' : CellMonoidal X.braiding.monoidality Y.braiding.monoidality γ) :
    Bicategory.Equivalence X Y where
  hom := ⟨e.hom, γ, h, h'⟩
  inv := invHom (X := X) (Y := Y) ⟨e.hom, γ, h, h'⟩ e.unit e.counit
  unit := invUnit (X := X) (Y := Y) ⟨e.hom, γ, h, h'⟩ e.unit e.counit
  counit := invCounit (X := X) (Y := Y) ⟨e.hom, γ, h, h'⟩ e.unit e.counit e.left_triangle
  left_triangle := Iso.ext (Subtype.ext (congrArg Iso.hom e.left_triangle))

/-- A 1-morphism of the centre over an equivalence is an equivalence. -/
theorem isEquivalence_of_below {X Y : HalfBraided MC} (f : X ⟶ Y)
    (h : Bicategory.IsEquivalence (TwoHalfBraiding.Hom.hom f)) : Bicategory.IsEquivalence f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  exact ⟨invHom f e.unit e.counit, ⟨invUnit f e.unit e.counit⟩,
    ⟨invCounit f e.unit e.counit e.left_triangle⟩⟩

/-- A 2-morphism below is one of the centre if its composite with invertible ones is. -/
theorem cellCompatible_of_comp {X Y : HalfBraided MC} {f g f' g' : X ⟶ Y}
    {η : TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom g} (p : f' ≅ f) (q : g ≅ g')
    (t : f' ⟶ g') (h : p.hom.1 ≫ η ≫ q.hom.1 = t.1) :
    CellCompatible (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) η := by
  have hp : p.inv.1 ≫ p.hom.1 = 𝟙 _ := congrArg Subtype.val p.inv_hom_id
  have hq : q.hom.1 ≫ q.inv.1 = 𝟙 _ := congrArg Subtype.val q.hom_inv_id
  have e : η = p.inv.1 ≫ t.1 ≫ q.inv.1 := by
    rw [← h]
    simp only [Category.assoc, hq, Category.comp_id, reassoc_of% hp]
  exact e ▸ (p.inv ≫ t ≫ q.inv).2

/-- Whiskering with an equivalence of the centre on the right reflects 2-morphisms of the
centre. -/
theorem cellCompatible_of_whiskerRight {X Y W : HalfBraided MC} {f g : X ⟶ Y}
    {η : TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom g} (e : Bicategory.Equivalence Y W)
    (h : CellCompatible (TwoHalfBraiding.Hom.cell (f ≫ e.hom))
      (TwoHalfBraiding.Hom.cell (g ≫ e.hom)) (η ▷ TwoHalfBraiding.Hom.hom e.hom)) :
    CellCompatible (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) η := by
  let i (k : X ⟶ Y) : k ≅ (k ≫ e.hom) ≫ e.inv :=
    (ρ_ k).symm ≪≫ whiskerLeftIso k e.unit ≪≫ (α_ _ _ _).symm
  refine cellCompatible_of_comp (Iso.refl _) (i g)
    ((i f).hom ≫ (⟨_, h⟩ : f ≫ e.hom ⟶ g ≫ e.hom) ▷ e.inv) ?_
  refine (Category.id_comp _).trans ?_
  have hc {a b c : C} {u v : a ⟶ b} (z : u ⟶ v) {k : b ⟶ c} {l : c ⟶ b} (θ : 𝟙 b ⟶ k ≫ l) :
      z ≫ (ρ_ v).inv ≫ v ◁ θ ≫ (α_ _ _ _).inv =
        ((ρ_ u).inv ≫ u ◁ θ ≫ (α_ _ _ _).inv) ≫ z ▷ k ▷ l := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    simp
  exact hc _ _

end FurtherProofs.EmergentFermions
end
