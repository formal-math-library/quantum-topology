/-
Turning round the cap of a sheeted pair that passes an object.
-/
import Canon.Lemmas.LatticeConjectures.Modular.Kill
import Canon.Lemmas.LatticeConjectures.Modular.Sheeted
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Caps and cups of sheeted pairs behind an object

An object passed by a sheeted pair `p` that is capped behind it, then by the reverse of a sheeted
pair `p'` that is created behind it, is passed by the single sheeted pair `q ⊗ p`, for a dual `q`
of `p'`, capped behind it.

## Main results

* `LatticeConjectures.Modular.passCup_eq_passCap`: a cup behind an object is a cap of the dual.
* `LatticeConjectures.Modular.whiskerLeft_passCap_comp_passCap`: two caps are one cap.
* `LatticeConjectures.Modular.passCap_comp_passCup`: a cap then a cup is one cap.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal ExactPairing

namespace LatticeConjectures.Modular

universe v u v' u'

/-- A pairing in each factor gives a pairing of pairs. -/
@[implicit_reducible]
def prodPairing {C : Type u} [Category.{v} C] [MonoidalCategory C] (p q : C × C)
    (h₁ : ExactPairing p.1 q.1) (h₂ : ExactPairing p.2 q.2) : ExactPairing p q where
  coevaluation' := (h₁.coevaluation', h₂.coevaluation')
  evaluation' := (h₁.evaluation', h₂.evaluation')
  coevaluation_evaluation' :=
    Prod.ext h₁.coevaluation_evaluation' h₂.coevaluation_evaluation'
  evaluation_coevaluation' :=
    Prod.ext h₁.evaluation_coevaluation' h₂.evaluation_coevaluation'

section Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The image of a cup under a monoidal functor. -/
def mapCup {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) : 𝟙_ D ⟶ F.obj X ⊗ F.obj Y :=
  ε F ≫ F.map c ≫ δ F X Y

/-- The image of a cap under a monoidal functor. -/
def mapCap {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) : F.obj X ⊗ F.obj Y ⟶ 𝟙_ D :=
  μ F X Y ≫ F.map e ≫ η F

/-- The image of a pairing straightens. -/
theorem mapCup_mapCap (X Y : C) [ExactPairing X Y] :
    (mapCup F (η_ X Y) ▷ F.obj X) ≫ (α_ _ _ _).hom ≫ (F.obj X ◁ mapCap F (ε_ X Y)) =
      (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
  simp only [F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc] at h
  rw [cancel_epi, ← cancel_mono (δ F X (𝟙_ C))] at h
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h
  simp only [mapCup, mapCap, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have h' := congrArg (fun f => (ε F ▷ F.obj X) ≫ f ≫ (F.obj X ◁ η F)) h
  simp only [Category.assoc] at h'
  rw [h']
  simp

end Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object is passed by the reverse of a sheeted pair that is created behind it. -/
noncomputable def passCup {p : C × C} (g : 𝟙_ C ⟶ (tensor C).obj p) (a : C) :
    a ⟶ (tensor C).obj p ⊗ a :=
  (ρ_ a).inv ≫ (a ◁ g) ≫ (half p a).inv

/-- A cup of a sheeted pair behind an object is a cap of its dual behind the object. -/
theorem passCup_eq_passCap {p : C × C} (q : C × C) [ExactPairing p q]
    (g : 𝟙_ C ⟶ (tensor C).obj p) (a : C) :
    passCup g a = (λ_ a).inv ≫ (mapCup (tensor C) (η_ p q) ▷ a) ≫ (α_ _ _ _).hom ≫
      ((tensor C).obj p ◁ passCap (P := q.1) (Q := q.2)
        (((ρ_ _).inv ≫ ((tensor C).obj q ◁ g)) ≫ mapCap (tensor C) (ε_ p q)) a) := by
  set κ : (tensor C).obj q ⟶ 𝟙_ C :=
    ((ρ_ _).inv ≫ ((tensor C).obj q ◁ g)) ≫ mapCap (tensor C) (ε_ p q) with hκ
  have hz : mapCup (tensor C) (η_ p q) ≫ ((tensor C).obj p ◁ κ) ≫ (ρ_ _).hom = g := by
    calc _ = (ρ_ _).inv ≫ ((mapCup (tensor C) (η_ p q) ▷ 𝟙_ C) ≫
          ((tensor C).obj p ⊗ (tensor C).obj q) ◁ g) ≫ (α_ _ _ _).hom ≫
            ((tensor C).obj p ◁ mapCap (tensor C) (ε_ p q)) ≫ (ρ_ _).hom := by
          rw [hκ]; monoidal
      _ = (ρ_ _).inv ≫ (𝟙_ C ◁ g) ≫ ((mapCup (tensor C) (η_ p q) ▷ (tensor C).obj p) ≫
            (α_ _ _ _).hom ≫ ((tensor C).obj p ◁ mapCap (tensor C) (ε_ p q))) ≫
              (ρ_ _).hom := by
          rw [← whisker_exchange]; simp only [Category.assoc]
      _ = g := by rw [mapCup_mapCap]; monoidal
  rw [← cancel_mono (half p a).hom]
  simp only [passCup, passCap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  symm
  calc _ = (λ_ a).inv ≫ (mapCup (tensor C) (η_ p q) ▷ a) ≫ (α_ _ _ _).hom ≫
        ((tensor C).obj p ◁ (half q a).hom) ≫ (α_ _ _ _).inv ≫
          ((((tensor C).obj p ⊗ a) ◁ κ) ≫ ((half p a).hom ▷ 𝟙_ C)) ≫ (ρ_ _).hom := by
        monoidal
    _ = (λ_ a).inv ≫ (mapCup (tensor C) (η_ p q) ▷ a) ≫
        ((α_ _ _ _).hom ≫ ((tensor C).obj p ◁ (half q a).hom) ≫ (α_ _ _ _).inv ≫
          ((half p a).hom ▷ (tensor C).obj q) ≫ (α_ _ _ _).hom) ≫
            (a ◁ (((tensor C).obj p ◁ κ) ≫ (ρ_ _).hom)) := by
        rw [whisker_exchange]; monoidal
    _ = (λ_ a).inv ≫ ((mapCup (tensor C) (η_ p q) ≫ μ (tensor C) p q) ▷ a) ≫
        (half (p ⊗ q) a).hom ≫ (a ◁ δ (tensor C) p q) ≫
          (a ◁ (((tensor C).obj p ◁ κ) ≫ (ρ_ _).hom)) := by
        simp only [comp_whiskerRight, Category.assoc, half_μ_assoc,
          ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, whiskerLeft_id,
          Category.id_comp]
    _ = (λ_ a).inv ≫ (ε (tensor C) ▷ a ≫ (half (𝟙_ (C × C)) a).hom) ≫
        (a ◁ ((tensor C).map (η_ p q) ≫ δ (tensor C) p q ≫ ((tensor C).obj p ◁ κ) ≫
          (ρ_ _).hom)) := by
        simp only [mapCup, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
          comp_whiskerRight, whiskerLeft_comp, half_naturality_left_assoc]
    _ = (ρ_ a).inv ≫ (a ◁ g) := by
        rw [half_tensorUnit]
        simp only [mapCup, Category.assoc] at hz
        rw [show ∀ f, (λ_ a).inv ≫ ((λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ ε (tensor C)) ≫ (a ◁ f) =
          (ρ_ a).inv ≫ (a ◁ (ε (tensor C) ≫ f)) from fun f => by simp, hz]

/-- Two caps behind an object are the cap of the product of the two sheeted pairs. -/
theorem whiskerLeft_passCap_comp_passCap (p q : C × C) (κ : (tensor C).obj p ⟶ 𝟙_ C)
    (κ' : (tensor C).obj q ⟶ 𝟙_ C) (a : C) :
    ((tensor C).obj q ◁ passCap (P := p.1) (Q := p.2) κ a) ≫
        passCap (P := q.1) (Q := q.2) κ' a =
      (α_ _ _ _).inv ≫ (μ (tensor C) q p ▷ a) ≫
        passCap (P := (q ⊗ p).1) (Q := (q ⊗ p).2)
          (δ (tensor C) q p ≫ ((tensor C).obj q ◁ κ) ≫ (ρ_ _).hom ≫ κ') a := by
  simp only [passCap]
  calc _ = ((tensor C).obj q ◁ (half p a).hom) ≫ (α_ _ _ _).inv ≫
        ((((tensor C).obj q ⊗ a) ◁ κ) ≫ ((half q a).hom ▷ 𝟙_ C)) ≫ (ρ_ _).hom ≫
          (a ◁ κ') ≫ (ρ_ _).hom := by
        monoidal
    _ = (((tensor C).obj q ◁ (half p a).hom) ≫ (α_ _ _ _).inv ≫
        ((half q a).hom ▷ (tensor C).obj p) ≫ (α_ _ _ _).hom) ≫
          (a ◁ (((tensor C).obj q ◁ κ) ≫ (ρ_ _).hom ≫ κ')) ≫ (ρ_ _).hom := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [half_μ_assoc, ← whiskerLeft_comp_assoc a (μ (tensor C) q p),
          Functor.Monoidal.μ_δ_assoc]
        simp

/-- A cap behind an object and then a cup behind it are one cap of the dual of the second pair
next to the first. -/
theorem passCap_comp_passCup (p : C × C) {p' : C × C} (q : C × C) [ExactPairing p' q]
    (κ : (tensor C).obj p ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ (tensor C).obj p') (a : C) :
    passCap (P := p.1) (Q := p.2) κ a ≫ passCup g a =
      (((λ_ _).inv ≫ (mapCup (tensor C) (η_ p' q) ▷ (tensor C).obj p) ≫ (α_ _ _ _).hom ≫
          ((tensor C).obj p' ◁ μ (tensor C) q p)) ▷ a) ≫ (α_ _ _ _).hom ≫
        ((tensor C).obj p' ◁ passCap (P := (q ⊗ p).1) (Q := (q ⊗ p).2)
          (δ (tensor C) q p ≫ ((tensor C).obj q ◁ κ) ≫ (ρ_ _).hom ≫
            ((ρ_ _).inv ≫ ((tensor C).obj q ◁ g)) ≫ mapCap (tensor C) (ε_ p' q)) a) := by
  rw [passCup_eq_passCap q]
  set κ' : (tensor C).obj q ⟶ 𝟙_ C :=
    ((ρ_ _).inv ≫ ((tensor C).obj q ◁ g)) ≫ mapCap (tensor C) (ε_ p' q)
  set c := mapCup (tensor C) (η_ p' q)
  have h2 := whiskerLeft_passCap_comp_passCap p q κ κ' a
  calc _ = (λ_ _).inv ≫ ((𝟙_ C ◁ passCap (P := p.1) (Q := p.2) κ a) ≫ (c ▷ a)) ≫
        (α_ _ _ _).hom ≫ ((tensor C).obj p' ◁ passCap (P := q.1) (Q := q.2) κ' a) := by
        monoidal
    _ = (λ_ _).inv ≫ (c ▷ ((tensor C).obj p ⊗ a)) ≫ (α_ _ _ _).hom ≫
        ((tensor C).obj p' ◁ (((tensor C).obj q ◁ passCap (P := p.1) (Q := p.2) κ a) ≫
          passCap (P := q.1) (Q := q.2) κ' a)) := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [h2]; monoidal

end LatticeConjectures.Modular
