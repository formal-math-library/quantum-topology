/-
The start of a visit of a point at a leg.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitEntry
import Canon.Lemmas.LatticeConjectures.Modular.VisitMap

/-!
# The start of a visit of a point

A point of any label and direction brought into the word of the legs, at a leg by creation with
its opposite or from the root as it is, is the open vertex of the entry alone, for any way of
writing the bundles as words of points, given by equations.

## Main results

* `LatticeConjectures.Modular.cupInsert_endVertex_fst`,
  `LatticeConjectures.Modular.cupInsert_endVertex_snd`,
  `LatticeConjectures.Modular.insert_endVertex_root`.
-/

open CategoryTheory MonoidalCategory FusionTheory BraidSlide

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding) [DecidableEq α] (hτi : Function.Involutive τ) {x x' z : α} {p : M × Bool}
  (hz : pt z = p) (t : Bool) {R F S : Bool → List α} {C : Fin 3 → List α}
  (hzx : τ z = x) (hC : C = fun _ => []) (A X : T.Obj)

include hzx hC in
/-- A point brought in at the first leg. -/
theorem cupInsert_endVertex_fst (hx : pt x = opposite p) (hR : R = fun _ => [])
    (hF : F = singleWords t x) (hS : S = fun _ => []) {er : 𝟙_ T.Obj ⟶ wordBundle T pt R}
    {ef : pointObj T (opposite p) ⟶ wordBundle T pt F} {es : 𝟙_ T.Obj ⟶ wordBundle T pt S}
    (her : er ≫ eqToHom (congrArg (wordBundle T pt) hR) = emptyBundle pt rfl)
    (hef : ef ≫ eqToHom (congrArg (wordBundle T pt) hF) =
      (pointEq hx).inv ≫ (singleBundle T pt x t).hom)
    (hes : es ≫ eqToHom (congrArg (wordBundle T pt) hS) = emptyBundle pt rfl) :
    letI := B.braidedCategory
    ((λ_ (A ⊗ X)).hom ≫ cupInsert p A ▷ X ≫ (α_ _ _ _).hom ≫
        pointObj T p ◁ (_ ◁ ((λ_ X).inv ≫ (ρ_ _).inv))) ≫
      insMap (pointObj T p) (ef ▷ A) (es ▷ X) 0 =
      er ▷ (A ⊗ X) ≫ capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
        (place t (pointObj T p) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hR hF hS hC
  simp only [eqToHom_refl, Category.comp_id] at her hef hes
  subst her hef hes
  refine Eq.trans ?_ (congrArg (· ≫ (place t (pointObj T p) [wordBundle T pt (singleWords t x) ⊗ A,
    wordBundle T pt (fun _ => []) ⊗ X] 0).hom)
    (endVertex_entry_fst hσ hτ B hz t hzx hx A X) |>.trans
      (Category.assoc _ _ _))
  have key : ∀ {P Q Y Z : T.Obj} (cu : A ⟶ P ⊗ (Q ⊗ A)) (f : Q ⊗ A ⟶ Y) (g : 𝟙_ T.Obj ⊗ X ⟶ Z),
      ((λ_ (A ⊗ X)).hom ≫ cu ▷ X ≫ (α_ _ _ _).hom ≫ P ◁ ((Q ⊗ A) ◁ ((λ_ X).inv ≫ (ρ_ _).inv))) ≫
          P ◁ (f ⊗ₘ (g ▷ 𝟙_ T.Obj)) =
        ((λ_ (A ⊗ X)).hom ≫ cu ▷ X ≫ (α_ _ _ _).hom ≫ P ◁ (f ⊗ₘ ((λ_ X).inv ≫ g ≫ (ρ_ Z).inv))) ≫
          𝟙 _ := fun {P Q Y Z} cu f g => by
    simp only [tensorHom_def, Category.assoc, Category.comp_id]
    monoidal
  exact key _ _ _

include hzx hC in
/-- A point brought in at the second leg. -/
theorem cupInsert_endVertex_snd (hx : pt x = opposite p) (hR : R = fun _ => [])
    (hF : F = fun _ => []) (hS : S = singleWords t x) {er : 𝟙_ T.Obj ⟶ wordBundle T pt R}
    {ef : 𝟙_ T.Obj ⟶ wordBundle T pt F} {es : pointObj T (opposite p) ⟶ wordBundle T pt S}
    (her : er ≫ eqToHom (congrArg (wordBundle T pt) hR) = emptyBundle pt rfl)
    (hef : ef ≫ eqToHom (congrArg (wordBundle T pt) hF) = emptyBundle pt rfl)
    (hes : es ≫ eqToHom (congrArg (wordBundle T pt) hS) =
      (pointEq hx).inv ≫ (singleBundle T pt x t).hom) :
    letI := B.braidedCategory
    ((λ_ (A ⊗ X)).hom ≫
        ((λ_ A).inv ⊗ₘ (cupInsert p X ≫
          pointObj T p ◁ (ρ_ (pointObj T (opposite p) ⊗ X)).inv))) ≫
      insMap (pointObj T p) (ef ▷ A) (es ▷ X) 1 =
      er ▷ (A ⊗ X) ≫ capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
        (place t (pointObj T p) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 1).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hR hF hS hC
  simp only [eqToHom_refl, Category.comp_id] at her hef hes
  subst her hef hes
  rw [← Category.assoc, ← endVertex_entry_snd hσ hτ B hz t hzx hx A X]
  simp only [Category.assoc]
  refine Eq.trans ?_ (congrArg (fun f => _ ≫ _ ≫ f) (Iso.inv_hom_id _)).symm
  have key : ∀ {P Q Y Z : T.Obj} (cu : X ⟶ P ⊗ (Q ⊗ X)) (f : 𝟙_ T.Obj ⊗ A ⟶ Y) (g : Q ⊗ X ⟶ Z),
      ((λ_ (A ⊗ X)).hom ≫ ((λ_ A).inv ⊗ₘ (cu ≫ P ◁ (ρ_ _).inv))) ≫
          (f ⊗ₘ (P ◁ g ▷ 𝟙_ T.Obj)) =
        (λ_ (A ⊗ X)).hom ≫ (((λ_ A).inv ≫ f) ⊗ₘ (cu ≫ P ◁ (g ≫ (ρ_ Z).inv))) ≫ 𝟙 _ :=
      fun {P Q Y Z} cu f g => by
    simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
      ← MonoidalCategory.whiskerLeft_comp, rightUnitor_inv_naturality]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact key (cupInsert p X) (emptyBundle (T := T) pt (w := fun _ => []) rfl ▷ A)
    (((pointEq hx).inv ≫ (singleBundle T pt x t).hom) ▷ X)

include hzx hC in
/-- A point brought in from the root: with the twist of a start on the root. -/
theorem insert_endVertex_root (hxx : σ x' = x) (hx' : pt x' = p)
    (hR : R = singleWords t x') (hF : F = fun _ => []) (hS : S = fun _ => [])
    {er : pointObj T p ⟶ wordBundle T pt R} {ef : 𝟙_ T.Obj ⟶ wordBundle T pt F}
    {es : 𝟙_ T.Obj ⟶ wordBundle T pt S}
    (her : er ≫ eqToHom (congrArg (wordBundle T pt) hR) =
      (pointEq hx').inv ≫ (singleBundle T pt x' t).hom)
    (hef : ef ≫ eqToHom (congrArg (wordBundle T pt) hF) = emptyBundle pt rfl)
    (hes : es ≫ eqToHom (congrArg (wordBundle T pt) hS) = emptyBundle pt rfl) {c : ℂ}
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z)))) :
    letI := B.braidedCategory
    c • (pointObj T p ◁ ((λ_ A).inv ⊗ₘ ((λ_ X).inv ≫ (ρ_ _).inv)) ≫
        insMap (pointObj T p) (ef ▷ A) (es ▷ X) 0) =
      er ▷ (A ⊗ X) ≫ capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
        (place t (pointObj T p) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hR hF hS hC
  simp only [eqToHom_refl, Category.comp_id] at her hef hes
  subst her hef hes
  rw [comp_whiskerRight, Category.assoc]
  refine Eq.trans ?_ (congrArg (fun f => (pointEq (T := T) hx').inv ▷ (A ⊗ X) ≫
    f ≫ (place t (pointObj T p) [wordBundle T pt (fun _ => []) ⊗ A,
      wordBundle T pt (fun _ => []) ⊗ X] 0).hom)
    (endVertex_entry_root hσ hτ B hτi hz t hzx hxx hx' hc A X) |>.trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, inv_hom_whiskerRight_assoc]
  congr 1
  have key : ∀ {P Y Z : T.Obj} (f : 𝟙_ T.Obj ⊗ A ⟶ Y) (g : 𝟙_ T.Obj ⊗ X ⟶ Z),
      P ◁ ((λ_ A).inv ⊗ₘ ((λ_ X).inv ≫ (ρ_ _).inv)) ≫ P ◁ (f ⊗ₘ (g ▷ 𝟙_ T.Obj)) =
        P ◁ (((λ_ A).inv ≫ f) ⊗ₘ ((λ_ X).inv ≫ g ≫ (ρ_ Z).inv)) ≫ 𝟙 _ :=
      fun {P Y Z} f g => by
    simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
      ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    rw [rightUnitor_inv_naturality]
  exact key _ _

end LatticeConjectures.Modular
