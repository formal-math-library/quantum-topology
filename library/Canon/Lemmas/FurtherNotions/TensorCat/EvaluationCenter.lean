/-
The Drinfeld centre of a finite tensor category is the category of 2-endomorphisms, of the form
`X ⊙ₗ -`, of the category as a bimodule category over its enveloping category.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.TCSep.CenterLift

/-!
# Central objects acting on the evaluation bimodule category

Let `C` be a finite tensor category and let `P` present `E` as the product `C ⊠ Cᵐᵒᵖ`, which acts
on `C` by tensoring on the two sides (`TensorCat.FinTensorCat.Product.evaluation`). An object `X`
of the Drinfeld centre of `C` gives the object `X ⊠ 𝟙` of the Drinfeld centre of `E`, which acts
on `C` by the 2-morphism `(X ⊠ 𝟙) ⊙ₗ -`. This functor from the Drinfeld centre of `C` to the
2-endomorphisms of the bimodule category `C` is full and faithful
(`FurtherNotions.EvaluationCenter.full_centerLift_comp_actCenter`,
`FurtherNotions.EvaluationCenter.faithful_centerLift_comp_actCenter`).

The action of `c ⊠ d` on an object `m` is `(c ⊗ m) ⊗ d`, so a 3-morphism from `(Y ⊠ 𝟙) ⊙ₗ -` to
`(X ⊠ 𝟙) ⊙ₗ -` is a natural family `ζ m : Y ⊗ m ⟶ X ⊗ m`. Its compatibility with the action of the
objects `𝟙 ⊠ d` says that `ζ` is tensoring with one morphism `ψ : Y ⟶ X`, and its compatibility
with the action of the objects `c ⊠ 𝟙` says that `ψ` commutes with the half-braidings
(`FurtherNotions.EvaluationCenter.exists_eq_map_actionHomLeft`).
-/

namespace FurtherNotions.EvaluationCenter

open CategoryTheory MonoidalCategory MonoidalOpposite

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction

section Action

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {E : Type u₂} [Category.{v₂} E]
  [MonoidalCategory E] [MonoidalLeftAction E C] {F : C × Cᴹᵒᵖ ⥤ E} [hF : F.Monoidal]
  (e : ∀ (x : C × Cᴹᵒᵖ) (m : C), F.obj x ⊙ₗ m ≅ (x.1 ⊗ m) ⊗ x.2.unmop)

/-- Let `E` act on `C` so that `F (c, d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d` for a monoidal functor `F` from
`C × Cᴹᵒᵖ`. The isomorphism of `F (X, 𝟙) ⊙ₗ F (c, d) ⊙ₗ m` with `F (c, d) ⊙ₗ F (X, 𝟙) ⊙ₗ m` that a
morphism `b : X ⊗ c ⟶ c ⊗ X` gives through `F` is the morphism that `b` gives in `C`. -/
theorem braiding_comp_iso
    (hl : ∀ {x x' : C × Cᴹᵒᵖ} (f : x ⟶ x') (m : C),
      F.map f ⊵ₗ m ≫ (e x' m).hom = (e x m).hom ≫ ((f.1 ▷ m) ⊗ₘ f.2.unmop))
    (ha : ∀ (x x' : C × Cᴹᵒᵖ) (m : C),
      (αₗ (F.obj x) (F.obj x') m).hom ≫ F.obj x ⊴ₗ (e x' m).hom ≫
          (e x ((x'.1 ⊗ m) ⊗ x'.2.unmop)).hom =
        μ F x x' ⊵ₗ m ≫ (e (x ⊗ x') m).hom ≫
          (α_ ((x.1 ⊗ x'.1) ⊗ m) x'.2.unmop x.2.unmop).inv ≫
            ((α_ x.1 x'.1 m).hom ▷ x'.2.unmop ≫ (α_ x.1 (x'.1 ⊗ m) x'.2.unmop).hom) ▷ x.2.unmop)
    {X c : C} (d : Cᴹᵒᵖ) (b : X ⊗ c ⟶ c ⊗ X) (m : C) :
    ((αₗ (F.obj (X, 𝟙_ Cᴹᵒᵖ)) (F.obj (c, d)) m).inv ≫
        (μ F (X, 𝟙_ Cᴹᵒᵖ) (c, d) ≫ F.map (Prod.mkHom b ((λ_ d).hom ≫ (ρ_ d).inv)) ≫
          δ F (c, d) (X, 𝟙_ Cᴹᵒᵖ)) ⊵ₗ m ≫ (αₗ (F.obj (c, d)) (F.obj (X, 𝟙_ Cᴹᵒᵖ)) m).hom) ≫
        F.obj (c, d) ⊴ₗ (e (X, 𝟙_ Cᴹᵒᵖ) m).hom ≫ (e (c, d) ((X ⊗ m) ⊗ 𝟙_ C)).hom =
      F.obj (X, 𝟙_ Cᴹᵒᵖ) ⊴ₗ (e (c, d) m).hom ≫ (e (X, 𝟙_ Cᴹᵒᵖ) ((c ⊗ m) ⊗ d.unmop)).hom ≫
        (ρ_ _).hom ≫ (α_ X (c ⊗ m) d.unmop).inv ≫
          ((α_ X c m).inv ≫ b ▷ m ≫ (α_ c X m).hom ≫ c ◁ (ρ_ (X ⊗ m)).inv) ▷ d.unmop := by
  have h₁ : (αₗ (F.obj (X, 𝟙_ Cᴹᵒᵖ)) (F.obj (c, d)) m).hom ≫
      F.obj (X, 𝟙_ Cᴹᵒᵖ) ⊴ₗ (e (c, d) m).hom ≫ (e (X, 𝟙_ Cᴹᵒᵖ) ((c ⊗ m) ⊗ d.unmop)).hom =
      μ F (X, 𝟙_ Cᴹᵒᵖ) (c, d) ⊵ₗ m ≫ (e ((X, 𝟙_ Cᴹᵒᵖ) ⊗ (c, d)) m).hom ≫
        (α_ ((X ⊗ c) ⊗ m) d.unmop (𝟙_ C)).inv ≫
          ((α_ X c m).hom ▷ d.unmop ≫ (α_ X (c ⊗ m) d.unmop).hom) ▷ 𝟙_ C :=
    ha (X, 𝟙_ Cᴹᵒᵖ) (c, d) m
  have h₂ : (αₗ (F.obj (c, d)) (F.obj (X, 𝟙_ Cᴹᵒᵖ)) m).hom ≫
      F.obj (c, d) ⊴ₗ (e (X, 𝟙_ Cᴹᵒᵖ) m).hom ≫ (e (c, d) ((X ⊗ m) ⊗ 𝟙_ C)).hom =
      μ F (c, d) (X, 𝟙_ Cᴹᵒᵖ) ⊵ₗ m ≫ (e ((c, d) ⊗ (X, 𝟙_ Cᴹᵒᵖ)) m).hom ≫
        (α_ ((c ⊗ X) ⊗ m) (𝟙_ C) d.unmop).inv ≫
          ((α_ c X m).hom ▷ 𝟙_ C ≫ (α_ c (X ⊗ m) (𝟙_ C)).hom) ▷ d.unmop :=
    ha (c, d) (X, 𝟙_ Cᴹᵒᵖ) m
  have h₃ : F.map (Prod.mkHom b ((λ_ d).hom ≫ (ρ_ d).inv)) ⊵ₗ m ≫
        (e ((c, d) ⊗ (X, 𝟙_ Cᴹᵒᵖ)) m).hom =
      (e ((X, 𝟙_ Cᴹᵒᵖ) ⊗ (c, d)) m).hom ≫ ((b ▷ m) ⊗ₘ ((ρ_ d.unmop).hom ≫ (λ_ d.unmop).inv)) :=
    hl (x := (X, 𝟙_ Cᴹᵒᵖ) ⊗ (c, d)) (x' := (c, d) ⊗ (X, 𝟙_ Cᴹᵒᵖ)) _ m
  have h₄ : δ F (c, d) (X, 𝟙_ Cᴹᵒᵖ) ⊵ₗ m ≫ μ F (c, d) (X, 𝟙_ Cᴹᵒᵖ) ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.δ_μ,
      MonoidalLeftAction.id_actionHomLeft]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [h₂, reassoc_of% h₄, reassoc_of% h₃, Iso.inv_comp_eq, reassoc_of% h₁]
  congr 2
  simp only [tensorHom_def]
  monoidal

/-- Let `E` act on `C` so that `F (c, d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d` for a monoidal functor `F` from
`C × Cᴹᵒᵖ`. Let `X` and `Y` be objects of `C` with families `bX c : X ⊗ c ⟶ c ⊗ X` and
`bY c : Y ⊗ c ⟶ c ⊗ Y` given at `c = 𝟙` by the unit constraints. A natural family of morphisms
`F (Y, 𝟙) ⊙ₗ m ⟶ F (X, 𝟙) ⊙ₗ m` that is compatible with the action of the objects `F (c, d)`, for
the morphisms given by `bX` and `bY`, comes from one morphism `Y ⟶ X` that commutes with `bY` and
`bX`. -/
theorem exists_eq_map_actionHomLeft
    (hl : ∀ {x x' : C × Cᴹᵒᵖ} (f : x ⟶ x') (m : C),
      F.map f ⊵ₗ m ≫ (e x' m).hom = (e x m).hom ≫ ((f.1 ▷ m) ⊗ₘ f.2.unmop))
    (hr : ∀ (x : C × Cᴹᵒᵖ) {m m' : C} (g : m ⟶ m'),
      F.obj x ⊴ₗ g ≫ (e x m').hom = (e x m).hom ≫ (x.1 ◁ g) ▷ x.2.unmop)
    (ha : ∀ (x x' : C × Cᴹᵒᵖ) (m : C),
      (αₗ (F.obj x) (F.obj x') m).hom ≫ F.obj x ⊴ₗ (e x' m).hom ≫
          (e x ((x'.1 ⊗ m) ⊗ x'.2.unmop)).hom =
        μ F x x' ⊵ₗ m ≫ (e (x ⊗ x') m).hom ≫
          (α_ ((x.1 ⊗ x'.1) ⊗ m) x'.2.unmop x.2.unmop).inv ≫
            ((α_ x.1 x'.1 m).hom ▷ x'.2.unmop ≫ (α_ x.1 (x'.1 ⊗ m) x'.2.unmop).hom) ▷ x.2.unmop)
    {X Y : C} {bX : ∀ c, X ⊗ c ⟶ c ⊗ X} {bY : ∀ c, Y ⊗ c ⟶ c ⊗ Y}
    (hX : bX (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv) (hY : bY (𝟙_ C) = (ρ_ Y).hom ≫ (λ_ Y).inv)
    {ξ : ∀ m : C, F.obj (Y, 𝟙_ Cᴹᵒᵖ) ⊙ₗ m ⟶ F.obj (X, 𝟙_ Cᴹᵒᵖ) ⊙ₗ m}
    (hnat : ∀ {m m' : C} (g : m ⟶ m'),
      F.obj (Y, 𝟙_ Cᴹᵒᵖ) ⊴ₗ g ≫ ξ m' = ξ m ≫ F.obj (X, 𝟙_ Cᴹᵒᵖ) ⊴ₗ g)
    (hlin : ∀ (c : C) (d : Cᴹᵒᵖ) (m : C),
      ((αₗ (F.obj (Y, 𝟙_ Cᴹᵒᵖ)) (F.obj (c, d)) m).inv ≫
          (μ F (Y, 𝟙_ Cᴹᵒᵖ) (c, d) ≫ F.map (Prod.mkHom (bY c) ((λ_ d).hom ≫ (ρ_ d).inv)) ≫
            δ F (c, d) (Y, 𝟙_ Cᴹᵒᵖ)) ⊵ₗ m ≫ (αₗ (F.obj (c, d)) (F.obj (Y, 𝟙_ Cᴹᵒᵖ)) m).hom) ≫
          F.obj (c, d) ⊴ₗ ξ m =
        ξ (F.obj (c, d) ⊙ₗ m) ≫ (αₗ (F.obj (X, 𝟙_ Cᴹᵒᵖ)) (F.obj (c, d)) m).inv ≫
          (μ F (X, 𝟙_ Cᴹᵒᵖ) (c, d) ≫ F.map (Prod.mkHom (bX c) ((λ_ d).hom ≫ (ρ_ d).inv)) ≫
            δ F (c, d) (X, 𝟙_ Cᴹᵒᵖ)) ⊵ₗ m ≫ (αₗ (F.obj (c, d)) (F.obj (X, 𝟙_ Cᴹᵒᵖ)) m).hom) :
    ∃ ψ : Y ⟶ X, (∀ c, ψ ▷ c ≫ bX c = bY c ≫ c ◁ ψ) ∧
      ∀ m, ξ m = F.map (Prod.mkHom ψ (𝟙 (𝟙_ Cᴹᵒᵖ))) ⊵ₗ m := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ∀ m, Y ⊗ m ⟶ X ⊗ m, ∀ m, ξ m ≫ (e (X, 𝟙_ Cᴹᵒᵖ) m).hom =
      (e (Y, 𝟙_ Cᴹᵒᵖ) m).hom ≫ (ρ_ (Y ⊗ m)).hom ≫ ζ m ≫ (ρ_ (X ⊗ m)).inv :=
    ⟨fun m => (ρ_ (Y ⊗ m)).inv ≫ (e (Y, 𝟙_ Cᴹᵒᵖ) m).inv ≫ ξ m ≫ (e (X, 𝟙_ Cᴹᵒᵖ) m).hom ≫
      (ρ_ (X ⊗ m)).hom, fun m => by simp⟩
  have hn : ∀ {m m' : C} (g : m ⟶ m'), Y ◁ g ≫ ζ m' = ζ m ≫ X ◁ g := by
    intro m m' g
    have h₁ : F.obj (X, 𝟙_ Cᴹᵒᵖ) ⊴ₗ g ≫ (e (X, 𝟙_ Cᴹᵒᵖ) m').hom =
      (e (X, 𝟙_ Cᴹᵒᵖ) m).hom ≫ (X ◁ g) ▷ 𝟙_ C := hr (X, 𝟙_ Cᴹᵒᵖ) g
    have h₂ : F.obj (Y, 𝟙_ Cᴹᵒᵖ) ⊴ₗ g ≫ (e (Y, 𝟙_ Cᴹᵒᵖ) m').hom =
      (e (Y, 𝟙_ Cᴹᵒᵖ) m).hom ≫ (Y ◁ g) ▷ 𝟙_ C := hr (Y, 𝟙_ Cᴹᵒᵖ) g
    have h := congrArg (· ≫ (e (X, 𝟙_ Cᴹᵒᵖ) m').hom) (hnat g)
    simp only [Category.assoc] at h
    rw [hζ, h₁, reassoc_of% h₂, reassoc_of% (hζ m)] at h
    simpa using h
  have hs : ∀ c d m : C, (α_ Y (c ⊗ m) d).inv ≫
      ((α_ Y c m).inv ≫ bY c ▷ m ≫ (α_ c Y m).hom ≫ c ◁ ζ m) ▷ d =
        ζ ((c ⊗ m) ⊗ d) ≫ (α_ X (c ⊗ m) d).inv ≫
          ((α_ X c m).inv ≫ bX c ▷ m ≫ (α_ c X m).hom) ▷ d := by
    intro c d m
    have h₁ := braiding_comp_iso e hl ha (mop d) (bX c) m
    have h₂ := braiding_comp_iso e hl ha (mop d) (bY c) m
    have h₃ : F.obj (c, mop d) ⊴ₗ ξ m ≫ F.obj (c, mop d) ⊴ₗ (e (X, 𝟙_ Cᴹᵒᵖ) m).hom ≫
        (e (c, mop d) ((X ⊗ m) ⊗ 𝟙_ C)).hom =
      F.obj (c, mop d) ⊴ₗ (e (Y, 𝟙_ Cᴹᵒᵖ) m).hom ≫ (e (c, mop d) ((Y ⊗ m) ⊗ 𝟙_ C)).hom ≫
        (c ◁ ((ρ_ (Y ⊗ m)).hom ≫ ζ m ≫ (ρ_ (X ⊗ m)).inv)) ▷ d := by
      rw [← MonoidalLeftAction.actionHomRight_comp_assoc, hζ,
        MonoidalLeftAction.actionHomRight_comp_assoc]
      exact congrArg _ (hr (c, mop d) ((ρ_ (Y ⊗ m)).hom ≫ ζ m ≫ (ρ_ (X ⊗ m)).inv))
    have h := congrArg (· ≫ F.obj (c, mop d) ⊴ₗ (e (X, 𝟙_ Cᴹᵒᵖ) m).hom ≫
      (e (c, mop d) ((X ⊗ m) ⊗ 𝟙_ C)).hom) (hlin c (mop d) m)
    simp only [Category.assoc] at h₁ h₂ h
    rw [h₁, h₃, reassoc_of% h₂, ← reassoc_of% (hnat (e (c, mop d) m).hom),
      reassoc_of% (hζ ((c ⊗ m) ⊗ d))] at h
    rw [← cancel_mono ((c ◁ (ρ_ (X ⊗ m)).inv) ▷ d)]
    simpa using (cancel_epi _).1 ((cancel_epi _).1 h)
  have hψ : ∀ c, ζ c = ((ρ_ Y).inv ≫ ζ (𝟙_ C) ≫ (ρ_ X).hom) ▷ c := by
    intro c
    have h := hs (𝟙_ C) c (𝟙_ C)
    rw [hX, hY] at h
    calc ζ c = Y ◁ ((λ_ c).inv ≫ (λ_ (𝟙_ C)).inv ▷ c) ≫
          ζ ((𝟙_ C ⊗ 𝟙_ C) ⊗ c) ≫ X ◁ ((λ_ (𝟙_ C)).hom ▷ c ≫ (λ_ c).hom) := by
            rw [← hn, ← MonoidalCategory.whiskerLeft_comp_assoc]
            simp
      _ = Y ◁ ((λ_ c).inv ≫ (λ_ (𝟙_ C)).inv ▷ c) ≫ (ζ ((𝟙_ C ⊗ 𝟙_ C) ⊗ c) ≫
          (α_ X (𝟙_ C ⊗ 𝟙_ C) c).inv ≫ ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫
            ((ρ_ X).hom ≫ (λ_ X).inv) ▷ 𝟙_ C ≫ (α_ (𝟙_ C) X (𝟙_ C)).hom) ▷ c) ≫
              ((λ_ (X ⊗ 𝟙_ C)).hom ≫ (ρ_ X).hom) ▷ c := by
            simp only [Category.assoc]
            congr 2
            monoidal
      _ = _ := by
            rw [← h]
            monoidal
  refine ⟨(ρ_ Y).inv ≫ ζ (𝟙_ C) ≫ (ρ_ X).hom, fun c => ?_, fun m => ?_⟩
  · have h := hs c (𝟙_ C) (𝟙_ C)
    rw [← hψ]
    calc ζ c ≫ bX c = Y ◁ ((ρ_ c).inv ≫ (ρ_ (c ⊗ 𝟙_ C)).inv) ≫
          ζ ((c ⊗ 𝟙_ C) ⊗ 𝟙_ C) ≫ X ◁ ((ρ_ (c ⊗ 𝟙_ C)).hom ≫ (ρ_ c).hom) ≫ bX c := by
            rw [← reassoc_of% (hn ((ρ_ (c ⊗ 𝟙_ C)).hom ≫ (ρ_ c).hom)),
              ← MonoidalCategory.whiskerLeft_comp_assoc]
            simp
      _ = Y ◁ ((ρ_ c).inv ≫ (ρ_ (c ⊗ 𝟙_ C)).inv) ≫ (ζ ((c ⊗ 𝟙_ C) ⊗ 𝟙_ C) ≫
          (α_ X (c ⊗ 𝟙_ C) (𝟙_ C)).inv ≫ ((α_ X c (𝟙_ C)).inv ≫
            bX c ▷ 𝟙_ C ≫ (α_ c X (𝟙_ C)).hom) ▷ 𝟙_ C) ≫
              (ρ_ (c ⊗ X ⊗ 𝟙_ C)).hom ≫ c ◁ (ρ_ X).hom := by
            simp only [Category.assoc]
            congr 2
            monoidal
      _ = _ := by
            rw [← h]
            monoidal
  · have h : F.map (Prod.mkHom ((ρ_ Y).inv ≫ ζ (𝟙_ C) ≫ (ρ_ X).hom) (𝟙 (𝟙_ Cᴹᵒᵖ))) ⊵ₗ m ≫
        (e (X, 𝟙_ Cᴹᵒᵖ) m).hom =
      (e (Y, 𝟙_ Cᴹᵒᵖ) m).hom ≫ ((((ρ_ Y).inv ≫ ζ (𝟙_ C) ≫ (ρ_ X).hom) ▷ m) ⊗ₘ 𝟙 (𝟙_ C)) :=
      hl (x := (Y, 𝟙_ Cᴹᵒᵖ)) (x' := (X, 𝟙_ Cᴹᵒᵖ)) _ m
    rw [← cancel_mono (e (X, 𝟙_ Cᴹᵒᵖ) m).hom, h, hζ, ← hψ]
    simp

omit hF in
/-- In the situation of `exists_eq_map_actionHomLeft`, a morphism `f : X ⟶ Y` of `C` is determined
by the morphism `F (X, 𝟙) ⊙ₗ 𝟙 ⟶ F (Y, 𝟙) ⊙ₗ 𝟙` that it gives. -/
theorem eq_of_map_actionHomLeft_eq
    (hl : ∀ {x x' : C × Cᴹᵒᵖ} (f : x ⟶ x') (m : C),
      F.map f ⊵ₗ m ≫ (e x' m).hom = (e x m).hom ≫ ((f.1 ▷ m) ⊗ₘ f.2.unmop))
    {X Y : C} {f g : X ⟶ Y}
    (h : F.map (Prod.mkHom f (𝟙 (𝟙_ Cᴹᵒᵖ))) ⊵ₗ 𝟙_ C =
      F.map (Prod.mkHom g (𝟙 (𝟙_ Cᴹᵒᵖ))) ⊵ₗ 𝟙_ C) : f = g := by
  have h₁ : ∀ t : X ⟶ Y, F.map (Prod.mkHom t (𝟙 (𝟙_ Cᴹᵒᵖ))) ⊵ₗ 𝟙_ C ≫
      (e (Y, 𝟙_ Cᴹᵒᵖ) (𝟙_ C)).hom = (e (X, 𝟙_ Cᴹᵒᵖ) (𝟙_ C)).hom ≫ ((t ▷ 𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) :=
    fun t => hl (x := (X, 𝟙_ Cᴹᵒᵖ)) (x' := (Y, 𝟙_ Cᴹᵒᵖ)) _ (𝟙_ C)
  have h₂ := (h₁ f).symm.trans ((congrArg (· ≫ _) h).trans (h₁ g))
  simpa using (cancel_epi _).1 h₂

end Action

section Product

open TensorCat FinTensorCat

universe w

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

/-- The functor from the Drinfeld centre of `C` to the 2-endomorphisms of the bimodule category
`C` from `C ⊠ Cᵐᵒᵖ` to vector spaces that takes `X` to `(X ⊠ 𝟙) ⊙ₗ -` is full. -/
theorem full_centerLift_comp_actCenter (P : Product C C.mop E) :
    (P.centerLift ⋙ P.evaluation.actCenter).Full := by
  have hδ : ∀ (z : DrinfeldCenter C.carrier) (c : C.carrier) (d : C.mop.carrier)
      (m : P.evaluation.carrier),
      Functor.OplaxLeftLinear.δₗ (P.evaluation.actCenter.obj (P.centerLift.obj z)).toFunctor
          (P.functor.obj (c, d)) m =
        (αₗ (P.functor.obj ((DrinfeldCenter.forget C.carrier).obj z, 𝟙_ C.mop.carrier))
          (P.functor.obj (c, d)) m).inv ≫
          (μ P.functor ((DrinfeldCenter.forget C.carrier).obj z, 𝟙_ C.mop.carrier) (c, d) ≫
            P.functor.map (Prod.mkHom (DrinfeldCenter.halfBraiding z c).hom
              ((λ_ d).hom ≫ (ρ_ d).inv)) ≫
            δ P.functor (c, d) ((DrinfeldCenter.forget C.carrier).obj z, 𝟙_ C.mop.carrier)) ⊵ₗ m ≫
          (αₗ (P.functor.obj (c, d))
            (P.functor.obj ((DrinfeldCenter.forget C.carrier).obj z, 𝟙_ C.mop.carrier)) m).hom := by
    intro z c d m
    rw [← P.centerLiftBraiding_β_hom]
    rfl
  refine ⟨fun {y x} ξ => ?_⟩
  let _ : MonoidalLeftAction E.carrier C.carrier := P.evaluation.leftAction
  obtain ⟨ψ, hψ, hξ⟩ := exists_eq_map_actionHomLeft (C := C.carrier) (E := E.carrier)
    (F := P.functor) (hF := P.instMonoidal) P.evaluationIso
    (fun f m => P.evaluationIso_naturality_left f m)
    (fun x _ _ g => P.evaluationIso_naturality_right x g)
    (fun x x' m => P.evaluationIso_associativity x x' m)
    (bX := fun c => (DrinfeldCenter.halfBraiding x c).hom)
    (bY := fun c => (DrinfeldCenter.halfBraiding y c).hom)
    (Center.β_unit_hom x) (Center.β_unit_hom y) (ξ := fun m => ξ.1.app m)
    (fun g => ξ.1.naturality g) (fun c d m => by
      have h := ξ.2.1 (P.functor.obj (c, d)) m
      exact (congrArg (· ≫ _) (hδ y c d m)).symm.trans (h.trans (congrArg (_ ≫ ·) (hδ x c d m))))
  exact ⟨DrinfeldCenter.homMk ψ hψ,
    BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => (hξ m).symm))⟩

/-- A morphism of the Drinfeld centre of `C` is determined by its action on the bimodule category
`C` from `C ⊠ Cᵐᵒᵖ` to vector spaces. -/
theorem faithful_centerLift_comp_actCenter (P : Product C C.mop E) :
    (P.centerLift ⋙ P.evaluation.actCenter).Faithful := by
  refine ⟨fun {x y} f g h => DrinfeldCenter.hom_ext ?_⟩
  let _ : MonoidalLeftAction E.carrier C.carrier := P.evaluation.leftAction
  exact eq_of_map_actionHomLeft_eq (C := C.carrier) (E := E.carrier) (F := P.functor)
    P.evaluationIso (fun f m => P.evaluationIso_naturality_left f m)
    (congrArg (fun t => t.1.app (𝟙_ C.carrier)) h)

end Product

end FurtherNotions.EvaluationCenter
