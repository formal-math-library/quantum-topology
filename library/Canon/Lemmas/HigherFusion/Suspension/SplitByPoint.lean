import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bimod.PointAction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.CompletionSplits
import Canon.Lemmas.HigherFusion.Suspension.CompletionEssSurj
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# An algebra split by an idempotent point with scalar corner

Let `e` be an idempotent point of an algebra `A` such that multiplying by `e` from both sides is
a morphism `c : A ⟶ 𝟙` followed by `e`, with `c e = 1`, and such that the unit is a product
through `e`: some `d : 𝟙 ⟶ A ⊗ A` multiplies to the unit with `e` inserted. When idempotents
split, the image `A e` and the image `e A` are dual objects and `A` is their product as an
algebra, so in the delooping the monad `A` splits, and the counit has a section.

## Main results

* `HigherFusion.exists_splitting_of_point`: the two objects, their duality and the isomorphism.
* `HigherFusion.exists_monadSplitting_of_point`: the splitting in the delooping.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The product of two morphisms into an algebra. -/
def pairProd {X Y : C} (f : X ⟶ A) (g : Y ⟶ A) : X ⊗ Y ⟶ A := (f ⊗ₘ g) ≫ μ

/-- Products may be precomposed factor by factor. -/
theorem comp_pairProd {X X' Y Y' : C} (u : X' ⟶ X) (v : Y' ⟶ Y) (f : X ⟶ A) (g : Y ⟶ A) :
    (u ⊗ₘ v) ≫ pairProd f g = pairProd (u ≫ f) (v ≫ g) :=
  tensorHom_comp_tensorHom_assoc _ _ _ _ _

/-- Products are associative. -/
theorem pairProd_assoc {X Y Z : C} (f : X ⟶ A) (g : Y ⟶ A) (h : Z ⟶ A) :
    pairProd (pairProd f g) h = (α_ X Y Z).hom ≫ pairProd f (pairProd g h) := by
  have hl : pairProd (pairProd f g) h = ((f ⊗ₘ g) ⊗ₘ h) ≫ μ ▷ A ≫ μ := by
    rw [pairProd, pairProd, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hr : pairProd f (pairProd g h) = (f ⊗ₘ (g ⊗ₘ h)) ≫ A ◁ μ ≫ μ := by
    rw [pairProd, pairProd, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [hl, hr, MonObj.mul_assoc, associator_naturality_assoc]

/-- The unit is neutral from the left. -/
theorem pairProd_one_left {X : C} (f : X ⟶ A) : pairProd η[A] f = (λ_ X).hom ≫ f := by
  rw [pairProd, tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]

/-- The unit is neutral from the right. -/
theorem pairProd_one_right {X : C} (f : X ⟶ A) : pairProd f η[A] = (ρ_ X).hom ≫ f := by
  rw [pairProd, MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality]

/-- Multiplying by a point from the left. -/
theorem comp_leftPoint_eq {X : C} (f : X ⟶ A) (e : 𝟙_ C ⟶ A) :
    f ≫ Bimod.leftPoint μ e = (λ_ X).inv ≫ pairProd e f := by
  rw [Bimod.leftPoint, leftUnitor_inv_naturality_assoc, pairProd, tensorHom_def', Category.assoc]

/-- Multiplying by a point from the right. -/
theorem comp_rightPoint_eq {X : C} (f : X ⟶ A) (e : 𝟙_ C ⟶ A) :
    f ≫ Bimod.rightPoint μ e = (ρ_ X).inv ≫ pairProd f e := by
  rw [Bimod.rightPoint, rightUnitor_inv_naturality_assoc, pairProd,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- An idempotent point with scalar corner, through which the unit is a product, splits the
algebra into two dual objects. -/
theorem exists_splitting_of_point [IsIdempotentComplete C] (e : 𝟙_ C ⟶ A) (c : A ⟶ 𝟙_ C)
    (he : (λ_ (𝟙_ C)).inv ≫ pairProd e e = e)
    (hcorner : Bimod.leftPoint μ e ≫ Bimod.rightPoint μ e = c ≫ e) (hc : e ≫ c = 𝟙 _)
    (d : 𝟙_ C ⟶ A ⊗ A) (hd : d ≫ pairProd (Bimod.rightPoint μ e) (Bimod.leftPoint μ e) = η[A]) :
    ∃ (l r : C) (u : 𝟙_ C ⟶ l ⊗ r) (ε : r ⊗ l ⟶ 𝟙_ C) (s : 𝟙_ C ⟶ r ⊗ l) (ψ : l ⊗ r ≅ A),
      u ▷ l ≫ (α_ l r l).hom ≫ l ◁ ε ≫ (ρ_ l).hom = (λ_ l).hom ∧
      r ◁ u ≫ (α_ r l r).inv ≫ ε ▷ r ≫ (λ_ r).hom = (ρ_ r).hom ∧
      s ≫ ε = 𝟙 _ ∧
      (α_ l r (l ⊗ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (ε ▷ r) ≫ l ◁ (λ_ r).hom ≫ ψ.hom =
        ψ.hom ▷ (l ⊗ r) ≫ A ◁ ψ.hom ≫ μ := by
  have hR : Bimod.rightPoint μ e ≫ Bimod.rightPoint μ e = Bimod.rightPoint μ e := by
    rw [Bimod.rightPoint_comp_rightPoint (by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]) e e]
    exact congrArg (Bimod.rightPoint μ) he
  have hL : Bimod.leftPoint μ e ≫ Bimod.leftPoint μ e = Bimod.leftPoint μ e := by
    rw [Bimod.leftPoint_comp_leftPoint (MonObj.mul_assoc A) e e]
    exact congrArg (Bimod.leftPoint μ) he
  obtain ⟨l, ιl, πl, hιπl, hπιl⟩ := IsIdempotentComplete.idempotents_split A _ hR
  obtain ⟨r, ιr, πr, hιπr, hπιr⟩ := IsIdempotentComplete.idempotents_split A _ hL
  have hιl : ιl ≫ Bimod.rightPoint μ e = ιl := by rw [← hπιl, reassoc_of% hιπl]
  have hιr : ιr ≫ Bimod.leftPoint μ e = ιr := by rw [← hπιr, reassoc_of% hιπr]
  have hle : pairProd ιl e = (ρ_ l).hom ≫ ιl := by
    conv_rhs => rw [← hιl, comp_rightPoint_eq, Iso.hom_inv_id_assoc]
  have her : pairProd e ιr = (λ_ r).hom ≫ ιr := by
    conv_rhs => rw [← hιr, comp_leftPoint_eq, Iso.hom_inv_id_assoc]
  let ε : r ⊗ l ⟶ 𝟙_ C := pairProd ιr ιl ≫ c
  have hε : ε ≫ e = pairProd ιr ιl := by
    simp only [ε, Category.assoc]
    rw [← hcorner, ← Category.assoc]
    have h₁ : pairProd ιr ιl ≫ Bimod.leftPoint μ e = pairProd ιr ιl := by
      have h' : pairProd e (pairProd ιr ιl) =
          (α_ (𝟙_ C) r l).inv ≫ ((λ_ r).hom ⊗ₘ 𝟙 l) ≫ pairProd ιr ιl := by
        rw [comp_pairProd, Category.id_comp, ← her, pairProd_assoc, Iso.inv_hom_id_assoc]
      rw [comp_leftPoint_eq, h', ← Category.assoc, ← Category.assoc,
        show ((λ_ (r ⊗ l)).inv ≫ (α_ (𝟙_ C) r l).inv) ≫ ((λ_ r).hom ⊗ₘ 𝟙 l) = 𝟙 _ by monoidal,
        Category.id_comp]
    have h₂ : pairProd ιr ιl ≫ Bimod.rightPoint μ e = pairProd ιr ιl := by
      rw [comp_rightPoint_eq, pairProd_assoc, hle, ← Category.assoc,
        show (ρ_ (r ⊗ l)).inv ≫ (α_ r l (𝟙_ C)).hom = 𝟙 r ⊗ₘ (ρ_ l).inv by monoidal,
        comp_pairProd, Category.id_comp, Iso.inv_hom_id_assoc]
    rw [h₁, h₂]
  let u : 𝟙_ C ⟶ l ⊗ r := d ≫ (πl ⊗ₘ πr)
  have hu : u ≫ pairProd ιl ιr = η[A] := by
    simp only [u, Category.assoc, comp_pairProd, hπιl, hπιr, hd]
  let ψ : l ⊗ r ⟶ A := pairProd ιl ιr
  have hεr : ε ▷ r ≫ (λ_ r).hom ≫ ιr = pairProd (pairProd ιr ιl) ιr := by
    rw [← her, ← tensorHom_id, comp_pairProd, hε, Category.id_comp]
  have hεl : l ◁ ε ≫ (ρ_ l).hom ≫ ιl = pairProd ιl (pairProd ιr ιl) := by
    rw [← hle, ← id_tensorHom, comp_pairProd, hε, Category.id_comp]
  have : IsSplitMono ιl := IsSplitMono.mk' ⟨πl, hιπl⟩
  have : IsSplitMono ιr := IsSplitMono.mk' ⟨πr, hιπr⟩
  have hleft : u ▷ l ≫ (α_ l r l).hom ≫ l ◁ ε ≫ (ρ_ l).hom = (λ_ l).hom := by
    rw [← cancel_mono ιl]
    simp only [Category.assoc, hεl]
    rw [← pairProd_assoc, ← tensorHom_id, comp_pairProd, hu, Category.id_comp, pairProd_one_left]
  have hright : r ◁ u ≫ (α_ r l r).inv ≫ ε ▷ r ≫ (λ_ r).hom = (ρ_ r).hom := by
    rw [← cancel_mono ιr]
    simp only [Category.assoc, hεr]
    rw [pairProd_assoc, Iso.inv_hom_id_assoc, ← id_tensorHom, comp_pairProd, hu,
      Category.id_comp, pairProd_one_right]
  let X : A ⊗ l ⟶ l := pairProd (𝟙 A) ιl ≫ πl
  have hX : X ≫ ιl = pairProd (𝟙 A) ιl := by
    simp only [X, Category.assoc, hπιl]
    rw [comp_rightPoint_eq, pairProd_assoc, hle, ← Category.assoc,
      show (ρ_ (A ⊗ l)).inv ≫ (α_ A l (𝟙_ C)).hom = 𝟙 A ⊗ₘ (ρ_ l).inv by monoidal,
      comp_pairProd, Category.id_comp, Iso.inv_hom_id_assoc]
  let ψ' : A ⟶ l ⊗ r := (ρ_ A).inv ≫ A ◁ u ≫ (α_ A l r).inv ≫ X ▷ r
  have hψψ : ψ' ≫ ψ = 𝟙 A := by
    simp only [ψ', ψ, Category.assoc]
    rw [← tensorHom_id X r, comp_pairProd, hX, Category.id_comp, pairProd_assoc,
      Iso.inv_hom_id_assoc, ← id_tensorHom, comp_pairProd, hu, Category.id_comp,
      pairProd_one_right, Iso.inv_hom_id_assoc]
  have hψX : ψ ▷ l ≫ X = (α_ l r l).hom ≫ l ◁ ε ≫ (ρ_ l).hom := by
    rw [← cancel_mono ιl]
    simp only [Category.assoc, hX, hεl]
    rw [← tensorHom_id, comp_pairProd, Category.id_comp, Category.comp_id, pairProd_assoc]
  have hψψ' : ψ ≫ ψ' = 𝟙 (l ⊗ r) := by
    simp only [ψ', rightUnitor_inv_naturality_assoc]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, hψX]
    calc _ = l ◁ ((ρ_ r).inv ≫ (r ◁ u ≫ (α_ r l r).inv ≫ ε ▷ r ≫ (λ_ r).hom)) := by monoidal
      _ = _ := by rw [hright, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  refine ⟨l, r, u, ε, (λ_ (𝟙_ C)).inv ≫ ((e ≫ πr) ⊗ₘ (e ≫ πl)), ⟨ψ, ψ', hψψ', hψψ⟩, hleft,
    hright, ?_, ?_⟩
  · have heL : e ≫ Bimod.leftPoint μ e = e := by rw [comp_leftPoint_eq, he]
    have heR : e ≫ Bimod.rightPoint μ e = e := by rw [comp_rightPoint_eq, ← unitors_inv_equal, he]
    simp only [ε, Category.assoc]
    rw [← Category.assoc (_ ⊗ₘ _), comp_pairProd, Category.assoc, Category.assoc, hπιr, hπιl,
      heL, heR, reassoc_of% he, hc]
  · change _ = ψ ▷ (l ⊗ r) ≫ A ◁ ψ ≫ μ
    rw [← MonoidalCategory.tensorHom_def_assoc]
    change _ = pairProd ψ ψ
    simp only [ψ, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [← id_tensorHom, comp_pairProd, Category.id_comp]
    simp only [Category.assoc, hεr]
    rw [pairProd_assoc ιr ιl ιr, Iso.inv_hom_id_assoc, ← pairProd_assoc ιl ιr (pairProd ιl ιr)]

/-- The algebra of a separable monad in a delooping. -/
@[reducible]
def monadAlgebra (P : Bicategory.SeparableMonad (MonoidalSingleObj C)) : @MonObj C _ _ (P.p : C) :=
  @MonObj.mk C _ _ (P.p : C) (Bicategory.monadUnit P.p) (Bicategory.monadMul P.p)
    P.monObj.one_mul P.monObj.mul_one P.monObj.mul_assoc

/-- In the delooping of an idempotent complete monoidal category a monad with an idempotent point
of scalar corner through which the unit is a product splits, and the counit has a section. -/
theorem exists_monadSplitting_of_point [IsIdempotentComplete C]
    (P : Bicategory.SeparableMonad (MonoidalSingleObj C)) :
    letI := monadAlgebra P
    ∀ (e : 𝟙_ C ⟶ (P.p : C)) (c : (P.p : C) ⟶ 𝟙_ C),
      (λ_ (𝟙_ C)).inv ≫ pairProd e e = e →
      Bimod.leftPoint μ e ≫ Bimod.rightPoint μ e = c ≫ e → e ≫ c = 𝟙 _ →
      ∀ d : 𝟙_ C ⟶ (P.p : C) ⊗ (P.p : C),
      d ≫ pairProd (Bimod.rightPoint μ e) (Bimod.leftPoint μ e) = η[(P.p : C)] →
      ∃ (b : MonoidalSingleObj C) (l : P.obj ⟶ b) (r : b ⟶ P.obj)
        (S : Bicategory.MonadSplitting P.p l r), IsSplitEpi S.adj.counit := by
  let _ := monadAlgebra P
  intro e c he hcorner hc d hd
  obtain ⟨l, r, u, ε, s, ψ, hl, hr, hs, hψ⟩ := exists_splitting_of_point e c he hcorner hc d hd
  let adj := adjunctionOfTriangles (B := MonoidalSingleObj C) (a := P.obj) (b := P.obj)
    (l := l) (r := r) u ε hl hr
  have hmul : @Bicategory.monadMul (MonoidalSingleObj C) _ P.obj P.p P.monObj = μ[(P.p : C)] := rfl
  have h : SplitsThrough (B := MonoidalSingleObj C) P.p
      (@Bicategory.monadMul (MonoidalSingleObj C) _ P.obj P.p P.monObj) P.obj := by
    refine ⟨l, r, adj, ⟨s, hs⟩, ψ, ?_⟩
    rw [hmul]
    exact ((congrArg (· ≫ ψ.hom) (rfl : Bicategory.adjunctionMul adj =
      (α_ l r (l ⊗ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (ε ▷ r) ≫ l ◁ (λ_ r).hom)).trans
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans rfl)).trans hψ
  obtain ⟨l', r', S, hS⟩ :=
    @exists_monadSplitting_of_splitsThrough (MonoidalSingleObj C) _ P.obj P.obj P.p P.monObj h
  exact ⟨_, l', r', S, hS⟩

end HigherFusion
