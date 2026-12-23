/-
Images and products of split monads and of linear squares.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Descent
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Images and products of split monads

Pseudofunctors carry split monads with sections and linear squares over monad squares to the
same, and so do products; every object carries the trivial split monad.

* `HigherFusion.Reduction.Codescent.map`, `HigherFusion.Reduction.IsLinearSquare.map`: images.
* `HigherFusion.Reduction.Codescent.prod`, `HigherFusion.Reduction.IsLinearSquare.prod`: products.
* `HigherFusion.Reduction.Codescent.trivial`: the trivial monad.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {E : Type u₁} [Bicategory.{w₁, v₁} E]
  {a c a' c' : D} {p : a ⟶ a} {μ : p ≫ p ⟶ p} {η : 𝟙 a ⟶ p} {l : a ⟶ c}

namespace Codescent

/-- The image of a split monad. -/
def map (S : Codescent μ η l) (T : D ⥤ᵖ E) :
    Codescent (mapMul T μ) ((T.mapId a).inv ≫ T.map₂ η) (T.map l) where
  r := T.map S.r
  ε := (T.mapComp S.r l).inv ≫ T.map₂ S.ε ≫ (T.mapId c).hom
  s := (T.mapId c).inv ≫ T.map₂ S.s ≫ (T.mapComp S.r l).hom
  ψ := (T.mapComp l S.r).symm ≪≫ T.map₂Iso S.ψ
  s_ε := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← T.map₂_comp_assoc, S.s_ε]
    simp
  one_ψ := by
    have h := congrArg T.map₂ S.one_ψ
    simp [T.map₂_whisker_left, T.map₂_whisker_right, T.map₂_associator, T.map₂_left_unitor,
      T.map₂_right_unitor] at h ⊢
    simp [h]
  mul_ψ := by
    have h := congrArg T.map₂ S.mul_ψ
    simp [mapMul, T.map₂_whisker_left, T.map₂_whisker_right, T.map₂_associator,
      T.map₂_left_unitor, map₂_associator_inv'] at h ⊢
    rw [← cancel_epi ((T.map l ≫ T.map S.r) ◁ (T.mapComp l S.r).hom),
      ← cancel_epi ((T.mapComp l S.r).hom ▷ T.map (l ≫ S.r))]
    simp only [comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
    rw [h]
    conv_rhs => rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc]
    simp

/-- The action of an image is the image of the action. -/
theorem map_act (S : Codescent μ η l) (T : D ⥤ᵖ E) :
    (S.map T).act = (T.mapComp p l).inv ≫ T.map₂ S.act := by
  simp [act, map, T.map₂_whisker_left, T.map₂_whisker_right,
    T.map₂_associator, T.map₂_right_unitor]

/-- The trivial monad on an object, split through the object. -/
def trivial (x : D) : Codescent (λ_ (𝟙 x)).hom (𝟙 (𝟙 x)) (𝟙 x) where
  r := 𝟙 x
  ε := (λ_ (𝟙 x)).hom
  s := (λ_ (𝟙 x)).inv
  ψ := λ_ (𝟙 x)
  s_ε := Iso.inv_hom_id _
  one_ψ := by bicategory
  mul_ψ := by bicategory

/-- The product of two split monads. -/
def prod {b d : E} {q : b ⟶ b} {ν : q ≫ q ⟶ q} {θ : 𝟙 b ⟶ q} {m : b ⟶ d} (S : Codescent μ η l)
    (S' : Codescent ν θ m) :
    Codescent (D := D × E) (a := (a, b)) (c := (c, d)) (p := p ×ₘ q) (μ ×ₘ ν) (η ×ₘ θ)
      (l ×ₘ m) where
  r := S.r ×ₘ S'.r
  ε := S.ε ×ₘ S'.ε
  s := S.s ×ₘ S'.s
  ψ := Iso.prod S.ψ S'.ψ
  s_ε := Prod.ext S.s_ε S'.s_ε
  one_ψ := Prod.ext S.one_ψ S'.one_ψ
  mul_ψ := Prod.ext S.mul_ψ S'.mul_ψ

/-- The action of a product is the product of the actions. -/
theorem prod_act {b d : E} {q : b ⟶ b} {ν : q ≫ q ⟶ q} {θ : 𝟙 b ⟶ q} {m : b ⟶ d}
    (S : Codescent μ η l) (S' : Codescent ν θ m) : (S.prod S').act = S.act ×ₘ S'.act :=
  rfl

end Codescent

variable {p' : a' ⟶ a'} {l' : a' ⟶ c'} {act : p ≫ l ⟶ l} {act' : p' ≫ l' ⟶ l'} {u : a ⟶ a'}
  {v : c ⟶ c'} {π : p ≫ u ≅ u ≫ p'} {σ : l ≫ v ≅ u ≫ l'}

/-- The image of a linear square is linear. -/
theorem IsLinearSquare.map (h : IsLinearSquare act act' π σ) (T : D ⥤ᵖ E) :
    IsLinearSquare ((T.mapComp p l).inv ≫ T.map₂ act) ((T.mapComp p' l').inv ≫ T.map₂ act')
      (T.mapSquare π) (T.mapSquare σ) :=
  (T.mapSquare_sqVPaste π σ).comp (T.mapSquare_legsComm h)

/-- A product of linear squares is linear. -/
theorem IsLinearSquare.prod {b d b' d' : E} {q : b ⟶ b} {q' : b' ⟶ b'} {m : b ⟶ d} {m' : b' ⟶ d'}
    {α : q ≫ m ⟶ m} {α' : q' ≫ m' ⟶ m'} {s : b ⟶ b'} {t : d ⟶ d'} {ρ : q ≫ s ≅ s ≫ q'}
    {τ : m ≫ t ≅ s ≫ m'} (h : IsLinearSquare act act' π σ) (h' : IsLinearSquare α α' ρ τ) :
    IsLinearSquare (D := D × E) (a := (a, b)) (c := (c, d)) (a' := (a', b')) (c' := (c', d'))
      (p := p ×ₘ q) (p' := p' ×ₘ q') (act ×ₘ α) (act' ×ₘ α') (u := u ×ₘ s) (v := v ×ₘ t) (Iso.prod π ρ) (Iso.prod σ τ) :=
  Prod.ext h h'

/-- Squares between trivial monads are linear. -/
theorem linear_trivial {x y : D} (f : x ⟶ y) :
    IsLinearSquare (Codescent.trivial x).act (Codescent.trivial y).act (idNat f).symm (idNat f).symm := by
  simp only [IsLinearSquare, LegsComm, sqVPaste, idNat, Codescent.act, Codescent.trivial, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end HigherFusion.Reduction
