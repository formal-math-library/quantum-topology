/-
Restriction of natural transformations along a functor.
-/
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Bijective restriction of natural transformations

Restriction along a functor is bijective on the natural transformations between two given functors
when these invert a zigzag that leads back to the image, and, for a functor into a product, when it
is so in each variable and along the diagonal.

## Main results

* `FurtherProofs.CatC.bijective_whiskerLeft_of_zigzag`: zigzags.
* `FurtherProofs.CatC.bijective_whiskerLeft_prod'`: products.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Prod

namespace FurtherProofs.CatC

variable {X Y Z E : Type*} [Category* X] [Category* Y] [Category* Z] [Category* E]

/-- A functor that inverts all morphisms of a category with an initial object is constant. -/
theorem nonempty_iso_const {F : X ⥤ E} (h : ∀ {a b : X} (f : a ⟶ b), IsIso (F.map f)) {o : X}
    (ho : IsInitial o) : Nonempty (F ≅ (Functor.const X).obj (F.obj o)) := by
  let α : (Functor.const X).obj (F.obj o) ⟶ F :=
    { app := fun a => F.map (ho.to a)
      naturality := fun _ _ f => by simp [← Functor.map_comp] }
  have := (NatTrans.isIso_iff_isIso_app α).2 fun a => h _
  exact ⟨(asIso α).symm⟩

/-- Bijectivity of restriction is invariant under isomorphisms of functors. -/
theorem bijective_whiskerLeft_of_iso {Q : X ⥤ Y} {G G' H H' : Y ⥤ E} (e : G ≅ H) (e' : G' ≅ H')
    (h : Function.Bijective (Functor.whiskerLeft Q : (G ⟶ G') → _)) :
    Function.Bijective (Functor.whiskerLeft Q : (H ⟶ H') → _) := by
  convert (Iso.homCongr (Functor.isoWhiskerLeft Q e) (Functor.isoWhiskerLeft Q e')).bijective.comp
    (h.comp (Iso.homCongr e e').symm.bijective)
  ext
  simp

/-- Restriction along `Q` is bijective on transformations between functors that invert a zigzag
from the identity to an endofunctor that factors through `Q`. -/
theorem bijective_whiskerLeft_of_zigzag {Q : X ⥤ Y} {σ : Y ⥤ X} {ω : Y ⥤ Y} (α : ω ⟶ 𝟭 Y)
    (β : ω ⟶ σ ⋙ Q) (γ : Q ⋙ σ ⟶ 𝟭 X)
    (h : ∀ x, β.app (Q.obj x) ≫ Q.map (γ.app x) = α.app (Q.obj x)) {G G' : Y ⥤ E}
    (hα : ∀ y, IsIso (G.map (α.app y))) (hβ : ∀ y, IsIso (G'.map (β.app y))) :
    Function.Bijective (Functor.whiskerLeft Q : (G ⟶ G') → _) := by
  refine ⟨fun θ θ' hθ => ?_, fun η => ?_⟩
  · ext y
    have h₁ : θ.app (ω.obj y) = θ'.app (ω.obj y) := by
      rw [← cancel_mono (G'.map (β.app y)), ← θ.naturality, ← θ'.naturality]
      exact congrArg (G.map (β.app y) ≫ ·) (NatTrans.congr_app hθ (σ.obj y))
    have h₂ := θ.naturality (α.app y)
    rw [h₁, ← θ'.naturality] at h₂
    exact (cancel_epi _).1 h₂
  · have : IsIso (Functor.whiskerRight α G) := (NatTrans.isIso_iff_isIso_app _).2 hα
    have : IsIso (Functor.whiskerRight β G') := (NatTrans.isIso_iff_isIso_app _).2 hβ
    let θ : G ⟶ G' := inv (Functor.whiskerRight α G) ≫ Functor.whiskerRight β G ≫
      Functor.whiskerLeft σ η ≫ inv (Functor.whiskerRight β G') ≫ Functor.whiskerRight α G'
    refine ⟨θ, NatTrans.ext (funext fun x => ?_)⟩
    have hG := congrArg G.map (h x)
    have hG' := congrArg G'.map (h x)
    have hη : G.map (Q.map (γ.app x)) ≫ η.app x =
        η.app (σ.obj (Q.obj x)) ≫ G'.map (Q.map (γ.app x)) := η.naturality (γ.app x)
    rw [Functor.map_comp] at hG hG'
    simp only [θ, Functor.whiskerLeft_app, NatTrans.comp_app, NatIso.isIso_inv_app,
      Functor.whiskerRight_app, IsIso.inv_comp_eq]
    rw [← hG, ← hG', IsIso.inv_hom_id_assoc, Category.assoc, hη]

/-- Restriction along a functor of the second variable is bijective when it is so for each value of
the first. -/
theorem bijective_whiskerLeft_prod_right {u : X ⥤ Y} {G G' : Z × Y ⥤ E}
    (h : ∀ z z', Function.Bijective
      (Functor.whiskerLeft u : (Prod.sectR z Y ⋙ G ⟶ Prod.sectR z' Y ⋙ G') → _)) :
    Function.Bijective (Functor.whiskerLeft ((𝟭 Z).prod u) : (G ⟶ G') → _) := by
  refine ⟨fun θ θ' hθ => ?_, fun η => ?_⟩
  · ext ⟨z, y⟩
    refine NatTrans.congr_app ((h z z).1 (a₁ := Functor.whiskerLeft (Prod.sectR z Y) θ)
      (a₂ := Functor.whiskerLeft (Prod.sectR z Y) θ') ?_) y
    exact congrArg (Functor.whiskerLeft (Prod.sectR z X)) hθ
  · choose θ hθ using fun z => (h z z).2 (Functor.whiskerLeft (Prod.sectR z X) η)
    let t (p : Z × Y) : G.obj p ⟶ G'.obj p := (θ p.1).app p.2
    have ht (z : Z) (x : X) : t (z, u.obj x) = η.app (z, x) := NatTrans.congr_app (hθ z) x
    have h₁ (z : Z) {y y' : Y} (f : y ⟶ y') :
        G.map (𝟙 z ×ₘ f) ≫ t (z, y') = t (z, y) ≫ G'.map (𝟙 z ×ₘ f) := (θ z).naturality f
    have h₂ {z z' : Z} (g : z ⟶ z') (y : Y) :
        G.map (g ×ₘ 𝟙 y) ≫ t (z', y) = t (z, y) ≫ G'.map (g ×ₘ 𝟙 y) := by
      let g' : Prod.sectR z Y ⟶ Prod.sectR z' Y :=
        { app := fun y => g ×ₘ 𝟙 y
          naturality := fun _ _ _ => Prod.hom_ext
            ((Category.id_comp g).trans (Category.comp_id g).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm) }
      refine NatTrans.congr_app ((h z z').1 (a₁ := Functor.whiskerRight g' G ≫ θ z')
        (a₂ := θ z ≫ Functor.whiskerRight g' G') (NatTrans.ext (funext fun x => ?_))) y
      change G.map (g ×ₘ 𝟙 (u.obj x)) ≫ t (z', u.obj x) =
        t (z, u.obj x) ≫ G'.map (g ×ₘ 𝟙 (u.obj x))
      rw [ht, ht]
      simpa using η.naturality (X := (z, x)) (Y := (z', x)) (g ×ₘ 𝟙 x)
    refine ⟨{ app := t, naturality := fun p p' f => ?_ }, NatTrans.ext (funext fun p => ht _ _)⟩
    rw [Prod.fac f, G.map_comp, G'.map_comp, Category.assoc, h₂, reassoc_of% h₁]

/-- Restriction along a functor of the first variable is bijective when it is so for each value of
the second. -/
theorem bijective_whiskerLeft_prod_left {u : X ⥤ Y} {G G' : Y × Z ⥤ E}
    (h : ∀ z z', Function.Bijective
      (Functor.whiskerLeft u : (Prod.sectL Y z ⋙ G ⟶ Prod.sectL Y z' ⋙ G') → _)) :
    Function.Bijective (Functor.whiskerLeft (u.prod (𝟭 Z)) : (G ⟶ G') → _) := by
  have h₁ := (Prod.braiding Y Z).congrLeft.fullyFaithfulFunctor.map_bijective G G'
  have h₂ := (Prod.braiding Z X).congrLeft.fullyFaithfulFunctor.map_bijective
    ((𝟭 Z).prod u ⋙ (Prod.braiding Z Y).functor ⋙ G)
    ((𝟭 Z).prod u ⋙ (Prod.braiding Z Y).functor ⋙ G')
  exact h₂.comp ((bijective_whiskerLeft_prod_right h).comp h₁)

/-- Restriction along a functor into a product is bijective when it is so in each variable and
along the diagonal. -/
theorem bijective_whiskerLeft_prod' {u : X ⥤ Y} {v : X ⥤ Z} {G G' : Y × Z ⥤ E}
    (hu : ∀ z z', Function.Bijective
      (Functor.whiskerLeft u : (Prod.sectL Y z ⋙ G ⟶ Prod.sectL Y z' ⋙ G') → _))
    (hv : ∀ y y', Function.Bijective
      (Functor.whiskerLeft v : (Prod.sectR y Z ⋙ G ⟶ Prod.sectR y' Z ⋙ G') → _))
    (h : Function.Bijective
      (Functor.whiskerLeft (Functor.diag X) : (u.prod v ⋙ G ⟶ u.prod v ⋙ G') → _)) :
    Function.Bijective (Functor.whiskerLeft (u.prod' v) : (G ⟶ G') → _) := by
  let e (x : X) : Prod.sectR (u.obj x) Z ≅ Prod.sectR x Z ⋙ u.prod (𝟭 Z) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans
      ((congrArg (· ×ₘ f) (u.map_id x).symm).trans (Category.id_comp _).symm)
  exact h.comp ((bijective_whiskerLeft_prod_right (G := u.prod (𝟭 Z) ⋙ G)
    (G' := u.prod (𝟭 Z) ⋙ G') fun x x' => bijective_whiskerLeft_of_iso
      (Functor.isoWhiskerRight (e x) G) (Functor.isoWhiskerRight (e x') G')
      (hv (u.obj x) (u.obj x'))).comp (bijective_whiskerLeft_prod_left hu))

end FurtherProofs.CatC
