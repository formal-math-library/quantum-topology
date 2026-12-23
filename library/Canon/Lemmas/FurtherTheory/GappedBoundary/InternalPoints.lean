import Canon.CategoryTheory.Monoidal.Fusion.InternalHom
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Points of the internal endomorphism algebra

For a 1-morphism `f` of a bicategory with an internal endomorphism algebra `EndR(f)` the points of
the algebra, the 2-morphisms from the identity to it, are the endomorphisms of `f`: a product of
points acts on `f` as the second point followed by the first.

* `FurtherTheory.exists_points_rightInternalEnd`: a category that maps onto the endomorphisms of
  `f`, tensor products to composites, maps onto the points, tensor products to products.
-/

universe w v u v' u'

open CategoryTheory

namespace FurtherTheory

variable {K : Type u} [Bicategory.{w, v} K] {a b : K} {f : a ⟶ b}

section Action

open Bicategory

/-- The product of two points of an algebra that acts on `f` acts as the second point followed by
the first. -/
theorem point_mul_whiskerRight {R : a ⟶ a} {ev : R ≫ f ⟶ f} {m : R ≫ R ⟶ R}
    (hm : m ▷ f ≫ ev = (α_ R R f).hom ≫ R ◁ ev ≫ ev) {s t : 𝟙 a ⟶ R} {p q : f ⟶ f}
    (hs : s ▷ f ≫ ev = (λ_ f).hom ≫ p) (ht : t ▷ f ≫ ev = (λ_ f).hom ≫ q) :
    ((λ_ (𝟙 a)).inv ≫ (s ▷ 𝟙 a ≫ R ◁ t) ≫ m) ▷ f ≫ ev = (λ_ f).hom ≫ q ≫ p := by
  calc _ = 𝟙 _ ⊗≫ s ▷ (𝟙 a ≫ f) ⊗≫ R ◁ (t ▷ f ≫ ev) ⊗≫ ev := by
        simp only [comp_whiskerRight, Category.assoc, hm]
        bicategory
    _ = 𝟙 _ ⊗≫ s ▷ (𝟙 a ≫ f) ⊗≫ R ◁ q ⊗≫ ev := by rw [ht]; bicategory
    _ = 𝟙 _ ⊗≫ (s ▷ f ≫ R ◁ q) ⊗≫ ev := by bicategory
    _ = 𝟙 _ ⊗≫ q ⊗≫ (s ▷ f ≫ ev) := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hs]; bicategory

end Action

open MonoidalCategory MonObj

open Bicategory (rightInternalEnd postcomp whiskerRight)

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B]

/-- A map onto the endomorphisms of `f` that sends tensor products to composites, the first factor
composed last, gives one onto the points of the internal endomorphism algebra of `f` that sends
the unit to the unit and tensor products to products. -/
theorem exists_points_rightInternalEnd [(postcomp a f).IsLeftAdjoint]
    (h : ∃ ψ : B → (f ⟶ f), Function.Surjective ψ ∧ (∀ x y, ψ x = ψ y ↔ Nonempty (x ≅ y)) ∧
      ψ (𝟙_ B) = 𝟙 f ∧ ∀ x y, ψ (x ⊗ y) = ψ y ≫ ψ x) :
    ∃ T : B → (𝟙_ (a ⟶ a) ⟶ (rightInternalEnd f).X),
      Function.Surjective T ∧ (∀ x y, T x = T y ↔ Nonempty (x ≅ y)) ∧
        T (𝟙_ B) = η[(rightInternalEnd f).X] ∧
        ∀ x y, T (x ⊗ y) = (λ_ (𝟙_ (a ⟶ a))).inv ≫ (T x ⊗ₘ T y) ≫ μ[(rightInternalEnd f).X] := by
  obtain ⟨ψ, hs, hi, h₁, hm⟩ := h
  let adj := Adjunction.ofIsLeftAdjoint (postcomp a f)
  have act {c : a ⟶ a} (φ : c ≫ f ⟶ f) :
      whiskerRight (adj.homEquiv c f φ) f ≫ rightInternalEnd.ev f = φ :=
    (adj.homEquiv_counit (g := adj.homEquiv c f φ)).symm.trans
      ((adj.homEquiv c f).symm_apply_apply φ)
  have key (p : f ⟶ f) : ∃! g : 𝟙 a ⟶ (rightInternalEnd f).X,
      whiskerRight g f ≫ rightInternalEnd.ev f = (Bicategory.leftUnitor f).hom ≫ p :=
    ⟨adj.homEquiv (𝟙 a) f _, act _, fun g hg =>
      (adj.eq_homEquiv_apply _ g).2 ((adj.homEquiv_counit (g := g)).trans hg)⟩
  choose t ht hu using key
  refine ⟨fun x => t (ψ x), fun g => ?_, fun x y => ?_, ?_, fun x y => ?_⟩
  · obtain ⟨x, hx⟩ := hs ((Bicategory.leftUnitor f).inv ≫ whiskerRight g f ≫ rightInternalEnd.ev f)
    exact ⟨x, (hu _ g (by simp [hx])).symm⟩
  · refine Iff.trans ⟨fun e => ?_, fun e => congrArg t e⟩ (hi x y)
    exact (cancel_epi _).1 ((ht (ψ x)).symm.trans ((congrArg (fun g => whiskerRight g f ≫
      rightInternalEnd.ev f) e).trans (ht (ψ y))))
  · refine (hu _ _ ?_).symm
    dsimp only
    rw [h₁, Category.comp_id]
    exact act _
  · refine (hu _ _ ?_).symm
    dsimp only
    rw [hm]
    exact point_mul_whiskerRight (act _) (ht (ψ x)) (ht (ψ y))

end FurtherTheory
