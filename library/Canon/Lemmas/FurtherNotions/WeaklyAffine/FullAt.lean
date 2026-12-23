import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Functors that are full on maps to one object

## Main results

* `FurtherNotions.IsFullAt.of_family`: how to see it after functors that together are faithful.
-/

open CategoryTheory

namespace FurtherNotions

/-- A functor is full on maps to `s`, and only the identity of `s` becomes the identity. -/
def IsFullAt {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (s : C) : Prop :=
  (∀ x (g : F.obj x ⟶ F.obj s), ∃ f, F.map f = g) ∧ ∀ f : s ⟶ s, F.map f = 𝟙 _ → f = 𝟙 s

variable {C D M : Type*} [Category* C] [Category* D] [Category* M] {ι : Type*} {N : ι → Type*}
  [∀ n, Category* (N n)] {F : C ⥤ D} {R : ∀ n, D ⥤ N n} {E : C ⥤ M} {B : ∀ n, M ⥤ N n}

/-- A functor `F` is full on maps to `s` if its compositions with functors `R n` that together are
faithful are so.  These may be compared with functors on an equivalent category. -/
theorem IsFullAt.of_family
    (hR : ∀ {x y : D} {f g : x ⟶ y}, (∀ n, (R n).map f = (R n).map g) → f = g)
    [E.Full] [E.Faithful] (θ : ∀ n, F ⋙ R n ≅ E ⋙ B n) {s : C}
    (h₁ : ∀ x (γ : ∀ n, (B n).obj x ⟶ (B n).obj (E.obj s)), ∃ f, ∀ n, (B n).map f = γ n)
    (h₂ : ∀ f : E.obj s ⟶ E.obj s, (∀ n, (B n).map f = 𝟙 _) → f = 𝟙 _) : IsFullAt F s := by
  refine ⟨fun x g => ?_, fun f hf => E.map_injective ((h₂ _ fun n => ?_).trans (E.map_id s).symm)⟩
  · obtain ⟨f, hf⟩ := h₁ (E.obj x) fun n => (θ n).inv.app x ≫ (R n).map g ≫ (θ n).hom.app s
    exact ⟨E.preimage f, hR fun n => (cancel_mono ((θ n).hom.app s)).1
      (((θ n).hom.naturality (E.preimage f)).trans (by simp [hf]))⟩
  · have := (θ n).inv.naturality f
    rw [Functor.comp_map, Functor.comp_map, hf, Functor.map_id] at this
    exact (cancel_mono ((θ n).inv.app s)).1
      ((this.trans (Category.comp_id _)).trans (Category.id_comp _).symm)

end FurtherNotions
