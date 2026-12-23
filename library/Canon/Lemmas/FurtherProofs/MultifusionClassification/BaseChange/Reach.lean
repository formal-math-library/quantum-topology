/-
Finitely many objects that reach all objects of a finite semisimple 2-category.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Condensed

/-!
# Objects that reach all objects

* `FurtherProofs.MultifusionClassification.exists_hom_of_generates`: finitely many objects of a
  generating family have a 1-morphism that is not zero to every object that is not zero.
* `FurtherProofs.MultifusionClassification.exists_retract_family`: finitely many objects are
  retracts of one object.
-/

universe w u

open CategoryTheory Limits Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- A 1-morphism from a condensate of sums of a family is zero if its composites with the
1-morphisms from the objects of the family are zero. -/
theorem isZero_of_isCondensate {B : LinearTwoCat.{w, u} k} {α : Sort*} {p : α → B} {a b : B}
    (ha : B.IsCondensate p a) {l : a ⟶ b} (h : ∀ (j : α) (g : p j ⟶ a), IsZero (g ≫ l)) :
    IsZero l := by
  obtain ⟨n, j, f, g, s, r, hsum⟩ := ha
  have : (postcomp a l).Additive := ⟨fun {_ _ _ _} => LocallyLinear.add_whiskerRight (k := k) _ _ l⟩
  refine IsZero.of_iso ?_ (λ_ l).symm
  rw [IsZero.iff_id_eq_zero, ← Bicategory.id_whiskerRight, ← hsum]
  refine ((postcomp a l).map_sum _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
  have h₁ : IsZero ((f i ≫ g i) ≫ l) :=
    (LinearTwoCat.isZero_comp_left (f i) (h (j i) (g i))).of_iso (α_ _ _ _)
  refine ((postcomp a l).map_comp _ _).trans ?_
  exact (congrArg (· ≫ _) (h₁.eq_zero_of_tgt _)).trans zero_comp

/-- Finitely many objects of a generating family have a 1-morphism that is not zero to every object
that is not zero. -/
theorem exists_hom_of_generates [IsAlgClosed k] {B : LinearTwoCat.{w, u} k}
    (hB : IsFiniteSemisimpleTwoCategory B k) {α : Sort*} {p : α → B} (hp : B.Generates p) :
    ∃ (n : ℕ) (a : Fin n → α), ∀ b : B, ¬ IsZero (𝟙 b) →
      ∃ (j : Fin n) (g : p (a j) ⟶ b), ¬ IsZero g := by
  obtain ⟨c, hc⟩ := hB.exists_forall_retract
  obtain ⟨n, a, f, g, s, r, hsum⟩ := hp c
  refine ⟨n, a, fun b hb => ?_⟩
  by_contra! hcon
  obtain ⟨l, r', η, ε, hηε⟩ := hc b
  have h₁ : IsZero l := isZero_of_isCondensate (p := fun j => p (a j)) ⟨n, id, f, g, s, r, hsum⟩
    fun j g => hcon j _
  refine hb ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← hηε, (LinearTwoCat.isZero_comp_left r' h₁).eq_zero_of_tgt η, zero_comp]

/-- Finitely many objects are retracts of one object. -/
theorem exists_retract_family {B : LinearTwoCat.{w, u} k} (hB : HasFiniteDirectSums B) {J : Type*}
    [Finite J] (s : J → B) :
    ∃ a : B, ∀ j, ∃ (ι : s j ⟶ a) (ρ : a ⟶ s j), Nonempty (ι ≫ ρ ≅ 𝟙 (s j)) := by
  have h {n : ℕ} (s : Fin n → B) :
      ∃ a : B, ∀ j, ∃ (ι : s j ⟶ a) (ρ : a ⟶ s j), Nonempty (ι ≫ ρ ≅ 𝟙 (s j)) := by
    induction n with
    | zero =>
      obtain ⟨Z, -⟩ := hB.exists_isZero
      exact ⟨Z, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih fun i => s i.succ
      obtain ⟨D⟩ := hB.nonempty_binaryDirectSum (s 0) a
      refine ⟨D.pt, Fin.cases ⟨D.ι₁, D.π₁, ⟨D.ιπ₁⟩⟩ fun i => ?_⟩
      obtain ⟨ι, ρ, ⟨e⟩⟩ := ha i
      exact ⟨ι ≫ D.ι₂, D.π₂ ≫ ρ, ⟨α_ ι D.ι₂ (D.π₂ ≫ ρ) ≪≫
        whiskerLeftIso ι ((α_ D.ι₂ D.π₂ ρ).symm ≪≫ whiskerRightIso D.ιπ₂ ρ ≪≫ λ_ ρ) ≪≫ e⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨a, ha⟩ := h fun i => s (e.symm i)
  exact ⟨a, fun j => e.symm_apply_apply j ▸ ha (e j)⟩

end FurtherProofs.MultifusionClassification
