/-
A category whose identity is a natural retract through a finite semisimple category.
-/
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.Suspension.ModHoms
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Natural retracts of finite semisimple categories

Let linear functors `Φ : A ⥤ B` and `Ψ : B ⥤ A` make the identity of `A` a natural retract of
`Φ ⋙ Ψ`, with `B` finite semisimple. A morphism `f` of `A` then inherits a generalised inverse
from that of `Φ f`, so `A` is finite semisimple as soon as it has finite biproducts and split
idempotents.

* `CategoryTheory.Linear.IsFiniteSemisimple.exists_regular`: generalised inverses.
* `CategoryTheory.Linear.IsFiniteSemisimple.of_naturalRetract`: the criterion.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Linear.IsFiniteSemisimple

variable {k : Type w} [Field k] {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]

/-- In a finite semisimple category every object is covered by simple objects. -/
theorem exists_cover (h : IsFiniteSemisimple k B) (X : B) :
    ∃ (n : ℕ) (S : Fin n → B) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, Simple (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
  have := h.1
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  exact SemisimpleAbelian.exists_cover_of_bicone (fun Z : B => Simple Z) b hb e.symm hS

/-- Every morphism of a finite semisimple category has a generalised inverse. -/
theorem exists_regular (h : IsFiniteSemisimple k B) {X Y : B} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
  SemisimpleAbelian.exists_regular_of_schur (fun Z : B => Simple Z)
    (fun hS hT _ ht => @isIso_of_ne_zero _ _ _ _ _ _ h _ _ hS hT _ ht) (exists_cover h) f

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  (Φ : A ⥤ B) [Φ.Additive] [Φ.Linear k] (Ψ : B ⥤ A) [Ψ.Additive]
  (i : 𝟭 A ⟶ Φ ⋙ Ψ) (p : Φ ⋙ Ψ ⟶ 𝟭 A) (hip : i ≫ p = 𝟙 _)

include hip

omit [Linear k A] [Φ.Additive] [Φ.Linear k] [Ψ.Additive] [Preadditive B] [Preadditive A] in
/-- A morphism is the cut of the image of its image. -/
theorem eq_cut {X Y : A} (f : X ⟶ Y) : i.app X ≫ Ψ.map (Φ.map f) ≫ p.app Y = f := by
  have h := congr_app hip Y
  simp only [NatTrans.comp_app, NatTrans.id_app, Functor.id_obj] at h
  rw [← Category.assoc, ← Functor.comp_map, ← i.naturality, Functor.id_map, Category.assoc, h]
  exact Category.comp_id f

omit [Linear k A] [Φ.Additive] [Φ.Linear k] [Ψ.Additive] [Preadditive A] in
/-- The category inherits generalised inverses. -/
theorem exists_regular_of_naturalRetract (h : IsFiniteSemisimple k B) {X Y : A} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := exists_regular h (Φ.map f)
  refine ⟨i.app Y ≫ Ψ.map g ≫ p.app X, ?_⟩
  simp only [Category.assoc]
  have h₁ : p.app X ≫ f = Ψ.map (Φ.map f) ≫ p.app Y := (p.naturality f).symm
  have h₂ : f ≫ i.app Y = i.app X ≫ Ψ.map (Φ.map f) := i.naturality f
  rw [h₁, ← Category.assoc, h₂, Category.assoc, ← Ψ.map_comp_assoc, ← Ψ.map_comp_assoc,
    Category.assoc, hg, eq_cut Φ Ψ i p hip]

/-- **A category with finite biproducts and split idempotents whose identity is a natural
retract through a finite semisimple category is finite semisimple.** -/
theorem of_naturalRetract [HasFiniteBiproducts A] [IsIdempotentComplete A]
    (h : IsFiniteSemisimple k B) : IsFiniteSemisimple k A := by
  classical
  have hfin (X Y : A) : Module.Finite k (X ⟶ Y) := by
    have := h.2.1 (Φ.obj X) (Φ.obj Y)
    refine Module.Finite.of_injective (Φ.mapLinearMap k : (X ⟶ Y) →ₗ[k] _) fun f g hfg => ?_
    rw [← eq_cut Φ Ψ i p hip f, ← eq_cut Φ Ψ i p hip g]
    exact congrArg (fun t => _ ≫ Ψ.map t ≫ _) hfg
  have hreg {X Y : A} (f : X ⟶ Y) := exists_regular_of_naturalRetract Φ Ψ i p hip h f
  obtain ⟨s, hs⟩ := h.2.2
  have hG : ∀ X : A, 𝟙 X ≠ 0 → ∃ (j : s) (f : Ψ.obj j.1 ⟶ X), f ≠ 0 := by
    intro X hX
    obtain ⟨n, S, ι, π, hS, hsum⟩ := exists_cover h (Φ.obj X)
    by_contra! hcon
    refine hX ?_
    have hp : p.app X = 0 := by
      rw [← Category.id_comp (p.app X)]
      change 𝟙 (Ψ.obj (Φ.obj X)) ≫ p.app X = 0
      rw [← Ψ.map_id, ← hsum, Ψ.map_sum, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun a _ => ?_
      obtain ⟨T, hT, ⟨e⟩⟩ := hs (S a) (hS a)
      have h₀ := hcon ⟨T, hT⟩ (Ψ.map (e.inv ≫ ι a) ≫ p.app X)
      have : Ψ.map (π a ≫ ι a) = Ψ.map (π a ≫ e.hom) ≫ Ψ.map (e.inv ≫ ι a) := by
        rw [← Ψ.map_comp]; simp
      rw [this, Category.assoc, h₀, comp_zero]
    have := congr_app hip X
    simp only [NatTrans.comp_app, NatTrans.id_app, Functor.id_obj] at this
    rw [← this, hp, comp_zero]
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin (fun j : s => Ψ.obj j.1) hG
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun X : A => hfin X X
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k A

end CategoryTheory.Linear.IsFiniteSemisimple
