/-
Adjoints between categories with traces.
-/
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A right adjoint between categories with traces is a left adjoint

A trace on a linear category is a cyclic linear form on the endomorphisms.  When the pairings
`(f, g) ↦ t (f ≫ g)` of two such categories are nondegenerate and the morphism spaces finite
dimensional, the morphisms out of a value of a right adjoint are dual to those into it, and so a
linear functor with a right adjoint has the same functor as a left adjoint.

## Main definitions

* `FurtherTheory.IsNondegenerateTrace t`: the traces `t X` are cyclic and pair without kernel.

## Main results

* `FurtherTheory.IsNondegenerateTrace.existsUnique`: every linear form on morphisms is a pairing.
* `FurtherTheory.nonempty_adjunction_of_trace`: the other adjunction.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory Module

universe w v v' u u'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- Cyclic linear forms on the endomorphisms whose pairings of morphisms are nondegenerate. -/
structure IsNondegenerateTrace (t : ∀ X : C, (X ⟶ X) →ₗ[k] k) : Prop where
  comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : t X (f ≫ g) = t Y (g ≫ f)
  eq_zero {X Y : C} {f : X ⟶ Y} (h : ∀ g : Y ⟶ X, t X (f ≫ g) = 0) : f = 0

namespace IsNondegenerateTrace

variable {t : ∀ X : C, (X ⟶ X) →ₗ[k] k} (ht : IsNondegenerateTrace t)

include ht in
/-- A morphism is determined by its pairings. -/
theorem eq_of_pairing {X Y : C} {f f' : X ⟶ Y}
    (h : ∀ g : Y ⟶ X, t X (f ≫ g) = t X (f' ≫ g)) : f = f' :=
  sub_eq_zero.1 (ht.eq_zero fun g => by rw [Preadditive.sub_comp, map_sub, h, sub_self])

include ht in
/-- Every linear form on the morphisms from `Y` to `X` is the pairing with one morphism. -/
theorem existsUnique {X Y : C} [Module.Finite k (X ⟶ Y)] [Module.Finite k (Y ⟶ X)]
    (φ : (Y ⟶ X) →ₗ[k] k) : ∃! f : X ⟶ Y, ∀ g : Y ⟶ X, t X (f ≫ g) = φ g := by
  let p (X Y : C) : (X ⟶ Y) →ₗ[k] Dual k (Y ⟶ X) :=
    LinearMap.mk₂ k (fun f g => t X (f ≫ g)) (by simp) (by simp) (by simp) (by simp)
  have hp : ∀ X Y, Function.Injective (p X Y) := fun X Y f f' h =>
    ht.eq_of_pairing fun g => LinearMap.congr_fun h g
  have h₁ := LinearMap.finrank_le_finrank_of_injective (hp X Y)
  have h₂ := LinearMap.finrank_le_finrank_of_injective (hp Y X)
  rw [Subspace.dual_finrank_eq] at h₁ h₂
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((h₁.antisymm h₂).trans Subspace.dual_finrank_eq.symm)).1 (hp X Y) φ
  exact ⟨f, fun g => LinearMap.congr_fun hf g, fun f' h' => ht.eq_of_pairing fun g =>
    (h' g).trans (LinearMap.congr_fun hf g).symm⟩

end IsNondegenerateTrace

/-- **A right adjoint of a linear functor between categories with nondegenerate traces is a left
adjoint.** -/
theorem nonempty_adjunction_of_trace {F : D ⥤ C} [F.Additive] [F.Linear k] {P : C ⥤ D}
    (adj : F ⊣ P) {s : ∀ X : C, (X ⟶ X) →ₗ[k] k} (hs : IsNondegenerateTrace s)
    {t : ∀ X : D, (X ⟶ X) →ₗ[k] k} (ht : IsNondegenerateTrace t)
    (hC : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (hD : ∀ X Y : D, Module.Finite k (X ⟶ Y)) :
    Nonempty (P ⊣ F) := by
  let E (X : D) (S : C) : (X ⟶ P.obj S) ≃ₗ[k] (F.obj X ⟶ S) :=
    { (adj.homEquiv X S).symm with
      map_add' := fun f g => by simp [Adjunction.homEquiv_counit]
      map_smul' := fun c f => by simp [Adjunction.homEquiv_counit] }
  have hE : ∀ {X S} (u : X ⟶ P.obj S), E X S u = (adj.homEquiv X S).symm u := fun _ => rfl
  have ha : ∀ (S : C) (X : D) (f : P.obj S ⟶ X), ∃! g : S ⟶ F.obj X,
      ∀ v : F.obj X ⟶ S, s S (g ≫ v) = t (P.obj S) (f ≫ (E X S).symm v) := fun S X f =>
    hs.existsUnique (t (P.obj S) ∘ₗ Linear.leftComp k _ f ∘ₗ (E X S).symm.toLinearMap)
  have hb : ∀ (S : C) (X : D) (g : S ⟶ F.obj X), ∃! f : P.obj S ⟶ X,
      ∀ u : X ⟶ P.obj S, t (P.obj S) (f ≫ u) = s S (g ≫ E X S u) := fun S X g =>
    ht.existsUnique (s S ∘ₗ Linear.leftComp k _ g ∘ₗ (E X S).toLinearMap)
  choose a ha _ using ha
  choose b hb _ using hb
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun S X =>
        { toFun := a S X
          invFun := b S X
          left_inv := fun f => ht.eq_of_pairing fun u => by
            rw [hb, ha, LinearEquiv.symm_apply_apply]
          right_inv := fun g => hs.eq_of_pairing fun v => by
            rw [ha, hb, LinearEquiv.apply_symm_apply] }
      homEquiv_naturality_left_symm := fun {S' S X} q g => ht.eq_of_pairing fun u => ?_
      homEquiv_naturality_right := fun {S X X'} f h => hs.eq_of_pairing fun v => ?_ }⟩
  · change t _ (b S' X (q ≫ g) ≫ u) = t _ ((P.map q ≫ b S X g) ≫ u)
    rw [hb, Category.assoc, Category.assoc, ht.comm (P.map q), Category.assoc, hb, hE, hE,
      adj.homEquiv_naturality_right_symm, ← Category.assoc g, hs.comm q]
  · change s _ (a S X' (f ≫ h) ≫ v) = s _ ((a S X f ≫ F.map h) ≫ v)
    rw [ha, Category.assoc, Category.assoc, ha]
    congr 2
    change h ≫ adj.homEquiv X' S v = adj.homEquiv X S (F.map h ≫ v)
    rw [adj.homEquiv_naturality_left]

end FurtherTheory

end
