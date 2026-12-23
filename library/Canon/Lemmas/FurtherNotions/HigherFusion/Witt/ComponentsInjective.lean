/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Anisotropic
import Canon.Lemmas.ShortProofs.WittVertices.PiZero

/-!
# Components of the Witt space with the same class

The components of the Witt space over super vector spaces have classes in the super Witt group, and
every class occurs.  Different components have different classes if connected étale algebras can be
condensed along paths: the component of a context whose category has such an algebra, other than
the unit object, has a context whose category is smaller.

* `HigherFusion.WittContext.component`: the component of a context on one object.
* `HigherFusion.WittContext.component_eq_of_eqvGen`: equivalences of contexts stay in a component.
* `HigherFusion.WittContext.component_reindex`: Witt equivalences stay in a component.
* `HigherFusion.WittContext.exists_component_eq_anisotropic`: a component has a context with a
  completely anisotropic category.
* `HigherFusion.superClassOfComponent_injective`: different components have different classes.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial TensorCat
open ShortProofs.HigherFusion.WittVertices (eqvGen_of_hom_endUnit π₀_nerve_mk_eq_iff)

namespace HigherFusion

variable {k : Type u} [Field k]

namespace WittContext

/-- The component of the Witt space that contains a context on one object. -/
noncomputable def component (X : WittContext.{u, u} k 0) : SSet.π₀ (witt k).X :=
  SSet.π₀.mk (ComposableArrows.mk₀ X : ComposableArrows (WittContext.{u, u} k 0) 0)

/-- Contexts on one object joined by a zigzag of equivalences are in the same component. -/
theorem component_eq_of_eqvGen {X Y : WittContext.{u, u} k 0}
    (h : Relation.EqvGen (fun X Y : WittContext.{u, u} k 0 => Nonempty (X ⟶ Y)) X Y) :
    component X = component Y := by
  have key (Z : WittContext.{u, u} k 0) :
      SSet.mapπ₀ (wittClass k).hom (SSet.π₀.mk (ComposableArrows.mk₀ Z)) = component Z :=
    (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (ComposableArrows.ext₀
      (congrArg (fun f => (reindex f).obj Z) (Subsingleton.elim _ (id : Fin 1 → Fin 1)))))
  rw [← key, ← key]
  exact congrArg _ ((π₀_nerve_mk_eq_iff _ _).2 h)

/-- Equivalent contexts on one object are in the same component. -/
theorem component_eq_of_hom {X Y : WittContext.{u, u} k 0} (f : X ⟶ Y) :
    component X = component Y :=
  component_eq_of_eqvGen (.rel _ _ ⟨f⟩)

/-- The contexts at two objects of a string of Witt equivalences are in the same component. -/
theorem component_reindex {n : ℕ} (W : WittContext.{u, u} k n) (i j : Fin (n + 1)) :
    component ((reindex fun _ : Fin 1 => i).obj W) =
      component ((reindex fun _ : Fin 1 => j).obj W) :=
  have h (f g : Fin 1 → Fin (n + 1)) (e : f 0 = g 0) : f = g := funext fun a => by
    rwa [Subsingleton.elim a 0]
  SSet.π₀.sound (SSet.Edge.mk (X := (witt k).X)
    (ComposableArrows.mk₁ (𝟙 ((reindex ![i, j]).obj W)))
    (ComposableArrows.ext₀ (congrArg (fun f => (reindex f).obj W) (h _ _ rfl)))
    (ComposableArrows.ext₀ (congrArg (fun f => (reindex f).obj W) (h _ _ rfl))))

variable [IsAlgClosed k]

/-- If the connected étale algebras of the categories of the contexts can be condensed, every
component has a context in whose category each of them is the unit object. -/
theorem exists_component_eq_anisotropic
    (hS : ∀ (X : WittContext.{u, u} k 0) (R : (endUnit X).carrier) [MonObj R], IsCondensable k R →
      IsEmpty (R ≅ 𝟙_ (endUnit X).carrier) → ∃ Y : WittContext.{u, u} k 0,
        component X = component Y ∧
          2 * FPdimCat k (endUnit Y).carrier ≤ FPdimCat k (endUnit X).carrier)
    (X : WittContext.{u, u} k 0) :
    ∃ Y : WittContext.{u, u} k 0, component X = component Y ∧
      ∀ (R : (endUnit Y).carrier) [MonObj R], IsCondensable k R →
        Nonempty (R ≅ 𝟙_ (endUnit Y).carrier) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (FPdimCat k (endUnit X).carrier) one_lt_two
  induction n generalizing X with
  | zero =>
    rw [pow_zero] at hn
    exact absurd hn (one_le_FPdimCat_of_isFusion k _).not_gt
  | succ n ih =>
    by_cases hX : ∀ (R : (endUnit X).carrier) [MonObj R], IsCondensable k R →
        Nonempty (R ≅ 𝟙_ (endUnit X).carrier)
    · exact ⟨X, rfl, hX⟩
    push Not at hX
    obtain ⟨R, _, hR, hne⟩ := hX
    obtain ⟨Y, hXY, hd⟩ := hS X R hR hne
    obtain ⟨Z, hYZ, hZ⟩ := ih Y (by rw [pow_succ] at hn; linarith)
    exact ⟨Z, hXY.trans hYZ, hZ⟩

end WittContext

open WittContext

variable [IsAlgClosed k] [CharZero k]

/-- **Different components of the Witt space have different classes** in the super Witt group, if
the connected étale algebras of the categories of the contexts can be condensed. -/
theorem superClassOfComponent_injective
    (hS : ∀ (X : WittContext.{u, u} k 0) (R : (endUnit X).carrier) [MonObj R], IsCondensable k R →
      IsEmpty (R ≅ 𝟙_ (endUnit X).carrier) → ∃ Y : WittContext.{u, u} k 0,
        component X = component Y ∧
          2 * FPdimCat k (endUnit Y).carrier ≤ FPdimCat k (endUnit X).carrier) :
    Function.Injective (superClassOfComponent (k := k)) := by
  have key (p : SSet.π₀ (witt k).X) : ∃ X : WittContext.{u, u} k 0, p = component X ∧
      ∀ (R : (endUnit X).carrier) [MonObj R], IsCondensable k R →
        Nonempty (R ≅ 𝟙_ (endUnit X).carrier) := by
    obtain ⟨x, rfl⟩ := p.mk_surjective
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact exists_component_eq_anisotropic hS X
  intro p q h
  obtain ⟨X, rfl, hX⟩ := key p
  obtain ⟨Y, rfl, hY⟩ := key q
  obtain ⟨f⟩ := SVectNondegenerate.nonempty_hom_of_anisotropic h hX hY
  exact component_eq_of_eqvGen (eqvGen_of_hom_endUnit f)

end HigherFusion
