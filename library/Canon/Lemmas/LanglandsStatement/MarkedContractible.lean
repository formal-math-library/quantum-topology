/-
Spaces of finite subsets with marked points have the homology of the marked points.
-/
import Canon.Lemmas.LanglandsStatement.Enlargement
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.EqToHom

/-!
# Marked contractibility from contractibility

Let `Φ : Tᵒᵖ ⥤ Cat` be a strict theory of sheaves with pullback, such as quasi-coherent sheaves
on prestacks read in homotopy categories. The maps to have in mind are

* `q : Γ ⟶ Y`, the finite subsets with marked points in their closed union, over the points `Y`;
* `src tgt : M ⟶ Γ`, an enlargement `T ⊆ U` forgetting `U` or `T`, with the sections `s₀` and
  `s₁` with `U = T` and `U = T ∪ y`;
* `i : Γ ⟶ P` and `r : P ⟶ Γ` with `P = Ran × Y`, so that `(T, y) ↦ (T ∪ y, y)` is `i ≫ r`;
* `u : N ⟶ M` with the section `v`, where `N = Γ × Ran` and `u` is `(T, W) ↦ (T, T ∪ W)`.

Contractibility of the Ran space, base changed, says that the pullbacks along `u ≫ src` and
`r ≫ q` are fully faithful; it follows that pullback along `q` is fully faithful.

## Main results

* `CategoryTheory.full_and_faithful_map_of_marked`: full faithfulness of pullback along `q`.
-/

namespace CategoryTheory

open Category Opposite

variable {T : Type*} [Category* T] (Φ : Tᵒᵖ ⥤ Cat)

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem map_op_comp_toFunctor {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Φ.map (f ≫ g).op).toFunctor = (Φ.map g.op).toFunctor ⋙ (Φ.map f.op).toFunctor := by
  rw [op_comp, Φ.map_comp, Cat.Hom.comp_toFunctor]

/-- Pullback along a map with a section is faithful. -/
theorem faithful_map_op_of_section {N M : T} (u : N ⟶ M) (v : M ⟶ N) (h : v ≫ u = 𝟙 M) :
    (Φ.map u.op).toFunctor.Faithful := by
  have e := map_op_comp_toFunctor Φ v u
  rw [h, op_id, Φ.map_id, Cat.Hom.id_toFunctor] at e
  exact Functor.Faithful.of_comp_eq (H := 𝟭 _) e.symm

/-- Pullback along the map from a space of finite subsets with marked points to the marked
points is fully faithful, given the maps described in the module docstring. -/
theorem full_and_faithful_map_of_marked {Y Γ M N P : T} (q : Γ ⟶ Y) (src tgt : M ⟶ Γ)
    (s₀ s₁ : Γ ⟶ M) (u : N ⟶ M) (v : M ⟶ N) (i : Γ ⟶ P) (r : P ⟶ Γ)
    (hv : v ≫ u = 𝟙 M) (hs₀ : s₀ ≫ src = 𝟙 Γ) (hs₁ : s₁ ≫ src = 𝟙 Γ) (ht₀ : s₀ ≫ tgt = 𝟙 Γ)
    (ht₁ : s₁ ≫ tgt = i ≫ r) (hq : src ≫ q = tgt ≫ q)
    (hN : (Φ.map (u ≫ src).op).toFunctor.Full)
    (hP : (Φ.map (r ≫ q).op).toFunctor.Full ∧ (Φ.map (r ≫ q).op).toFunctor.Faithful) :
    (Φ.map q.op).toFunctor.Full ∧ (Φ.map q.op).toFunctor.Faithful := by
  have := faithful_map_op_of_section Φ u v hv
  rw [map_op_comp_toFunctor] at hN hP
  have : (Φ.map src.op).toFunctor.Full :=
    Functor.Full.of_comp_faithful _ (Φ.map u.op).toFunctor
  have := hP.1
  have := hP.2
  have eid : ∀ {X Z : T} (f : X ⟶ Z) (g : Z ⟶ X), f ≫ g = 𝟙 X →
      (Φ.map g.op).toFunctor ⋙ (Φ.map f.op).toFunctor = 𝟭 _ := fun f g h => by
    rw [← map_op_comp_toFunctor, h, op_id, Φ.map_id, Cat.Hom.id_toFunctor]
  have ecomp : (Φ.map tgt.op).toFunctor ⋙ (Φ.map s₁.op).toFunctor =
      (Φ.map r.op).toFunctor ⋙ (Φ.map i.op).toFunctor := by
    rw [← map_op_comp_toFunctor, ← map_op_comp_toFunctor, ht₁]
  have eq : (Φ.map q.op).toFunctor ⋙ (Φ.map src.op).toFunctor =
      (Φ.map q.op).toFunctor ⋙ (Φ.map tgt.op).toFunctor := by
    rw [← map_op_comp_toFunctor, ← map_op_comp_toFunctor, hq]
  exact full_and_faithful_of_enlargement (Q := (Φ.map q.op).toFunctor)
    (eqToIso (eid _ _ hs₀)) (eqToIso (eid _ _ hs₁)) (eqToIso (eid _ _ ht₀)) (eqToIso ecomp)
    (eqToIso eq) (fun X => by simp [eqToHom_app, eqToHom_map])

end CategoryTheory
