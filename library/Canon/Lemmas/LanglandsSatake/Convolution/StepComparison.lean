/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FusionFieldTheory.FunctorAdditive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Comparing two universal classes by a class between their values

Let natural classes `p j : G (P j) ⟶ F j` and `τ j : G (V j) ⟶ F' j` be universal among classes
out of values of `G`, and `κ j : F j ⟶ F' j` natural classes through which every `τ j` factors.
When `P j` and `V j` are isomorphic, with no naturality asked, and the endomorphisms of `V j` have
finite dimension, there is one natural isomorphism `e : P ≅ V` under which `p` followed by `κ` is
`τ`.

## Main results

* `LanglandsSatake.exists_natural_comparison`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Abelian

namespace LanglandsSatake

variable {J : Type u''} [Category.{v''} J] {B : Type u} [Category.{v} B] [Preadditive B]

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w} C] (G : B ⥤ C)
  (P V : J ⥤ B) (F F' : J ⥤ C) {n m n' : ℕ}
  (p : ∀ j, Ext (G.obj (P.obj j)) (F.obj j) n)
  (τ : ∀ j, Ext (G.obj (V.obj j)) (F'.obj j) n')
  (κ : ∀ j, Ext (F.obj j) (F'.obj j) m)

/-- **The comparison of two universal classes**: one natural isomorphism under which `p` followed
by `κ` is `τ`, when every `τ j` factors through `κ j` and `P j ≅ V j`. -/
theorem exists_natural_comparison (k : Type*) [Field k] [Linear k B]
    [∀ j, FiniteDimensional k (V.obj j ⟶ V.obj j)] (h : n + m = n')
    (hp : ∀ j, Function.Surjective fun g : V.obj j ⟶ P.obj j =>
      (Ext.mk₀ (G.map g)).comp (p j) (zero_add n))
    (hτ : ∀ j W, Function.Bijective fun g : W ⟶ V.obj j =>
      (Ext.mk₀ (G.map g)).comp (τ j) (zero_add n'))
    (hpn : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (G.map (P.map f))).comp (p j) (zero_add n) =
      (p i).comp (Ext.mk₀ (F.map f)) (add_zero n))
    (hτn : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (G.map (V.map f))).comp (τ j) (zero_add n') =
      (τ i).comp (Ext.mk₀ (F'.map f)) (add_zero n'))
    (hκn : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (F.map f)).comp (κ j) (zero_add m) =
      (κ i).comp (Ext.mk₀ (F'.map f)) (add_zero m))
    (hlift : ∀ j, ∃ φ : Ext (G.obj (V.obj j)) (F.obj j) n, φ.comp (κ j) h = τ j)
    (hiso : ∀ j, Nonempty (P.obj j ≅ V.obj j)) :
    ∃ e : P ≅ V, ∀ j,
      (Ext.mk₀ (G.map (e.inv.app j))).comp ((p j).comp (κ j) h) (zero_add n') = τ j := by
  choose y hy using fun j => (hτ j (P.obj j)).2 ((p j).comp (κ j) h)
  have hiso' : ∀ j, IsIso (y j) := fun j => by
    obtain ⟨φ, hφ⟩ := hlift j
    obtain ⟨z, rfl⟩ := hp j φ
    have hzy : z ≫ y j = 𝟙 _ := by
      refine (hτ j _).1 ?_
      simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
      rw [← Ext.mk₀_comp_mk₀_assoc]
      refine (congrArg (fun x => (Ext.mk₀ (G.map z)).comp x (zero_add n')) (hy j)).trans ?_
      rw [← Ext.comp_assoc _ _ _ (zero_add n) h (by omega)]
      exact hφ
    obtain ⟨e₀⟩ := hiso j
    have h' : (z ≫ e₀.hom) ≫ e₀.inv ≫ y j = 𝟙 _ := by simp [hzy]
    have h'' := Linear.comp_eq_id_symm k h'
    exact ⟨z, by rw [← cancel_epi e₀.inv, ← cancel_mono e₀.hom]; simpa using h'', hzy⟩
  refine ⟨NatIso.ofComponents (fun j => @asIso _ _ _ _ (y j) (hiso' j)) fun {i j} f =>
    (hτ j _).1 ?_, fun j => ?_⟩
  · simp only [asIso_hom, Functor.map_comp]
    rw [← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc]
    refine (congrArg (fun x => (Ext.mk₀ (G.map (P.map f))).comp x (zero_add n')) (hy j)).trans ?_
    rw [hτn, ← Ext.comp_assoc _ _ _ (zero_add n) h (by omega), hpn,
      Ext.comp_assoc _ _ _ (add_zero n) (zero_add m) (by omega), hκn,
      ← Ext.comp_assoc _ _ _ h (add_zero m) (by omega),
      ← Ext.comp_assoc _ _ _ (zero_add n') (add_zero n') (by omega)]
    exact congrArg (fun x => x.comp (Ext.mk₀ (F'.map f)) (add_zero n')) (hy i).symm
  · have := hiso' j
    rw [← hy j, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp]
    simp

end LanglandsSatake

end
