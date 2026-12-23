/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row

/-!
# Rows with one strand

Of a row with one strand, and of the tensor product of a family with one member, only one object is
left.

## Main definitions

* `TensorCat.GroupAction.neutralIso`: the neutral element of an acting group moves no object.
* `FurtherTheory.GraphHQFT.singleIso`: the tensor product of a family with one member.
* `FurtherTheory.GraphHQFT.rowStrand`: the object of a row with one strand.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a : G}

/-- The neutral element moves no object. -/
def neutralIso (h : a = 1) (X : C) : (T.F a).obj X ≅ X :=
  (T.congrIso h).app X ≪≫ T.unitIso.app X

theorem neutralIso_rfl (X : C) : T.neutralIso rfl X = T.unitIso.app X := by
  ext
  simp [neutralIso, congrIso]

theorem map_eq_neutralIso (h : a = 1) {X Y : C} (f : X ⟶ Y) :
    (T.F a).map f = (T.neutralIso h X).hom ≫ f ≫ (T.neutralIso h Y).inv := by
  subst h
  rw [neutralIso_rfl, neutralIso_rfl, ← Category.assoc, Iso.eq_comp_inv]
  exact T.unitIso.hom.naturality f

end TensorCat.GroupAction

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a family with one member. -/
def singleIso : ∀ {n : ℕ} (_ : n = 1) {Y : Fin n → C} {Z : C}, (∀ i, Y i ≅ Z) → (tensorObj Y ≅ Z)
  | 1, _, Y, _, f => ρ_ (Y 0) ≪≫ f 0

theorem singleIso_trans : ∀ {n : ℕ} (hn : n = 1) {Y : Fin n → C} {Z Z' : C} (f : ∀ i, Y i ≅ Z)
    (g : Z ≅ Z'), singleIso hn f ≪≫ g = singleIso hn fun i => f i ≪≫ g
  | 1, _, _, _, _, _, _ => Iso.trans_assoc _ _ _

theorem tensorIso_singleIso (F : C ⥤ C) [F.Monoidal] : ∀ {m n : ℕ} (h : m = n) (hm : m = 1)
    (hn : n = 1) {X : Fin m → C} {Y : Fin n → C} {Z Z' : C}
    (g : ∀ i, X i ≅ F.obj (Y (i.cast h))) (f : ∀ i, Y i ≅ Z) (e : F.obj Z ≅ Z'),
    tensorIso F h g ≪≫ F.mapIso (singleIso hn f) ≪≫ e =
      singleIso hm fun i => g i ≪≫ F.mapIso (f (i.cast h)) ≪≫ e
  | 1, 1, _, _, _, _, _, _, _, g, f, e => by
    have key : ∀ {X Y Z Z' : C} (g : X ≅ F.obj Y) (f : Y ≅ Z) (e : F.obj Z ≅ Z'),
        ((g ⊗ᵢ Functor.Monoidal.εIso F) ≪≫ Functor.Monoidal.μIso F Y (𝟙_ C)) ≪≫
          F.mapIso (ρ_ Y ≪≫ f) ≪≫ e = ρ_ X ≪≫ g ≪≫ F.mapIso f ≪≫ e := fun g f e => by
      ext
      simp [MonoidalCategory.tensorHom_def]
    exact key (g 0) (f 0) e

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Preadditive C] [Linear k C]
  (S : BraidedGCrossed k G C) {ι : Type} {V : ι → C} {i : ι}

/-- The object of a row with one strand. -/
def rowStrand {a : G} {r : List (G × ι)} (h : r = [(a, i)]) :
    rowObj S V r ≅ (S.action.F a).obj (V i) :=
  eqToIso (congrArg (rowObj S V) h) ≪≫ ρ_ _

theorem rowIso_rowStrand {a : G} : ∀ {m n : ℕ} (h : m = n) (hm : m = 1) {Y : Fin m → C}
    {l : Fin n → G × ι} (g : ∀ j, Y j ≅ (S.action.F (l (j.cast h)).1).obj (V (l (j.cast h)).2))
    (hl : ∀ j, l j = (a, i)),
    ∃ hr, rowIso S V h g ≪≫ rowStrand S hr = singleIso hm fun j => g j ≪≫ eqToIso (by rw [hl])
  | 1, 1, _, _, Y, l, g, hl => by
    obtain rfl : l = fun _ => (a, i) := funext hl
    have key : ∀ {Y A R : C} (g : Y ≅ A) (h : A ⊗ 𝟙_ C = R) (h' : R = A ⊗ 𝟙_ C)
        (h₁ : A = A), ((g ⊗ᵢ Iso.refl (𝟙_ C)) ≪≫ eqToIso h) ≪≫ eqToIso h' ≪≫ ρ_ A =
          ρ_ Y ≪≫ g ≪≫ eqToIso h₁ := by
      rintro Y A _ g rfl h' h₁
      ext
      simp
    exact ⟨rfl, key (g 0) _ _ _⟩

end FurtherTheory.GraphHQFT
