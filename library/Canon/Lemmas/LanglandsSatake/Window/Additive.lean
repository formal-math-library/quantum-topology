import Canon.Lemmas.LanglandsSatake.Window.Monoidal
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Additivity of the monoidal category of a closed realisation

When the products of the windows are biadditive, respectively bilinear, and the lifts additive,
respectively linear, so is the tensor product of a closed realisation.

## Main results

* `LanglandsSatake.Window.Realisation.Closure.monoidalPreadditive`,
  `LanglandsSatake.Window.Realisation.Closure.monoidalLinear`.
-/

noncomputable section

universe w v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] [∀ a b, Preadditive (S a b)]

namespace Realisation

variable {W : Product S} {C : Type u'} [Category.{v'} C] [Preadditive C] {R : Realisation W C}
  [∀ a b, (R.L a b).Additive]

theorem map_add {A B : C} (f g : A ⟶ B) {a b : ℕ} (hA : R.lev A ≤ b - a) (hB : R.lev B ≤ b - a) :
    R.map a b (f + g) hA hB = R.map a b f hA hB + R.map a b g hA hB :=
  (R.L a b).map_add (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (f := ObjectProperty.homMk f)
    (g := ObjectProperty.homMk g)

namespace Closure

variable (T : R.Closure) {A A' B B' : C}

section Add

variable [∀ a b c, (W.tensor a b c).Additive]
  [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Additive]

omit [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Additive] in
theorem tensorHom_add_left (f f' : A ⟶ A') (g : B ⟶ B') :
    T.tensorHom (f + f') g = T.tensorHom f g + T.tensorHom f' g := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap B + R.gap B' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + (R.gap A + R.gap A') := ⟨_, rfl⟩
  have hB : 0 + R.gap B ≤ b := by omega
  have hB' : 0 + R.gap B' ≤ b := by omega
  have hA : b + R.gap A ≤ c := by omega
  have hA' : b + R.gap A' ≤ c := by omega
  refine R.map_injective ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)) (T.lev_obj_le_sub hB hA)
    (T.lev_obj_le_sub hB' hA') ?_
  rw [← cancel_mono (T.iso hB' hA').hom, map_add, Preadditive.add_comp,
    T.iso_naturality _ g hB hA hB' hA', T.iso_naturality f g hB hA hB' hA',
    T.iso_naturality f' g hB hA hB' hA', map_add]
  simp [Product.wr, Functor.map_add]

omit [∀ a b c, (W.tensor a b c).Additive] in
theorem tensorHom_add_right (f : A ⟶ A') (g g' : B ⟶ B') :
    T.tensorHom f (g + g') = T.tensorHom f g + T.tensorHom f g' := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap B + R.gap B' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + (R.gap A + R.gap A') := ⟨_, rfl⟩
  have hB : 0 + R.gap B ≤ b := by omega
  have hB' : 0 + R.gap B' ≤ b := by omega
  have hA : b + R.gap A ≤ c := by omega
  have hA' : b + R.gap A' ≤ c := by omega
  refine R.map_injective ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)) (T.lev_obj_le_sub hB hA)
    (T.lev_obj_le_sub hB' hA') ?_
  rw [← cancel_mono (T.iso hB' hA').hom, map_add, Preadditive.add_comp,
    T.iso_naturality f _ hB hA hB' hA', T.iso_naturality f g hB hA hB' hA',
    T.iso_naturality f g' hB hA hB' hA', map_add]
  simp [Product.wl, Functor.map_add]

/-- The tensor product of a closed realisation of biadditive products is biadditive. -/
theorem monoidalPreadditive : letI := T.monoidalCategory; MonoidalPreadditive C :=
  letI := T.monoidalCategory
  { whiskerLeft_zero := fun {X Y Z} =>
      (AddMonoidHom.mk' (fun g : Y ⟶ Z => T.tensorHom (𝟙 X) g)
        (T.tensorHom_add_right (𝟙 X))).map_zero
    zero_whiskerRight := fun {X Y Z} =>
      (AddMonoidHom.mk' (fun f : Y ⟶ Z => T.tensorHom f (𝟙 X))
        fun f f' => T.tensorHom_add_left f f' (𝟙 X)).map_zero
    whiskerLeft_add := fun {X _ _} g g' => T.tensorHom_add_right (𝟙 X) g g'
    add_whiskerRight := fun {X _ _} f f' => T.tensorHom_add_left f f' (𝟙 X) }

end Add

section Linear

variable {k : Type w} [Semiring k] [∀ a b, Linear k (S a b)] [Linear k C]
  [∀ a b, (R.L a b).Linear k]

omit [∀ a b, (R.L a b).Additive] in
theorem map_smul (r : k) {A B : C} (f : A ⟶ B) {a b : ℕ} (hA : R.lev A ≤ b - a)
    (hB : R.lev B ≤ b - a) : R.map a b (r • f) hA hB = r • R.map a b f hA hB :=
  (R.L a b).map_smul (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) r (ObjectProperty.homMk f)

omit [∀ a b, (R.L a b).Additive] in
theorem tensorHom_smul_left [∀ a b c, (W.tensor a b c).Linear k] (r : k) (f : A ⟶ A')
    (g : B ⟶ B') :
    T.tensorHom (r • f) g = r • T.tensorHom f g := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap B + R.gap B' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + (R.gap A + R.gap A') := ⟨_, rfl⟩
  have hB : 0 + R.gap B ≤ b := by omega
  have hB' : 0 + R.gap B' ≤ b := by omega
  have hA : b + R.gap A ≤ c := by omega
  have hA' : b + R.gap A' ≤ c := by omega
  refine R.map_injective ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)) (T.lev_obj_le_sub hB hA)
    (T.lev_obj_le_sub hB' hA') ?_
  rw [← cancel_mono (T.iso hB' hA').hom, map_smul, Linear.smul_comp,
    T.iso_naturality _ g hB hA hB' hA', T.iso_naturality f g hB hA hB' hA', map_smul]
  simp [Product.wr, Functor.map_smul]

omit [∀ a b, (R.L a b).Additive] in
theorem tensorHom_smul_right [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Linear k] (r : k)
    (f : A ⟶ A') (g : B ⟶ B') :
    T.tensorHom f (r • g) = r • T.tensorHom f g := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap B + R.gap B' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + (R.gap A + R.gap A') := ⟨_, rfl⟩
  have hB : 0 + R.gap B ≤ b := by omega
  have hB' : 0 + R.gap B' ≤ b := by omega
  have hA : b + R.gap A ≤ c := by omega
  have hA' : b + R.gap A' ≤ c := by omega
  refine R.map_injective ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)) (T.lev_obj_le_sub hB hA)
    (T.lev_obj_le_sub hB' hA') ?_
  rw [← cancel_mono (T.iso hB' hA').hom, map_smul, Linear.smul_comp,
    T.iso_naturality f _ hB hA hB' hA', T.iso_naturality f g hB hA hB' hA', map_smul]
  simp [Product.wl, Functor.map_smul]

/-- The tensor product of a closed realisation of bilinear products is bilinear. -/
theorem monoidalLinear [∀ a b c, (W.tensor a b c).Additive]
    [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Additive]
    [∀ a b c, (W.tensor a b c).Linear k]
    [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Linear k] : letI := T.monoidalCategory; letI := T.monoidalPreadditive
    MonoidalLinear k C :=
  letI := T.monoidalCategory
  letI := T.monoidalPreadditive
  { whiskerLeft_smul := fun X {_ _} r g => T.tensorHom_smul_right r (𝟙 X) g
    smul_whiskerRight := fun r {_ _} f X => T.tensorHom_smul_left r f (𝟙 X) }

end Linear

end Closure

end Realisation

end LanglandsSatake.Window
