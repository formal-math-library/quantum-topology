/-
Adjoints of retracts of 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Adjoints of retracts

A retract of a 1-morphism with an adjoint has one, cut out of that adjoint by the mate of the
idempotent, as soon as this idempotent splits.

* `CategoryTheory.Bicategory.exists_rightAdjoint_of_retract`,
  `CategoryTheory.Bicategory.exists_leftAdjoint_of_retract`: the adjoints.
* `CategoryTheory.Bicategory.HasAdjoints.of_retract`, `CategoryTheory.Bicategory.HasAdjoints.comp`:
  closure of the 1-morphisms with adjoints.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f g : a ⟶ b}

/-- A retract of a left adjoint is a left adjoint. -/
theorem exists_rightAdjoint_of_retract [IsIdempotentComplete (b ⟶ a)] {g' : b ⟶ a}
    (adj : g ⊣ g') (r : Retract f g) : ∃ f' : b ⟶ a, Nonempty (f ⊣ f') := by
  let e : g' ⟶ g' := 𝟙 g' ⊗≫ g' ◁ adj.unit ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫ adj.counit ▷ g' ⊗≫ 𝟙 g'
  have hm : (r.r ≫ r.i) ≫ r.r ≫ r.i = r.r ≫ r.i := by simp
  have hC : e ▷ g ≫ adj.counit = g' ◁ (r.r ≫ r.i) ≫ adj.counit := by
    calc e ▷ g ≫ adj.counit
        = 𝟙 _ ⊗≫ g' ◁ adj.unit ▷ g ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ▷ g ⊗≫
            (adj.counit ▷ (g' ≫ g) ≫ 𝟙 b ◁ adj.counit) ⊗≫ 𝟙 _ := by
          simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ▷ g ⊗≫ g' ◁ ((r.r ≫ r.i) ▷ (g' ≫ g) ≫ g ◁ adj.counit) ⊗≫
            adj.counit ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ g' ◁ leftZigzag adj.unit adj.counit ⊗≫ g' ◁ (r.r ≫ r.i) ≫ adj.counit := by
          rw [← whisker_exchange, leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  have he : e ≫ e = e := by
    calc e ≫ e
        = 𝟙 _ ⊗≫ (e ▷ 𝟙 a ≫ g' ◁ adj.unit) ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫
            adj.counit ▷ g' ⊗≫ 𝟙 _ := by simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ (e ▷ (g ≫ g') ≫ g' ◁ (r.r ≫ r.i) ▷ g') ⊗≫
            adj.counit ▷ g' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫ (e ▷ g ≫ adj.counit) ▷ g' ⊗≫
            𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ g' ◁ ((r.r ≫ r.i) ≫ r.r ≫ r.i) ▷ g' ⊗≫
            adj.counit ▷ g' ⊗≫ 𝟙 _ := by rw [hC]; bicategory
      _ = e := by rw [hm]
  obtain ⟨f', j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split g' e he
  refine ⟨f', ⟨{ unit := adj.unit ≫ r.r ▷ g' ≫ f ◁ q,
                 counit := j ▷ f ≫ g' ◁ r.i ≫ adj.counit,
                 left_triangle := ?_, right_triangle := ?_ }⟩⟩
  · calc leftZigzag (adj.unit ≫ r.r ▷ g' ≫ f ◁ q) (j ▷ f ≫ g' ◁ r.i ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ r.r ▷ g' ▷ f ⊗≫ f ◁ ((q ≫ j) ▷ f ≫ g' ◁ r.i) ⊗≫ f ◁ adj.counit := by
          rw [leftZigzag]; bicategory
      _ = adj.unit ▷ f ⊗≫ r.r ▷ g' ▷ f ⊗≫ f ◁ g' ◁ r.i ⊗≫
            f ◁ (e ▷ g ≫ adj.counit) := by
          rw [← whisker_exchange, hqj]; bicategory
      _ = adj.unit ▷ f ⊗≫ r.r ▷ g' ▷ f ⊗≫ f ◁ g' ◁ ((r.i ≫ r.r) ≫ r.i) ⊗≫
            f ◁ adj.counit := by rw [hC]; bicategory
      _ = adj.unit ▷ f ⊗≫ (r.r ▷ (g' ≫ f) ≫ f ◁ (g' ◁ r.i ≫ adj.counit)) := by
          rw [r.retract]; bicategory
      _ = (adj.unit ▷ f ≫ (g ≫ g') ◁ r.i) ⊗≫ g ◁ adj.counit ⊗≫ r.r ▷ 𝟙 b := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ r.i ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ r.r ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (r.i ≫ r.r) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = _ := by rw [r.retract]; bicategory
  · calc rightZigzag (adj.unit ≫ r.r ▷ g' ≫ f ◁ q) (j ▷ f ≫ g' ◁ r.i ≫ adj.counit)
        = f' ◁ adj.unit ⊗≫ f' ◁ r.r ▷ g' ⊗≫ (f' ◁ f ◁ q ≫ j ▷ (f ≫ f')) ⊗≫
            g' ◁ r.i ▷ f' ⊗≫ adj.counit ▷ f' := by rw [rightZigzag]; bicategory
      _ = f' ◁ adj.unit ⊗≫ (f' ◁ r.r ▷ g' ≫ j ▷ (f ≫ g')) ⊗≫
            g' ◁ (f ◁ q ≫ r.i ▷ f') ⊗≫ adj.counit ▷ f' := by
          rw [whisker_exchange]; bicategory
      _ = (f' ◁ adj.unit ≫ j ▷ (g ≫ g')) ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫
            ((g' ≫ g) ◁ q ≫ adj.counit ▷ f') := by
          rw [whisker_exchange, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (j ≫ e ≫ q) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]; simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ ((j ≫ q) ≫ j ≫ q) ⊗≫ 𝟙 _ := by rw [← hqj]; bicategory
      _ = _ := by rw [hjq]; bicategory

/-- A retract of a right adjoint is a right adjoint. -/
theorem exists_leftAdjoint_of_retract [IsIdempotentComplete (b ⟶ a)] {g' : b ⟶ a}
    (adj : g' ⊣ g) (r : Retract f g) : ∃ f' : b ⟶ a, Nonempty (f' ⊣ f) := by
  let e : g' ⟶ g' := 𝟙 g' ⊗≫ adj.unit ▷ g' ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫ g' ◁ adj.counit ⊗≫ 𝟙 g'
  have hm : (r.r ≫ r.i) ≫ r.r ≫ r.i = r.r ≫ r.i := by simp
  have hC : g ◁ e ≫ adj.counit = (r.r ≫ r.i) ▷ g' ≫ adj.counit := by
    calc g ◁ e ≫ adj.counit
        = 𝟙 _ ⊗≫ g ◁ adj.unit ▷ g' ⊗≫ g ◁ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫
            ((g ≫ g') ◁ adj.counit ≫ adj.counit ▷ 𝟙 a) ⊗≫ 𝟙 _ := by
          simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ▷ g' ⊗≫
            ((g ≫ g') ◁ (r.r ≫ r.i) ≫ adj.counit ▷ g) ▷ g' ⊗≫
            adj.counit ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ g' ⊗≫ (r.r ≫ r.i) ▷ g' ≫ adj.counit := by
          rw [whisker_exchange, rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  have he : e ≫ e = e := by
    calc e ≫ e
        = 𝟙 _ ⊗≫ (𝟙 b ◁ e ≫ adj.unit ▷ g') ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫
            g' ◁ adj.counit ⊗≫ 𝟙 _ := by simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ g' ⊗≫ g' ◁ (g ◁ e ≫ (r.r ≫ r.i) ▷ g') ⊗≫
            g' ◁ adj.counit ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ g' ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫ g' ◁ (g ◁ e ≫ adj.counit) ⊗≫
            𝟙 _ := by rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ g' ⊗≫ g' ◁ ((r.r ≫ r.i) ≫ r.r ≫ r.i) ▷ g' ⊗≫
            g' ◁ adj.counit ⊗≫ 𝟙 _ := by rw [hC]; bicategory
      _ = e := by rw [hm]
  obtain ⟨f', j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split g' e he
  refine ⟨f', ⟨{ unit := adj.unit ≫ g' ◁ r.r ≫ q ▷ f,
                 counit := f ◁ j ≫ r.i ▷ g' ≫ adj.counit,
                 left_triangle := ?_, right_triangle := ?_ }⟩⟩
  · calc leftZigzag (adj.unit ≫ g' ◁ r.r ≫ q ▷ f) (f ◁ j ≫ r.i ▷ g' ≫ adj.counit)
        = adj.unit ▷ f' ⊗≫ g' ◁ r.r ▷ f' ⊗≫ (q ▷ (f ≫ f') ≫ f' ◁ f ◁ j) ⊗≫
            f' ◁ r.i ▷ g' ⊗≫ f' ◁ adj.counit := by rw [leftZigzag]; bicategory
      _ = adj.unit ▷ f' ⊗≫ g' ◁ (r.r ▷ f' ≫ f ◁ j) ⊗≫
            (q ▷ (f ≫ g') ≫ f' ◁ r.i ▷ g') ⊗≫ f' ◁ adj.counit := by
          rw [← whisker_exchange]; bicategory
      _ = (adj.unit ▷ f' ≫ (g' ≫ g) ◁ j) ⊗≫ g' ◁ (r.r ≫ r.i) ▷ g' ⊗≫
            (q ▷ (g ≫ g') ≫ f' ◁ adj.counit) := by
          rw [← whisker_exchange, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (j ≫ e ≫ q) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, ← whisker_exchange]; simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ ((j ≫ q) ≫ j ≫ q) ⊗≫ 𝟙 _ := by rw [← hqj]; bicategory
      _ = _ := by rw [hjq]; bicategory
  · calc rightZigzag (adj.unit ≫ g' ◁ r.r ≫ q ▷ f) (f ◁ j ≫ r.i ▷ g' ≫ adj.counit)
        = f ◁ adj.unit ⊗≫ f ◁ g' ◁ r.r ⊗≫ (f ◁ (q ≫ j) ≫ r.i ▷ g') ▷ f ⊗≫
            adj.counit ▷ f := by rw [rightZigzag]; bicategory
      _ = f ◁ adj.unit ⊗≫ f ◁ g' ◁ r.r ⊗≫ r.i ▷ g' ▷ f ⊗≫
            (g ◁ e ≫ adj.counit) ▷ f := by
          rw [whisker_exchange, hqj]; bicategory
      _ = f ◁ adj.unit ⊗≫ f ◁ g' ◁ r.r ⊗≫ ((r.i ≫ r.r) ≫ r.i) ▷ g' ▷ f ⊗≫
            adj.counit ▷ f := by rw [hC]; bicategory
      _ = f ◁ adj.unit ⊗≫ ((f ≫ g') ◁ r.r ≫ (r.i ▷ g' ≫ adj.counit) ▷ f) := by
          rw [r.retract]; bicategory
      _ = (f ◁ adj.unit ≫ r.i ▷ (g' ≫ g)) ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 a ◁ r.r := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ r.i ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ r.r ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (r.i ≫ r.r) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [r.retract]; bicategory

/-- A retract of a 1-morphism with adjoints has adjoints. -/
theorem HasAdjoints.of_retract [IsIdempotentComplete (b ⟶ a)] (h : HasAdjoints g)
    (r : Retract f g) : HasAdjoints f := by
  obtain ⟨⟨g₁, ⟨adj₁⟩⟩, g₂, ⟨adj₂⟩⟩ := h
  exact ⟨exists_rightAdjoint_of_retract adj₁ r, exists_leftAdjoint_of_retract adj₂ r⟩

/-- A composite of 1-morphisms with adjoints has adjoints. -/
theorem HasAdjoints.comp {g : b ⟶ c} (hf : HasAdjoints f) (hg : HasAdjoints g) :
    HasAdjoints (f ≫ g) := by
  obtain ⟨⟨f₁, ⟨a₁⟩⟩, f₂, ⟨a₂⟩⟩ := hf
  obtain ⟨⟨g₁, ⟨b₁⟩⟩, g₂, ⟨b₂⟩⟩ := hg
  exact ⟨⟨g₁ ≫ f₁, ⟨a₁.comp b₁⟩⟩, g₂ ≫ f₂, ⟨b₂.comp a₂⟩⟩

end CategoryTheory.Bicategory
