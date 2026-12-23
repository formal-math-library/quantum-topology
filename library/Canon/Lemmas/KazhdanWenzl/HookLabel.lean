import Canon.KazhdanWenzl.HookObject
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The object with the label `[2, 1]`

* `TubaWenzl.isHookObject_iff_nonempty_iso`: in a category labelled by Young diagrams, hook objects
  are the objects with the label `[2, 1]`.
-/

open CategoryTheory MonoidalCategory TensorCat Module YoungDiagram

universe v u

namespace TubaWenzl

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [IsTensor ℂ A] {S : Set YoungDiagram} {X : YoungDiagram → A}

/-- Let the simple objects be labelled by Young diagrams, and let the product with the object of the
one-box diagram add or remove a box. Then the hook objects are the objects with the label `[2, 1]`.
-/
theorem isHookObject_iff_nonempty_iso (h : IsBoxRuleLabelling S X)
    (h₂ : .ofRowLens [2] (by decide) ∈ S) (h₁₁ : .ofRowLens [1, 1] (by decide) ∈ S)
    (h₂₁ : .ofRowLens [2, 1] (by decide) ∈ S) (W : A) :
    IsHookObject (X (.ofRowLens [1] (by decide))) W ↔
      Nonempty (W ≅ X (.ofRowLens [2, 1] (by decide))) := by
  have hom {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S) {T U : A} (i : T ≅ X ν) (j : U ≅ X μ) :
      Nontrivial (T ⟶ U ⊗ X oneBox) ↔ Adjacent μ ν := by
    classical
    have : Module.Finite ℂ (T ⟶ U ⊗ X oneBox) := IsLocallyFinite.finite_hom _ _
    rw [← finrank_pos_iff (R := ℂ), (Linear.homCongr ℂ i (whiskerRightIso j _)).finrank_eq,
      h.finrank_hom_box ℂ hμ hν]
    split_ifs with ha <;> simp [ha]
  have hne {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S) (e : μ.cells ≠ ν.cells) :
      IsEmpty (X μ ≅ X ν) :=
    ⟨fun i => e (congrArg _ (h.label_eq hμ hν ⟨i⟩))⟩
  constructor
  · rintro ⟨sW, hW, Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩
    obtain ⟨w, ⟨hw, ⟨i⟩⟩, -⟩ := h.2.2.2.2.1 W sW
    obtain ⟨y, ⟨hy, ⟨a⟩⟩, -⟩ := h.2.2.2.2.1 Y sY
    obtain ⟨z, ⟨hz, ⟨b⟩⟩, -⟩ := h.2.2.2.2.1 Z sZ
    have hw1 : w ≠ oneBox := fun e => hW.false (i ≪≫ eqToIso (congrArg X e))
    have two {x : YoungDiagram} (hx : Adjacent oneBox x) (hxw : Adjacent x w) :
        x = twoRow ∨ x = twoCol :=
      ((oneBox_box_iff x).1 hx).resolve_left fun e => hw1 ((oneBox_bot_iff w).1 (e ▸ hxw))
    have key (hr : Adjacent twoRow w) (hc : Adjacent twoCol w) : w = hookThree := by
      rcases (adjacent_twoCol_iff w).1 hc with rfl | rfl | rfl
      · exact hr.elim (fun e => absurd (cells_subset_iff.2 e.1) (by decide))
          fun e => absurd e.2 (by decide)
      · rfl
      · exact absurd rfl hw1
    have hyw := (hom hy hw i a).1 hWY
    have hzw := (hom hz hw i b).1 hWZ
    suffices w = hookThree from ⟨i ≪≫ eqToIso (congrArg X this)⟩
    rcases two ((hom h.2.1 hy a (Iso.refl _)).1 hY) hyw with rfl | rfl <;>
      rcases two ((hom h.2.1 hz b (Iso.refl _)).1 hZ) hzw with rfl | rfl
    exacts [(hYZ.false (a ≪≫ b.symm)).elim, key hyw hzw, key hzw hyw,
      (hYZ.false (a ≪≫ b.symm)).elim]
  · rintro ⟨i⟩
    have hs := h.2.2.2.1
    have := hs _ h₂₁
    refine ⟨Simple.of_iso i, ⟨fun j => (hne h₂₁ h.2.1 (by decide)).false (i.symm ≪≫ j)⟩, X twoRow,
      X twoCol, hs _ h₂, hs _ h₁₁, hne h₂ h₁₁ (by decide),
      (hom h.2.1 h₂ (Iso.refl _) (Iso.refl _)).2 ?_,
      (hom h.2.1 h₁₁ (Iso.refl _) (Iso.refl _)).2 ?_, (hom h₂ h₂₁ i (Iso.refl _)).2 ?_,
      (hom h₁₁ h₂₁ i (Iso.refl _)).2 ?_⟩
    all_goals exact Or.inl ⟨cells_subset_iff.1 (by decide), by decide⟩

end TubaWenzl
