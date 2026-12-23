/-
The forgetful 1-morphism of a connected splitting is adjoint on both sides.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.FreeModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory

/-!
# Two-sided adjoints of a connected adjunction

In a finite semisimple 2-category let `l ⊣ r` have a one-dimensional space of 2-morphisms
`𝟙 ⟶ l ≫ r` containing a nonzero unit. Then `r` is also left adjoint to `l`: the left adjoint of
`l` and `r` have scalar endomorphisms and a nonzero 2-morphism between them.

## Main results

* `HigherFusion.Reduction.nonempty_adjunction_symm`: the two-sided adjoint.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {a b : D}

section Transpose

variable {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g)

/-- Transposing on the right along the unit is injective. -/
theorem transpose_right_unit {h : b ⟶ a} (x : g ⟶ h) :
    (ρ_ g).inv ≫ g ◁ (adj.unit ≫ f ◁ x) ⊗≫ adj.counit ▷ h ≫ (λ_ h).hom = x := by
  calc _ = (ρ_ g).inv ≫ g ◁ adj.unit ⊗≫ ((g ≫ f) ◁ x ≫ adj.counit ▷ h) ≫ (λ_ h).hom := by
        bicategory
    _ = (ρ_ g).inv ≫ rightZigzag adj.unit adj.counit ≫ 𝟙 b ◁ x ≫ (λ_ h).hom := by
        rw [whisker_exchange]; unfold rightZigzag; bicategory
    _ = _ := by rw [adj.right_triangle]; simp

/-- Transposing on the right along the unit is surjective. -/
theorem unit_transpose_right {h : b ⟶ a} (s : 𝟙 a ⟶ f ≫ h) :
    adj.unit ≫ f ◁ ((ρ_ g).inv ≫ g ◁ s ⊗≫ adj.counit ▷ h ≫ (λ_ h).hom) = s := by
  calc _ = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (f ≫ g) ◁ s) ⊗≫ f ◁ adj.counit ▷ h ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ s ⊗≫ leftZigzag adj.unit adj.counit ▷ h ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; unfold leftZigzag; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- Transposing on the left along the unit is injective. -/
theorem transpose_left_unit {h : a ⟶ b} (x : f ⟶ h) :
    (λ_ f).inv ≫ (adj.unit ≫ x ▷ g) ▷ f ⊗≫ h ◁ adj.counit ≫ (ρ_ h).hom = x := by
  calc _ = (λ_ f).inv ≫ adj.unit ▷ f ⊗≫ (x ▷ (g ≫ f) ≫ h ◁ adj.counit) ≫ (ρ_ h).hom := by
        bicategory
    _ = (λ_ f).inv ≫ leftZigzag adj.unit adj.counit ≫ x ▷ 𝟙 b ≫ (ρ_ h).hom := by
        rw [← whisker_exchange]; unfold leftZigzag; bicategory
    _ = _ := by rw [adj.left_triangle]; simp

end Transpose

variable {k : Type w₀} [Field k] [∀ p q : D, Preadditive (p ⟶ q)]
  [∀ p q : D, Linear k (p ⟶ q)] [LocallyLinear k D]

section Scalars

variable {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g)

/-- The right adjoint has scalar endomorphisms when the unit spans. -/
theorem exists_smul_id_right (h : ∀ s : 𝟙 a ⟶ f ≫ g, ∃ c : k, s = c • adj.unit) (x : g ⟶ g) :
    ∃ c : k, x = c • 𝟙 g := by
  obtain ⟨c, hc⟩ := h (adj.unit ≫ f ◁ x)
  refine ⟨c, (transpose_right_unit adj x).symm.trans (Eq.trans ?_
    (transpose_right_unit adj (c • 𝟙 g)))⟩
  rw [LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id, Linear.comp_smul,
    Category.comp_id, hc]

/-- The left adjoint has scalar endomorphisms when the unit spans. -/
theorem exists_smul_id_left (h : ∀ s : 𝟙 a ⟶ f ≫ g, ∃ c : k, s = c • adj.unit) (x : f ⟶ f) :
    ∃ c : k, x = c • 𝟙 f := by
  obtain ⟨c, hc⟩ := h (adj.unit ≫ x ▷ g)
  refine ⟨c, (transpose_left_unit adj x).symm.trans (Eq.trans ?_
    (transpose_left_unit adj (c • 𝟙 f)))⟩
  rw [LocallyLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul, Category.comp_id, hc]

/-- The unit spans when the right adjoint has scalar endomorphisms. -/
theorem unit_spans (h : ∀ x : g ⟶ g, ∃ c : k, x = c • 𝟙 g) (s : 𝟙 a ⟶ f ≫ g) :
    ∃ c : k, s = c • adj.unit := by
  obtain ⟨c, hc⟩ := h ((ρ_ g).inv ≫ g ◁ s ⊗≫ adj.counit ▷ g ≫ (λ_ g).hom)
  refine ⟨c, (unit_transpose_right adj s).symm.trans ?_⟩
  rw [hc, LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id, Linear.comp_smul,
    Category.comp_id]

end Scalars

/-- **When the unit of `l ⊣ r` is nonzero and spans, `r` is left adjoint to `l`.** -/
theorem nonempty_adjunction_symm (hC : IsFiniteSemisimpleTwoCategory D k) {l : a ⟶ b}
    {r : b ⟶ a} (adj : Bicategory.Adjunction l r) (hu : adj.unit ≠ 0)
    (h : ∀ s : 𝟙 a ⟶ l ≫ r, ∃ c : k, s = c • adj.unit) :
    Nonempty (Bicategory.Adjunction r l) := by
  obtain ⟨L, ⟨adjL⟩⟩ := (hC.hasAdjoints l).2
  have hl := exists_smul_id_left adj h
  have hr := exists_smul_id_right adj h
  have hL := exists_smul_id_left adjL (unit_spans adjL hl)
  have hcounit : adjL.counit ≠ 0 := fun h0 => hu <| by
    have hl0 : (𝟙 l : l ⟶ l) = 0 := by
      rw [← transpose_right_unit adjL (𝟙 l), h0]
      simp [bicategoricalComp, LocallyLinear.zero_whiskerRight (k := k)]
    have : (𝟙 (l ≫ r) : l ≫ r ⟶ l ≫ r) = 0 := by
      rw [← id_whiskerRight, hl0, LocallyLinear.zero_whiskerRight (k := k)]
    rw [← Category.comp_id adj.unit, this, comp_zero]
  obtain ⟨g, hg⟩ := (hC.isFiniteSemisimple a a).exists_regular adjL.counit
  have hg0 : g ≠ 0 := fun h0 => hcounit <| by
    rw [← hg, h0, zero_comp, comp_zero]
  let t : r ⟶ L := (ρ_ r).inv ≫ r ◁ g ⊗≫ adj.counit ▷ L ≫ (λ_ L).hom
  have ht : t ≠ 0 := fun h0 => hg0 <| by
    rw [← unit_transpose_right adj g]
    change adj.unit ≫ l ◁ t = 0
    rw [h0, LocallyLinear.whiskerLeft_zero (k := k), comp_zero]
  have : IsIso t := SemisimpleAbelian.isIso_of_regular_of_scalar k
    (fun f => (hC.isFiniteSemisimple b a).exists_regular f) hr hL t ht
  exact ⟨adjL.ofIsoLeft (asIso t).symm⟩

end HigherFusion.Reduction
