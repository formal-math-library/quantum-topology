/-
Simple colours for the common face of the cells of `{0, 1}` and of `{3, 4}`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Reduction
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedBalls

/-!
# Simple colours for the patterns `{0, 1}` and `{3, 4}`

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasReduction_zeroOne`,
  `FurtherTheorems.GeneralisedOrbifolds.hasReduction_threeFour`: the colour of the common face can be
  exchanged for simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.MoveBall (triangleColours)

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B E Q Q' R R' S V V' : C}

/-- A map of the line between the two coupons of a turned pattern belongs to either. -/
theorem turnedTwo_whiskerLeft (eR : R' ⊗ R ⟶ 𝟙_ C) (cQ : 𝟙_ C ⟶ Q ⊗ Q') (f₅ : S ⊗ Q ⟶ R ⊗ V)
    (p : V ⟶ V') (f₆ : E ⊗ V' ⟶ A ⊗ B) :
    turnedTwo eR cQ (f₅ ≫ R ◁ p) f₆ = turnedTwo eR cQ f₅ (E ◁ p ≫ f₆) := by
  simpa using turnedTwo_map (eR := eR) (eR₂ := eR) (cQ := cQ) (cQ₂ := cQ) (f₅ := f₅)
    (g₅ := f₅ ≫ R ◁ p) (f₆ := E ◁ p ≫ f₆) (g₆ := f₆) (a := 𝟙 A) (b := 𝟙 B) (e := 𝟙 E) (q := 𝟙 Q)
    (r := 𝟙 R) (s := 𝟙 S) (v := p) (q' := 𝟙 Q') (r' := 𝟙 R') (by simp) (by simp) (by simp) (by simp)

end Lines

/-- The colour of the common face of the tetrahedra of `{0, 1}` is at no other tetrahedron. -/
theorem eq_of_notMem_zeroOne {C : Type u} {β : Type*} (a b e f g q s t v v' z : C)
    (x₀ x₁ x₂ x₃ x₄ y₀ y₁ : β) {c : Fin 5} (hc : c ∉ ({0, 1} : Finset (Fin 5))) :
    triangleColours a b e f g q s t v z c = triangleColours a b e f g q s t v' z c ∧
      (![x₀, x₁, x₂, x₃, x₄] : Fin 5 → β) c = (![y₀, y₁, x₂, x₃, x₄] : Fin 5 → β) c := by
  obtain rfl | rfl | rfl : c = 2 ∨ c = 3 ∨ c = 4 := by
    revert c
    decide
  exacts [⟨.trans (b := ![s, a, g, f]) rfl rfl, .trans (b := x₂) rfl rfl⟩,
    ⟨.trans (b := ![t, e, g, z]) rfl rfl, .trans (b := x₃) rfl rfl⟩,
    ⟨.trans (b := ![q, b, f, z]) rfl rfl, .trans (b := x₄) rfl rfl⟩]

/-- The colour of the common face of the tetrahedra of `{3, 4}` is at no other tetrahedron. -/
theorem eq_of_notMem_threeFour {C : Type u} {β : Type*} (a b e f g q s t v z z' : C)
    (x₀ x₁ x₂ x₃ x₄ y₃ y₄ : β) {c : Fin 5} (hc : c ∉ ({3, 4} : Finset (Fin 5))) :
    triangleColours a b e f g q s t v z c = triangleColours a b e f g q s t v z' c ∧
      (![x₀, x₁, x₂, x₃, x₄] : Fin 5 → β) c = (![x₀, x₁, x₂, y₃, y₄] : Fin 5 → β) c := by
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by
    revert c
    decide
  exacts [⟨.trans (b := ![v, s, t, q]) rfl rfl, .trans (b := x₀) rfl rfl⟩,
    ⟨.trans (b := ![v, a, e, b]) rfl rfl, .trans (b := x₁) rfl rfl⟩,
    ⟨.trans (b := ![s, a, g, f]) rfl rfl, .trans (b := x₂) rfl rfl⟩]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **The common face of the cells of `{0, 1}` can have a simple colour.** -/
theorem hasReduction_zeroOne (hθ : TensorCat.IsRibbon θ)
    (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
    (hdec : ∀ X : D.CrossingObject, Nonempty
      (Semisimple.Decomposition (fun a : TensorCat.SimpleClass D.CrossingObject => a.out) X)) :
    HasReduction hθ hθ' true 0 1 := by
  refine ⟨zeroOneBall, fun X g₀ h => ?_⟩
  obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
  have h0 : X 0 = ![v, s, t, q] := hX 0 (by decide)
  have h1 : X 1 = ![v, a, e, b] := hX 1 (by decide)
  obtain ⟨u₁ : s ⊗ q ⟶ t ⊗ v, k0⟩ := h.exists_eq (l := 0) (by decide) h0
  obtain ⟨u₂ : e ⊗ v ⟶ a ⊗ b, k1⟩ := h.exists_eq (l := 1) (by decide) h1
  obtain ⟨t₁, t₃, ht⟩ := exists_isTurned_of_two (A := a) (B := b) (E := e) (Q := q) (R := t) s
    false hθ'
  obtain ⟨E⟩ := hdec v
  refine ⟨E.n, s ⊗ q, t ⊗ v, fun i => u₁ ≫ t ◁ (E.π i ≫ E.ι i), ?_, fun i => ?_⟩
  · rw [k0, ← Preadditive.comp_sum, ← whiskerLeft_sum, E.total, whiskerLeft_id, Category.comp_id]
    rfl
  have h' := ht (u₁ ≫ t ◁ E.π i) (e ◁ E.ι i ≫ u₂)
  rw [← turnedTwo_whiskerLeft, Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h'
  refine ⟨_, _, _, _, E.idx i, isStrandValue_zeroOne hθ hθ' (ht _ u₂),
    isStrandValue_zeroOne hθ hθ' h',
    fun c hc => eq_of_notMem_zeroOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc, h0.symm, h1.symm,
    rfl, k1.symm, ?_, ?_⟩
  · rw [h0, show place 0 1 = 0 by decide]
    funext j
    fin_cases j <;> rfl
  · rw [h1, show place 1 0 = 0 by decide]
    funext j
    fin_cases j <;> rfl

/-- **The common face of the cells of `{3, 4}` can have a simple colour.** -/
theorem hasReduction_threeFour (hθ : TensorCat.IsRibbon θ)
    (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
    (hdec : ∀ X : D.CrossingObject, Nonempty
      (Semisimple.Decomposition (fun a : TensorCat.SimpleClass D.CrossingObject => a.out) X)) :
    HasReduction hθ hθ' false 3 4 := by
  refine ⟨threeFourBallMirror, fun X g₀ h => ?_⟩
  obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
  have h3 : X 3 = ![t, e, g, z] := hX 3 (by decide)
  have h4 : X 4 = ![q, b, f, z] := hX 4 (by decide)
  obtain ⟨u₂ : e ⊗ z ⟶ g ⊗ t, k3⟩ := h.exists_eq (l := 3) (by decide) h3
  obtain ⟨u₁ : f ⊗ q ⟶ b ⊗ z, k4⟩ := h.exists_eq (l := 4) (by decide) h4
  obtain ⟨t₁, t₃, ht⟩ := exists_isTurned_of_two (A := g) (B := t) (E := e) (Q := q) (R := b) f
    true hθ'
  obtain ⟨E⟩ := hdec z
  refine ⟨E.n, e ⊗ z, g ⊗ t, fun i => e ◁ (E.π i ≫ E.ι i) ≫ u₂, ?_, fun i => ?_⟩
  · rw [k3, ← Preadditive.sum_comp, ← whiskerLeft_sum, E.total, whiskerLeft_id, Category.id_comp]
    rfl
  have h' := ht (u₁ ≫ b ◁ E.π i) (e ◁ E.ι i ≫ u₂)
  rw [turnedTwo_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc] at h'
  refine ⟨_, _, _, _, E.idx i, isStrandValue_threeFour_opposite hθ hθ' (ht u₁ _),
    isStrandValue_threeFour_opposite hθ hθ' h',
    fun c hc => eq_of_notMem_threeFour _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc, h3.symm, h4.symm,
    rfl, k4.symm, ?_, ?_⟩
  · rw [h3, show place 3 4 = 3 by decide]
    funext j
    fin_cases j <;> rfl
  · rw [h4, show place 4 3 = 3 by decide]
    funext j
    fin_cases j <;> rfl

end FurtherTheorems.GeneralisedOrbifolds

end
