/-
Turned patterns with strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnWeights

/-!
# Turned patterns with strands

If the coupons of a turned pattern satisfy its identity in `C_A`, their labels with strands satisfy
it in `C`, for one choice of the powers of `ψ` at their edges.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.turnedThree_strandVertex`, `turnedBackThree_strandVertex`: the
  vertices with strands, with nested turns.
* `FurtherTheorems.GeneralisedOrbifolds.isTurned_strandPoint`, `isTurnedBack_strandPoint`: the points
  with strands.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

section Vertices

variable [IsIdempotentComplete C] {A B E F G Q R S V Z : D.CrossingObject} (i : Fin 2)

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- **Vertices with strands of a turned pattern**: the identity of `C_A` gives one of `C`, up to the
weight of a region. -/
theorem turnedThree_strandVertex {f₁ : E ⊗ Z ⟶ G ⊗ R} {f₃ : G ⊗ S ⟶ A ⊗ F} {f₄ : F ⊗ Q ⟶ B ⊗ Z}
    {f₅ : S ⊗ Q ⟶ R ⊗ V} {f₆ : E ⊗ V ⟶ A ⊗ B}
    (h : IsTurned (orbifoldTwist D) (decide (i = 0)) f₁ f₃ f₄ f₅ f₆) :
    turnedThree (decide (i = 0)) (nestedCapRight (strandCapRight R) (lineCapRight D))
        (nestedCup (strandCup Z) (lineCup D)) (nestedCapRight (strandCapRight Z) (lineCapRight D))
        (nestedCup (strandCup Q) (lineCup D)) (strandVertex i f₁) (strandVertex i.rev f₃)
        (strandVertex i.rev f₄) =
      (E.X ⊗ D.T) ◁ (((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ (R.Xᘁ : C)) ▷ (S.X ⊗ D.T) ≫
        turnedTwo (nestedCap (strandCap R) (lineCap D)) (nestedCup (strandCup Q) (lineCup D))
          (strandVertex i f₅) (strandVertex i.rev f₆) := by
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  obtain ⟨Φ, h₃, h₂⟩ := exists_turned i A B E Q R S
  have e₃ := h₃ f₁ f₃ f₄
  have e₂ := h₂ f₅ f₆
  simp only [crossedStrandVertex, bentStrandVertex, hd] at e₃ e₂
  rw [IsTurned, turnedThree_eq, turnedTwo_eq, Iso.inv_comp_eq] at h
  have hΦ : crossedMorphism i f₁ ▷ S ≫ (α_ G (Zᘁ : D.CrossingObject) S).hom ≫
      G ◁ (crossLeftwards (decide (i = 0)) S (Zᘁ : D.CrossingObject)).hom ≫
      (α_ G S (Zᘁ : D.CrossingObject)).inv ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
      (α_ A F (Zᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
      (α_ A B (Qᘁ : D.CrossingObject)).inv =
    ((α_ E (Rᘁ : D.CrossingObject) S).hom ≫ E ◁ bentMorphism f₅ ≫
          (α_ E V (Qᘁ : D.CrossingObject)).inv) ≫ f₆ ▷ (Qᘁ : D.CrossingObject) := by
    simp only [crossedMorphism, bentMorphism, hd]
    have h' := congrArg (· ≫ (α_ A B (Qᘁ : D.CrossingObject)).inv) h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  rw [hΦ, ← e₂] at e₃
  refine Eq.trans (by rw [turnedThree]; monoidal) (e₃.trans (by rw [turnedTwo]; monoidal))

/-- **Vertices with strands of a turned pattern, the other way up.** -/
theorem turnedBackThree_strandVertex [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    {f₄ : B ⊗ Z ⟶ F ⊗ Q} {f₃ : A ⊗ F ⟶ G ⊗ S} {f₁ : G ⊗ R ⟶ E ⊗ Z} {f₆ : A ⊗ B ⟶ E ⊗ V}
    {f₅ : R ⊗ V ⟶ S ⊗ Q} (h : IsTurnedBack (orbifoldTwist D) (decide (i = 0)) f₄ f₃ f₁ f₆ f₅) :
    turnedBackThree (decide (i = 0)) (nestedCapRight (strandCapRight Q) (lineCapRight D))
        (nestedCup (strandCup Z) (lineCup D)) (nestedCapRight (strandCapRight Z) (lineCapRight D))
        (nestedCup (strandCup R) (lineCup D)) (strandVertex i.rev f₄) (strandVertex i.rev f₃)
        (strandVertex i f₁) =
      (A.X ⊗ D.T) ◁ (B.X ⊗ D.T) ◁ (((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ) ▷ (Q.Xᘁ : C)) ≫
        turnedBackTwo (nestedCapRight (strandCapRight Q) (lineCapRight D))
          (nestedCup (lineCupRight D) (strandCupRight R)) (strandVertex i.rev f₆)
          (strandVertex i f₅) := by
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  obtain ⟨Φ, h₃, h₂⟩ := exists_turned_opposite i A B E Q R S hD
  have e₃ := h₃ f₄ f₃ f₁
  have e₂ := h₂ f₆ f₅
  simp only [crossedStrandVertex, bentStrandVertexBar, hd] at e₃ e₂
  rw [IsTurnedBack, turnedBackThree_eq, turnedBackTwo_eq] at h
  have hΦ : ((α_ A B (Qᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
        (α_ A F (Zᘁ : D.CrossingObject)).inv) ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
        (α_ G S (Zᘁ : D.CrossingObject)).hom ≫
        G ◁ (crossLeftwards (decide (i = 0)) (Zᘁ : D.CrossingObject) S).hom ≫
        (α_ G (Zᘁ : D.CrossingObject) S).inv ≫ crossedMorphism i f₁ ▷ S =
      f₆ ▷ (Qᘁ : D.CrossingObject) ≫ (α_ E V (Qᘁ : D.CrossingObject)).hom ≫
        E ◁ bentMorphismBar f₅ ≫ (α_ E (Rᘁ : D.CrossingObject) S).inv := by
    simp only [crossedMorphism, bentMorphismBar, hd]
    have h' := congrArg (fun x => (α_ A B (Qᘁ : D.CrossingObject)).hom ≫ x ≫
      (α_ E (Rᘁ : D.CrossingObject) S).inv) h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'
  rw [hΦ, ← e₂] at e₃
  refine Eq.trans (by rw [turnedBackThree]; monoidal) (e₃.trans (by rw [turnedBackTwo]; monoidal))

omit [IsIdempotentComplete C] in
/-- The cap of a line with a strand, with a weight on the strand. -/
theorem turnWeight_cap_weight (w : D.T ⟶ D.T) :
    ((rightDualTensorIso R.X D.T).inv ⊗ₘ (turnWeight R).inv ≫ R.X ◁ w) ≫
        ε_ (R.X ⊗ D.T) ((R.X ⊗ D.T)ᘁ : C) =
      (wᘁ ▷ (R.Xᘁ : C)) ▷ (R.X ⊗ D.T) ≫ nestedCap (strandCap R) (lineCap D) := by
  rw [← turnWeight_cap, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
    ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv, comp_whiskerRight_assoc,
    whisker_exchange_assoc]

/-- **The identity of a turned pattern with strands.** -/
theorem isTurned_strandPoint (ov : Bool) {f₁ : E ⊗ Z ⟶ G ⊗ R} {f₃ : G ⊗ S ⟶ A ⊗ F}
    {f₄ : F ⊗ Q ⟶ B ⊗ Z} {f₅ : S ⊗ Q ⟶ R ⊗ V} {f₆ : E ⊗ V ⟶ A ⊗ B}
    (h : IsTurned (orbifoldTwist D) ov f₁ f₃ f₄ f₅ f₆) :
    IsTurned θ ov (strandPoint f₁ ov fun x y => closedExponent x y)
      (strandPoint f₃ (!ov) fun x y => vertexExponent x y)
      (strandPoint f₄ (!ov) fun x y => closedExponent x y)
      (strandPoint f₅ ov fun x y => bentExponent ov x y)
      (strandPoint f₆ (!ov) fun x y => vertexExponent x y) := by
  obtain ⟨i, hi, hi'⟩ :
      ∃ i : Fin 2, (if ov then 0 else 1) = i ∧ (if !ov then 0 else 1) = i.rev := by
    cases ov
    exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
  have hd : decide (i = 0) = ov := by subst hi; cases ov <;> rfl
  have k := turnedThree_strandVertex i (by rwa [hd])
  have hid (X Y X' Y' : C) (g : X ⊗ Y ⟶ X' ⊗ Y') : (𝟙 X ⊗ₘ 𝟙 Y) ≫ g = g ≫ (𝟙 X' ⊗ₘ 𝟙 Y') := by
    rw [id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.comp_id]
  have k₃ := turnedThree_map ov (turnWeight_capRight R) (turnWeight_cup Z) (turnWeight_capRight Z)
    (turnWeight_cup Q) (turnWeight_closedExponent f₁ ov)
    (hid _ _ _ _ (strandPoint f₃ (!ov) fun x y => vertexExponent x y))
    (turnWeight_closedExponent f₄ (!ov))
  have k₂ := turnedTwo_map (turnWeight_cap_weight _) (turnWeight_cup Q)
    (turnWeight_bentExponent f₅ ov)
    (hid _ _ _ _ (strandPoint f₆ (!ov) fun x y => vertexExponent x y))
  rw [hd] at k
  have k' := turnedTwo_map (eR₂ := nestedCap (strandCap R) (lineCap D))
    (r' := (D.weightAt i ≫ D.weightAt i)ᘁ ▷ (R.Xᘁ : C)) (r := 𝟙 (R.X ⊗ D.T)) rfl
    (cQ := nestedCup (strandCup Q) (lineCup D)) (q := 𝟙 _) (q' := 𝟙 _) rfl
    (hid _ _ _ _ (strandVertex i f₅)) (hid _ _ _ _ (strandVertex i.rev f₆))
  simp only [id_tensorHom_id, Category.comp_id] at k'
  rw [tensorHom_id, id_tensorHom, tensorHom_id] at k'
  simp only [strandPoint_vertexExponent, hi, hi'] at k₃ k₂ ⊢
  rw [IsTurned, ← cancel_epi (𝟙 _ ⊗ₘ ((rightDualTensorIso R.X D.T).inv ⊗ₘ 𝟙 _)), k₃, k₂, k, k']

omit [IsIdempotentComplete C] in
/-- The cap of a line with a strand on the right, with a weight on the strand. -/
theorem turnWeight_capRight_weight (w : D.T ⟶ D.T) :
    ((turnWeight Q).hom ≫ Q.X ◁ w ⊗ₘ (rightDualTensorIso Q.X D.T).inv) ≫
        evaluationTwisted θ (Q.X ⊗ D.T) =
      (Q.X ⊗ D.T) ◁ (wᘁ ▷ (Q.Xᘁ : C)) ≫ nestedCapRight (strandCapRight Q) (lineCapRight D) := by
  rw [← turnWeight_capRight, MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def',
    comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
    whiskerRight_evaluationTwisted, ← MonoidalCategory.whiskerLeft_comp_assoc,
    rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv,
    MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]

/-- **The identity of a turned pattern with strands, the other way up.** -/
theorem isTurnedBack_strandPoint [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (ov : Bool) {f₄ : B ⊗ Z ⟶ F ⊗ Q} {f₃ : A ⊗ F ⟶ G ⊗ S} {f₁ : G ⊗ R ⟶ E ⊗ Z}
    {f₆ : A ⊗ B ⟶ E ⊗ V} {f₅ : R ⊗ V ⟶ S ⊗ Q}
    (h : IsTurnedBack (orbifoldTwist D) ov f₄ f₃ f₁ f₆ f₅) :
    IsTurnedBack θ ov (strandPoint f₄ (!ov) fun x y => closedExponent x y)
      (strandPoint f₃ (!ov) fun x y => vertexExponent x y)
      (strandPoint f₁ ov fun x y => closedExponent x y)
      (strandPoint f₆ (!ov) fun x y => vertexExponent x y)
      (strandPoint f₅ ov fun x y => bentExponent (!ov) x y) := by
  obtain ⟨i, hi, hi', hi''⟩ : ∃ i : Fin 2, (if ov then 0 else 1) = i ∧
      (if !ov then 0 else 1) = i.rev ∧ (if ov then 1 else 0) = i.rev := by
    cases ov
    exacts [⟨1, rfl, rfl, rfl⟩, ⟨0, rfl, rfl, rfl⟩]
  have hd : decide (i = 0) = ov := by subst hi; cases ov <;> rfl
  have k := turnedBackThree_strandVertex i hD (by rwa [hd])
  have hid (X Y X' Y' : C) (g : X ⊗ Y ⟶ X' ⊗ Y') : (𝟙 X ⊗ₘ 𝟙 Y) ≫ g = g ≫ (𝟙 X' ⊗ₘ 𝟙 Y') := by
    rw [id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.comp_id]
  have k₃ := turnedBackThree_map ov (turnWeight_capRight Q) (turnWeight_cup Z)
    (turnWeight_capRight Z) (turnWeight_cup R) (turnWeight_closedExponent f₄ (!ov))
    (hid _ _ _ _ (strandPoint f₃ (!ov) fun x y => vertexExponent x y))
    (turnWeight_closedExponent f₁ ov)
  have k₂ := turnedBackTwo_map (turnWeight_capRight_weight _) (turnWeight_cupRight R)
    (hid _ _ _ _ (strandPoint f₆ (!ov) fun x y => vertexExponent x y))
    (turnWeight_bentExponent_not f₅ ov)
  rw [hd] at k
  have k' := turnedBackTwo_map (eQ₂ := nestedCapRight (strandCapRight Q) (lineCapRight D))
    (q' := (D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ ▷ (Q.Xᘁ : C)) (q := 𝟙 (Q.X ⊗ D.T)) rfl
    (cR := nestedCup (lineCupRight D) (strandCupRight R)) (r := 𝟙 _) (r' := 𝟙 _) rfl
    (hid _ _ _ _ (strandVertex i.rev f₆)) (hid _ _ _ _ (strandVertex i f₅))
  simp only [id_tensorHom_id, Category.comp_id] at k'
  rw [id_tensorHom, id_tensorHom, id_tensorHom] at k'
  simp only [strandPoint_vertexExponent, hi, hi', hi''] at k₃ k₂ ⊢
  rw [IsTurnedBack, ← cancel_epi (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (rightDualTensorIso Q.X D.T).inv)), k₃, k₂, k, k']

end Vertices

end FurtherTheorems.GeneralisedOrbifolds
