import Canon.Lemmas.IntegralTransform.PushPull
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Self-duality from base change

For a sheaf theory with pushforwards, base change and invertible exterior products, every object
`F X` is its own dual: the coevaluation is pullback to `X` followed by pushforward along the
diagonal, and the evaluation is pullback along the diagonal followed by pushforward to the
terminal object.  Hence maps `F X ⊗ A ⟶ F Z` are the same as maps `A ⟶ F (X ⊗ Z)`, the bijection
being the integral transform, which pulls back along the first projection, multiplies with the
kernel and pushes forward along the second projection.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]

/-- The two ways of tripling the diagonal form a cartesian square. -/
theorem isPullback_diagonal_left (X : S) :
    IsPullback (lift (𝟙 X) (𝟙 X)) (lift (𝟙 X) (𝟙 X))
      (X ◁ lift (𝟙 X) (𝟙 X) ≫ (α_ X X X).inv) (lift (𝟙 X) (𝟙 X) ▷ X) := by
  have heq : lift (𝟙 X) (𝟙 X) ≫ X ◁ lift (𝟙 X) (𝟙 X) ≫ (α_ X X X).inv =
      lift (𝟙 X) (𝟙 X) ≫ lift (𝟙 X) (𝟙 X) ▷ X := by
    ext <;> simp
  refine ⟨⟨heq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ fst X X) ?_ ?_ ?_⟩⟩
  · intro s
    have h₂ := congrArg (fun t => t ≫ fst _ _ ≫ snd _ _) s.condition
    have h₁ := congrArg (fun t => t ≫ fst _ _ ≫ fst _ _) s.condition
    simp at h₁ h₂
    ext <;> simp [h₁, h₂]
  · intro s
    have h₁ := congrArg (fun t => t ≫ fst _ _ ≫ fst _ _) s.condition
    have h₂ := congrArg (fun t => t ≫ fst _ _ ≫ snd _ _) s.condition
    have h₃ := congrArg (fun t => t ≫ snd _ _) s.condition
    simp at h₁ h₂ h₃
    ext <;> simp [h₁, ← h₂, ← h₃]
  · intro s m hm _
    simp [← hm]

/-- The mirror image of `isPullback_diagonal_left`. -/
theorem isPullback_diagonal_right (X : S) :
    IsPullback (lift (𝟙 X) (𝟙 X)) (lift (𝟙 X) (𝟙 X))
      (lift (𝟙 X) (𝟙 X) ▷ X ≫ (α_ X X X).hom) (X ◁ lift (𝟙 X) (𝟙 X)) := by
  have heq : lift (𝟙 X) (𝟙 X) ≫ lift (𝟙 X) (𝟙 X) ▷ X ≫ (α_ X X X).hom =
      lift (𝟙 X) (𝟙 X) ≫ X ◁ lift (𝟙 X) (𝟙 X) := by
    ext <;> simp
  refine ⟨⟨heq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd ≫ fst X X) ?_ ?_ ?_⟩⟩
  · intro s
    have h₁ := congrArg (fun t => t ≫ fst _ _) s.condition
    have h₂ := congrArg (fun t => t ≫ snd _ _ ≫ fst _ _) s.condition
    have h₃ := congrArg (fun t => t ≫ snd _ _ ≫ snd _ _) s.condition
    simp at h₁ h₂ h₃
    ext <;> simp [← h₁, h₂, h₃]
  · intro s
    have h₁ := congrArg (fun t => t ≫ fst _ _) s.condition
    have h₂ := congrArg (fun t => t ≫ snd _ _ ≫ fst _ _) s.condition
    simp at h₁ h₂
    ext <;> simp [← h₁, ← h₂]
  · intro s m _ hm
    simp [← hm]

variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F)

namespace PushPull

/-- The unit of self-duality: pullback to `X` followed by pushforward along the diagonal. -/
def unit (X : S) : 𝟙_ C ⟶ F.obj (op X) ⊗ F.obj (op X) :=
  (point F).hom ≫ F.map (toUnit X).op ≫ P.push (lift (𝟙 X) (𝟙 X)) ≫ (box F X X).inv

/-- The pairing of self-duality: pullback along the diagonal followed by pushforward to the
point. -/
def pairing (X : S) : F.obj (op X) ⊗ F.obj (op X) ⟶ 𝟙_ C :=
  (box F X X).hom ≫ F.map (lift (𝟙 X) (𝟙 X)).op ≫ P.push (toUnit X) ≫ (point F).inv

/-- The first triangle identity of self-duality. -/
theorem unit_pairing (X : S) :
    F.obj (op X) ◁ P.unit X ≫ (α_ _ _ _).inv ≫ P.pairing X ▷ F.obj (op X) =
      (ρ_ (F.obj (op X))).hom ≫ (λ_ (F.obj (op X))).inv := by
  have hlast : P.pairing X ▷ F.obj (op X) ≫ (point F).hom ▷ F.obj (op X) ≫ (box F (𝟙_ S) X).hom ≫
      F.map (λ_ X).inv.op =
      (box F X X).hom ▷ F.obj (op X) ≫ (box F (X ⊗ X) X).hom ≫ F.map (lift (𝟙 X) (𝟙 X) ▷ X).op ≫ P.push (toUnit X ▷ X) ≫
        P.push (λ_ X).hom := by
    rw [P.push_iso (λ_ X)]
    simp only [pairing, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    rw [reassoc_of% P.push_box_right (toUnit X) X, pull_box_right_assoc]
  rw [box_point_left] at hlast
  have hfirst : F.obj (op X) ◁ P.unit X ≫ F.obj (op X) ◁ (box F X X).hom ≫ (box F X (X ⊗ X)).hom =
      (ρ_ (F.obj (op X))).hom ≫ F.map (ρ_ X).hom.op ≫ F.map (X ◁ toUnit X).op ≫ P.push (X ◁ lift (𝟙 X) (𝟙 X)) := by
    simp only [unit, whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
    rw [P.push_box_left, pull_box_left_assoc, ← box_point_right X]
    simp only [Category.assoc, pull_inv_hom_assoc]
  rw [← cancel_mono (λ_ (F.obj (op X))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hlast]
  rw [← reassoc_of% box_assoc X X X, reassoc_of% hfirst,
    show F.map (α_ X X X).hom.op = P.push (α_ X X X).inv from (P.push_iso (α_ X X X).symm).symm, ← reassoc_of% P.push_comp, reassoc_of% P.baseChange (isPullback_diagonal_left X)]
  simp only [← F.map_comp_assoc, ← op_comp, ← P.push_comp, Category.assoc]
  have h₁ : lift (𝟙 X) (𝟙 X) ≫ X ◁ toUnit X ≫ (ρ_ X).hom = 𝟙 X := by simp
  have h₂ : lift (𝟙 X) (𝟙 X) ≫ toUnit X ▷ X ≫ (λ_ X).hom = 𝟙 X := by simp
  rw [h₁, h₂, op_id, F.map_id, P.push_id]
  simp

/-- The second triangle identity of self-duality. -/
theorem pairing_unit (X : S) :
    P.unit X ▷ F.obj (op X) ≫ (α_ _ _ _).hom ≫ F.obj (op X) ◁ P.pairing X =
      (λ_ (F.obj (op X))).hom ≫ (ρ_ (F.obj (op X))).inv := by
  have hlast : F.obj (op X) ◁ P.pairing X ≫ F.obj (op X) ◁ (point F).hom ≫ (box F X (𝟙_ S)).hom ≫
      F.map (ρ_ X).inv.op =
      F.obj (op X) ◁ (box F X X).hom ≫ (box F X (X ⊗ X)).hom ≫ F.map (X ◁ lift (𝟙 X) (𝟙 X)).op ≫ P.push (X ◁ toUnit X) ≫
        P.push (ρ_ X).hom := by
    rw [P.push_iso (ρ_ X)]
    simp only [pairing, whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
    rw [reassoc_of% P.push_box_left (toUnit X) X, pull_box_left_assoc]
  rw [box_point_right] at hlast
  have hfirst : P.unit X ▷ F.obj (op X) ≫ (box F X X).hom ▷ F.obj (op X) ≫ (box F (X ⊗ X) X).hom =
      (λ_ (F.obj (op X))).hom ≫ F.map (λ_ X).hom.op ≫ F.map (toUnit X ▷ X).op ≫ P.push (lift (𝟙 X) (𝟙 X) ▷ X) := by
    simp only [unit, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    rw [P.push_box_right, pull_box_right_assoc, ← box_point_left X]
    simp only [Category.assoc, pull_inv_hom_assoc]
  have hassoc : (α_ (F.obj (op X)) (F.obj (op X)) (F.obj (op X))).hom ≫ F.obj (op X) ◁ (box F X X).hom ≫ (box F X (X ⊗ X)).hom =
      (box F X X).hom ▷ F.obj (op X) ≫ (box F (X ⊗ X) X).hom ≫ F.map (α_ X X X).inv.op := by
    rw [← cancel_mono (F.map (α_ X X X).hom.op)]
    simp only [Category.assoc, ← F.map_comp, ← op_comp, Iso.hom_inv_id, op_id, F.map_id,
      Category.comp_id]
    rw [box_assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_mono (ρ_ (F.obj (op X))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hlast]
  rw [reassoc_of% hassoc, reassoc_of% hfirst, ← P.push_iso (α_ X X X),
    ← reassoc_of% P.push_comp, reassoc_of% P.baseChange (isPullback_diagonal_right X)]
  simp only [← F.map_comp_assoc, ← op_comp, ← P.push_comp, Category.assoc]
  have h₁ : lift (𝟙 X) (𝟙 X) ≫ toUnit X ▷ X ≫ (λ_ X).hom = 𝟙 X := by simp
  have h₂ : lift (𝟙 X) (𝟙 X) ≫ X ◁ toUnit X ≫ (ρ_ X).hom = 𝟙 X := by simp
  rw [h₁, h₂, op_id, F.map_id, P.push_id]
  simp

/-- Every `F X` is its own dual. -/
@[implicit_reducible]
def selfDual (X : S) : ExactPairing (F.obj (op X)) (F.obj (op X)) where
  coevaluation' := P.unit X
  evaluation' := P.pairing X
  coevaluation_evaluation' := P.unit_pairing X
  evaluation_coevaluation' := P.pairing_unit X

end PushPull

end IntegralTransform
