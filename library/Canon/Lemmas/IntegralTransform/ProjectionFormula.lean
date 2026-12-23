import Canon.Lemmas.IntegralTransform.PushPull

/-!
# Pointwise products and the projection formula

For a sheaf theory with pushforwards, base change and invertible exterior products, every `F X`
has a pointwise product, pullback along the diagonal of the exterior product.  Pullback is
multiplicative, and pushforward along `f : X ⟶ Z` is linear over `F Z`: this is the projection
formula, which here follows from base change along the graph of `f`.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : Sᵒᵖ ⥤ C} [F.Monoidal]

/-- The graph square of a map is cartesian: the graph `X ⟶ X ⊗ Z` is the pullback of the
diagonal of `Z` along `f ▷ Z`. -/
theorem isPullback_graph {X Z : S} (f : X ⟶ Z) :
    IsPullback (lift (𝟙 X) f) f (f ▷ Z) (lift (𝟙 Z) (𝟙 Z)) := by
  have heq : lift (𝟙 X) f ≫ f ▷ Z = f ≫ lift (𝟙 Z) (𝟙 Z) := by ext <;> simp
  refine ⟨⟨heq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ fst X Z) ?_ ?_ ?_⟩⟩
  · intro s
    have h₁ := congrArg (fun t => t ≫ fst _ _) s.condition
    have h₂ := congrArg (fun t => t ≫ snd _ _) s.condition
    simp at h₁ h₂
    ext <;> simp [h₁, h₂]
  · intro s
    have h₁ := congrArg (fun t => t ≫ fst _ _) s.condition
    simp at h₁
    simp [h₁]
  · intro s m hm _
    simp [← hm]

variable (F) in
/-- The pointwise product on `F X`: exterior product followed by pullback along the diagonal. -/
def product (X : S) : F.obj (op X) ⊗ F.obj (op X) ⟶ F.obj (op X) :=
  (box F X X).hom ≫ F.map (lift (𝟙 X) (𝟙 X)).op

/-- Pullback commutes with the pointwise products. -/
theorem product_pull {X Z : S} (f : X ⟶ Z) :
    product F Z ≫ F.map f.op = (F.map f.op ⊗ₘ F.map f.op) ≫ product F X := by
  simp only [product, tensorHom_def, Category.assoc]
  rw [pull_box_left_assoc, pull_box_right_assoc]
  simp only [← F.map_comp, ← op_comp]
  congr 3
  ext <;> simp

namespace PushPull

variable (P : PushPull F)

/-- The projection formula, first variable: the product of a pushforward with `N` is the
pushforward of the product with the pullback of `N`. -/
theorem projection_right {X Z : S} (f : X ⟶ Z) :
    P.push f ▷ F.obj (op Z) ≫ product F Z =
      F.obj (op X) ◁ F.map f.op ≫ product F X ≫ P.push f := by
  simp only [product, Category.assoc]
  rw [reassoc_of% P.push_box_right f Z, P.baseChange (isPullback_graph f), pull_box_left_assoc,
    ← F.map_comp_assoc, ← op_comp]
  congr 4
  ext <;> simp

/-- The projection formula, second variable. -/
theorem projection_left {X Z : S} (f : X ⟶ Z) :
    F.obj (op Z) ◁ P.push f ≫ product F Z =
      F.map f.op ▷ F.obj (op X) ≫ product F X ≫ P.push f := by
  have hp : IsPullback (lift f (𝟙 X)) f (Z ◁ f) (lift (𝟙 Z) (𝟙 Z)) := by
    have heq : lift f (𝟙 X) ≫ Z ◁ f = f ≫ lift (𝟙 Z) (𝟙 Z) := by ext <;> simp
    refine ⟨⟨heq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd Z X) ?_ ?_ ?_⟩⟩
    · intro s
      have h₁ := congrArg (fun t => t ≫ fst _ _) s.condition
      have h₂ := congrArg (fun t => t ≫ snd _ _) s.condition
      simp at h₁ h₂
      ext <;> simp [h₁, h₂]
    · intro s
      have h₂ := congrArg (fun t => t ≫ snd _ _) s.condition
      simp at h₂
      simp [h₂]
    · intro s m hm _
      simp [← hm]
  simp only [product, Category.assoc]
  rw [reassoc_of% P.push_box_left f Z, P.baseChange hp, pull_box_right_assoc,
    ← F.map_comp_assoc, ← op_comp]
  congr 4
  ext <;> simp

end PushPull

end IntegralTransform
