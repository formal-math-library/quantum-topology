import Canon.Lemmas.IntegralTransform.SelfDual
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Integral kernels

For a sheaf theory with pushforwards, base change and invertible exterior products, a kernel on
`X ⊗ Z` acts on `F X` by pulling back along the first projection, multiplying with the kernel and
pushing forward along the second projection.  We prove that this action is universal: maps
`F X ⊗ A ⟶ F Z` are in bijection with maps `A ⟶ F (X ⊗ Z)`, and every internal hom out of `F X`
into `F Z` is isomorphic to `F (X ⊗ Z)` through this action.  Both statements are natural in the
target.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite MonoidalClosed

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F)

namespace PushPull

/-- The action of kernels: pull back along the first projection, multiply with the kernel and
push forward along the second projection.  The first two steps are pullback of the exterior
product along the graph of the first projection. -/
def transform (X Z : S) : F.obj (op X) ⊗ F.obj (op (X ⊗ Z)) ⟶ F.obj (op Z) :=
  (box F X (X ⊗ Z)).hom ≫ F.map (lift (fst X Z) (𝟙 (X ⊗ Z))).op ≫ P.push (snd X Z)

/-- The integral transform is contraction with the pairing of self-duality. -/
theorem transform_eq (X Z : S) :
    F.obj (op X) ◁ (box F X Z).inv ≫ (α_ _ _ _).inv ≫ P.pairing X ▷ F.obj (op Z) ≫
      (λ_ (F.obj (op Z))).hom = P.transform X Z := by
  have h : P.pairing X ▷ F.obj (op Z) ≫ (λ_ (F.obj (op Z))).hom =
      (box F X X).hom ▷ F.obj (op Z) ≫ (box F (X ⊗ X) Z).hom ≫
        F.map (lift (𝟙 X) (𝟙 X) ▷ Z).op ≫ P.push (snd X Z) := by
    rw [← whiskerRight_toUnit_comp_leftUnitor_hom X Z, P.push_comp, P.push_iso (λ_ Z),
      ← box_point_left]
    simp only [pairing, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    rw [reassoc_of% P.push_box_right (toUnit X) Z, pull_box_right_assoc]
  rw [h, ← reassoc_of% box_assoc X X Z, whiskerLeft_inv_hom_assoc, transform]
  simp only [← F.map_comp_assoc, ← op_comp]
  congr 4
  ext <;> simp

/-- Maps out of `F X ⊗ A` into `F Z` are the same as kernels parametrised by `A`. -/
def kernelEquiv (X Z : S) (A : C) :
    (A ⟶ F.obj (op (X ⊗ Z))) ≃ (F.obj (op X) ⊗ A ⟶ F.obj (op Z)) :=
  letI := P.selfDual X
  ((box F X Z).symm.homToEquiv).trans
    (tensorLeftHomEquiv A (F.obj (op X)) (F.obj (op X)) (F.obj (op Z))).symm

/-- The bijection of kernels with maps is given by the integral transform. -/
theorem kernelEquiv_apply (X Z : S) (A : C) (k : A ⟶ F.obj (op (X ⊗ Z))) :
    P.kernelEquiv X Z A k = F.obj (op X) ◁ k ≫ P.transform X Z := by
  let := P.selfDual X
  change F.obj (op X) ◁ (k ≫ (box F X Z).inv) ≫ (α_ _ _ _).inv ≫
      P.pairing X ▷ F.obj (op Z) ≫ (λ_ (F.obj (op Z))).hom = _
  rw [whiskerLeft_comp, Category.assoc, transform_eq]

/-- The integral transform is universal: it represents the maps out of `F X` into `F Z`. -/
theorem bijective_transform (X Z : S) (A : C) :
    Function.Bijective fun k : A ⟶ F.obj (op (X ⊗ Z)) =>
      F.obj (op X) ◁ k ≫ P.transform X Z := by
  convert (P.kernelEquiv X Z A).bijective using 1
  exact funext fun k => (P.kernelEquiv_apply X Z A k).symm

/-- Every internal hom out of `F X` into `F Z` is `F (X ⊗ Z)`, compatibly with evaluation. -/
theorem isIso_curry_transform (X Z : S) [Closed (F.obj (op X))] :
    IsIso (curry (P.transform X Z)) := by
  obtain ⟨j, hj⟩ := (P.bijective_transform X Z _).2
    ((ihom.ev (F.obj (op X))).app (F.obj (op Z)))
  dsimp only at hj
  refine ⟨j, ?_, ?_⟩
  · apply (P.bijective_transform X Z _).1
    simp only [whiskerLeft_comp, Category.assoc, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    rw [hj, ← uncurry_eq, uncurry_curry]
  · rw [← curry_natural_left, hj, ← uncurry_id_eq_ev, curry_uncurry]

/-- The integral transform commutes with pushforward in the target. -/
theorem transform_push {Z Z' : S} (X : S) (f : Z ⟶ Z') :
    F.obj (op X) ◁ P.push (X ◁ f) ≫ P.transform X Z' = P.transform X Z ≫ P.push f := by
  have hp : IsPullback (lift (fst X Z) (𝟙 (X ⊗ Z))) (X ◁ f) (X ◁ (X ◁ f))
      (lift (fst X Z') (𝟙 (X ⊗ Z'))) := by
    have heq : lift (fst X Z) (𝟙 (X ⊗ Z)) ≫ X ◁ (X ◁ f) =
        (X ◁ f) ≫ lift (fst X Z') (𝟙 (X ⊗ Z')) := by ext <;> simp
    refine ⟨⟨heq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd X (X ⊗ Z)) ?_ ?_ ?_⟩⟩
    · intro s
      have h₁ := congrArg (fun t => t ≫ fst _ _) s.condition
      have h₂ := congrArg (fun t => t ≫ snd _ _ ≫ fst _ _) s.condition
      simp at h₁ h₂
      ext <;> simp [h₁, h₂]
    · intro s
      have h₁ := congrArg (fun t => t ≫ snd _ _) s.condition
      simp at h₁
      simp [h₁]
    · intro s m hm _
      simp [← hm]
  simp only [transform, Category.assoc]
  rw [reassoc_of% P.push_box_left (X ◁ f) X, reassoc_of% P.baseChange hp, ← P.push_comp,
    ← P.push_comp]
  simp

/-- The integral transform commutes with pullback in the target. -/
theorem transform_pull {Z Z' : S} (X : S) (f : Z ⟶ Z') :
    F.obj (op X) ◁ F.map (X ◁ f).op ≫ P.transform X Z = P.transform X Z' ≫ F.map f.op := by
  have hp : IsPullback (X ◁ f) (snd X Z) (snd X Z') f := by
    have heq : (X ◁ f) ≫ snd X Z' = snd X Z ≫ f := by simp
    refine ⟨⟨heq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst X Z') s.snd) ?_ ?_ ?_⟩⟩
    · intro s
      ext <;> simp [s.condition]
    · intro s; simp
    · intro s m hm hm'
      ext <;> simp [← hm, ← hm']
  simp only [transform, Category.assoc]
  rw [P.baseChange hp, pull_box_left_assoc]
  simp only [← F.map_comp_assoc, ← op_comp]
  congr 4
  ext <;> simp

end PushPull

end IntegralTransform
