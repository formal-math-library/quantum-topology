import Canon.Lemmas.LatticeConjectures.Modular.Planar

/-!
# Cutting a chain

A chain on a concatenation of two words is a chain on each with a common gap between them.

## Main results

* `chainAppend`, `chainVec_chainAppend`, `junctionAt_chainAppend`.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool}

variable (T pt) in
/-- A chain on a concatenation is a chain on each part with a common gap. -/
def chainAppend : ∀ (l₁ l₂ : List α) (g h : M),
    (Σ k : M, Chain T pt l₁ g k × Chain T pt l₂ k h) ≃ Chain T pt (l₁ ++ l₂) g h
  | [], _, g, _ =>
    { toFun := fun x => x.2.1.2.symm ▸ x.2.2
      invFun := fun c => ⟨g, ⟨⟨⟩, rfl⟩, c⟩
      left_inv := fun ⟨_, ⟨⟨⟩, hk⟩, c⟩ => by subst hk; rfl
      right_inv := fun _ => rfl }
  | _ :: l₁, l₂, _, h =>
    { toFun := fun ⟨k, ⟨j, φ, c⟩, d⟩ => ⟨j, φ, chainAppend l₁ l₂ j h ⟨k, c, d⟩⟩
      invFun := fun ⟨j, φ, e⟩ =>
        ⟨((chainAppend l₁ l₂ j h).symm e).1, ⟨j, φ, ((chainAppend l₁ l₂ j h).symm e).2.1⟩,
          ((chainAppend l₁ l₂ j h).symm e).2.2⟩
      left_inv := fun ⟨k, ⟨j, φ, c⟩, d⟩ => by
        dsimp only
        rw [Equiv.symm_apply_apply]
      right_inv := fun ⟨j, φ, e⟩ => by simp }

/-- The morphism of a concatenated chain. -/
theorem chainVec_chainAppend : ∀ (l₁ l₂ : List α) (g h k : M) (c : Chain T pt l₁ g k)
    (d : Chain T pt l₂ k h),
    chainVec (chainAppend T pt l₁ l₂ g h ⟨k, c, d⟩) =
      chainVec c ≫ pointsObj T pt l₁ ◁ chainVec d ≫ (α_ _ _ _).inv ≫
        (appendIso (fun a => pointObj T (pt a)) l₁ l₂).inv ▷ simpleObj T h
  | [], l₂, g, h, k, ⟨⟨⟩, hk⟩, d => by
    subst hk
    change chainVec d = (eqToHom rfl ≫ (λ_ (simpleObj T g)).inv) ≫ 𝟙_ T.Obj ◁ chainVec d ≫
      (α_ _ _ _).inv ≫ (λ_ (pointsObj T pt l₂)).hom ▷ simpleObj T h
    simp
  | a :: l₁, l₂, g, h, k, ⟨j, φ, c⟩, d => by
    change chainVec (l := a :: (l₁ ++ l₂))
      (⟨j, φ, chainAppend T pt l₁ l₂ j h ⟨k, c, d⟩⟩ : Chain T pt (a :: (l₁ ++ l₂)) g h) = _
    rw [chainVec, chainVec_chainAppend l₁ l₂ j h k c d]
    change _ = (stepVec φ ≫ pointObj T (pt a) ◁ chainVec c ≫ (α_ _ _ _).inv) ≫
      (pointObj T (pt a) ⊗ pointsObj T pt l₁) ◁ chainVec d ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ pointObj T (pt a) ◁
          (appendIso (fun a => pointObj T (pt a)) l₁ l₂).inv) ▷ simpleObj T h
    simp only [Category.assoc]
    congr 1
    simp only [whiskerLeft_comp, Category.assoc]
    congr 1
    monoidal

section

variable [DecidableEq α]

/-- The junctions of a concatenated chain are those of its parts. -/
theorem junctionAt_chainAppend : ∀ (l₁ l₂ : List α) (g h k : M) (c : Chain T pt l₁ g k)
    (d : Chain T pt l₂ k h) (x : α),
    junctionAt (chainAppend T pt l₁ l₂ g h ⟨k, c, d⟩) x =
      if x ∈ l₁ then junctionAt c x else junctionAt d x
  | [], l₂, g, h, k, ⟨⟨⟩, hk⟩, d, x => by
    subst hk
    rw [if_neg (List.not_mem_nil)]
    rfl
  | a :: l₁, l₂, g, h, k, ⟨j, φ, c⟩, d, x => by
    change (if x = a then some (⟨pt a, g, j, φ⟩ : Junction T)
      else junctionAt (chainAppend T pt l₁ l₂ j h ⟨k, c, d⟩) x) = _
    rw [junctionAt_chainAppend l₁ l₂ j h k c d x]
    by_cases hx : x = a
    · subst hx
      simp [junctionAt]
    · simp [junctionAt, hx]

end

variable [DecidableEq α] {σ : α → α}

end LatticeConjectures.Modular
