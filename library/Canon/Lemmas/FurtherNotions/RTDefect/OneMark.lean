/-
Strands between rows with one object each.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.DrawnPoints

/-!
# One mark in each row

## Main results

* `FurtherNotions.RTDefect.exists_linearEquiv_withStrand`: a strand gives the same at both ends exactly
  when the morphism commutes with the actions there.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

/-- If there is one object in each row, a strand gives the same at both ends exactly when the
morphism commutes with the actions. -/
theorem exists_linearEquiv_withStrand (k : Type*) [Semiring k] {B : Type u} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] (θ : 𝟭 B ≅ 𝟭 B)
    {n : Bool → ℕ} (X : ∀ b, Fin (n b) → B) (i : ∀ b, Fin (n b)) (hi : ∀ b j, j = i b) :
    ∃ F : (X false (i false) ⟶ X true (i true)) ≃ₗ[k]
        (orderedTensor (X false) ⟶ orderedTensor (X true)),
      ∀ f behind (s s' : ℤˣ) {A : B} (a : ∀ b, A ⊗ X b (i b) ⟶ X b (i b)),
        withStrand (F f) behind false (i false)
            (strandTurn θ behind s false true (i false) (i true) A ▷ _ ≫ a false) =
          withStrand (F f) behind true (i true)
            (strandTurn θ behind s' true false (i true) (i false) A ▷ _ ≫ a true) ↔
        A ◁ f ≫ a true = a false ≫ f := by
  obtain rfl : n = fun _ => 1 := funext fun b => by
    have := (i b).isLt
    by_contra h
    have h₀ := congrArg Fin.val (hi b ⟨0, by omega⟩)
    have h₁ := congrArg Fin.val (hi b ⟨1, by omega⟩)
    exact absurd (h₀.trans h₁.symm) (by simp)
  obtain rfl : i = fun _ => 0 := funext fun b => Subsingleton.elim _ _
  refine ⟨rowEquiv k _ _, fun f behind s s' A a => ?_⟩
  have h := withStrand_eq_iff θ (X := fun b => X b 0) f behind s s' Bool.false_ne_true 0 0 a
  rw [← rowEquiv_apply k] at h
  exact h

end FurtherNotions.RTDefect

end
