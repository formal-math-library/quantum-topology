import Canon.Lemmas.FurtherNotions.GluedExcision.ChainLift

/-!
# Lifts of chains and lifts of arrows

Chains lift along a functor if objects lift and arrows lift with a given lift of their target.

## Main results

* `FurtherNotions.GluedExcision.nonempty_chainLift`
-/

universe u

open CategoryTheory

namespace FurtherNotions.GluedExcision

variable {A B : Type u} [SmallCategory A] [SmallCategory B] {p : A ⥤ B}

/-- Chains lift along a functor if objects lift and arrows lift with a given lift of their
target. -/
theorem nonempty_chainLift (h₀ : ∀ b, ∃ a, p.obj a = b)
    (h₁ : ∀ (a : A) {b : B} (f : b ⟶ p.obj a), ∃ (a' : A) (e : p.obj a' = b) (g : a' ⟶ a),
      p.map g = eqToHom e ≫ f) {N : ℕ} (τ : ComposableArrows B N) : Nonempty (ChainLift p τ) := by
  induction N with
  | zero =>
    obtain ⟨b, rfl⟩ := τ.mk₀_surjective
    obtain ⟨a, rfl⟩ := h₀ b
    exact ⟨.mk₀ a, ComposableArrows.ext₀ rfl⟩
  | succ N ih =>
    obtain ⟨τ, b, f, rfl⟩ := τ.precomp_surjective
    obtain ⟨c, rfl⟩ := ih τ
    obtain ⟨a, rfl, g, hg⟩ := h₁ c.left f
    rw [eqToHom_refl, Category.id_comp] at hg
    subst hg
    exact ⟨c.precomp g, ComposableArrows.ext_succ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

end FurtherNotions.GluedExcision
