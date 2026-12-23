import Canon.Lemmas.Links2.Winding.Basic
import Canon.Published2.Winding.Square

/-!
# The index of a vector field around a square, side by side
-/

open scoped unitInterval Real

namespace Published2.Winding

/-- The index of a vector field around the unit square, from its paths along the four sides: the
lower, the right, the upper and the left one. -/
theorem squareIndex_eq_of_paths {v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})}
    {γ₀ γ₁ γ₂ γ₃ : C(I, {z : ℂ // z ≠ 0})}
    (h₀ : ∀ t, (γ₀ t : ℂ) = v ⟨![t, 0], 1, Or.inl rfl⟩)
    (h₁ : ∀ t, (γ₁ t : ℂ) = v ⟨![1, t], 0, Or.inr rfl⟩)
    (h₂ : ∀ t, (γ₂ t : ℂ) = v ⟨![t, 1], 1, Or.inr rfl⟩)
    (h₃ : ∀ t, (γ₃ t : ℂ) = v ⟨![0, t], 0, Or.inl rfl⟩) :
    squareIndex v =
      windingNumber 0 γ₀ + windingNumber 0 γ₁ - windingNumber 0 γ₂ - windingNumber 0 γ₃ := by
  have key : ∀ p q : Cube.boundary (Fin 2), (∀ j, (p : Fin 2 → I) j = (q : Fin 2 → I) j) →
      v p = v q := fun p q h => congrArg v (Subtype.ext (funext h))
  have f₀ : γ₀ = v.comp ⟨fun t => ⟨Function.update (fun _ => t) 1 0, 1, Or.inl (by simp)⟩,
      by fun_prop⟩ := by
    ext t
    exact (h₀ t).trans (congrArg _ (key _ ⟨_, _⟩ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  have f₁ : γ₁ = v.comp ⟨fun t => ⟨Function.update (fun _ => t) 0 1, 0, Or.inr (by simp)⟩,
      by fun_prop⟩ := by
    ext t
    exact (h₁ t).trans (congrArg _ (key _ ⟨_, _⟩ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  have f₂ : γ₂ = v.comp ⟨fun t => ⟨Function.update (fun _ => t) 1 1, 1, Or.inr (by simp)⟩,
      by fun_prop⟩ := by
    ext t
    exact (h₂ t).trans (congrArg _ (key _ ⟨_, _⟩ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  have f₃ : γ₃ = v.comp ⟨fun t => ⟨Function.update (fun _ => t) 0 0, 0, Or.inl (by simp)⟩,
      by fun_prop⟩ := by
    ext t
    exact (h₃ t).trans (congrArg _ (key _ ⟨_, _⟩ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  rw [f₀, f₁, f₂, f₃]
  rfl

/-- The index of a vector field around the unit square, read off continuous logarithms of the field
on the lower, the right, the upper and the left side. -/
theorem squareIndex_eq_of_exp {v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})}
    {l₀ l₁ l₂ l₃ : I → ℂ} (h₀ : Continuous l₀) (h₁ : Continuous l₁) (h₂ : Continuous l₂)
    (h₃ : Continuous l₃)
    (e₀ : ∀ t, Complex.exp (l₀ t) = v ⟨![t, 0], 1, Or.inl rfl⟩)
    (e₁ : ∀ t, Complex.exp (l₁ t) = v ⟨![1, t], 0, Or.inr rfl⟩)
    (e₂ : ∀ t, Complex.exp (l₂ t) = v ⟨![t, 1], 1, Or.inr rfl⟩)
    (e₃ : ∀ t, Complex.exp (l₃ t) = v ⟨![0, t], 0, Or.inl rfl⟩) :
    squareIndex v =
      ((l₀ 1 - l₀ 0) + (l₁ 1 - l₁ 0) - (l₂ 1 - l₂ 0) - (l₃ 1 - l₃ 0)).im / (2 * π) := by
  have key : ∀ {l : I → ℂ} (hl : Continuous l),
      windingNumber 0 ⟨fun t => ⟨Complex.exp (l t), Complex.exp_ne_zero _⟩, by fun_prop⟩ =
        (l 1 - l 0).im / (2 * π) := fun hl => windingNumber_eq_of_exp hl fun t => (sub_zero _).symm
  rw [squareIndex_eq_of_paths e₀ e₁ e₂ e₃ (γ₀ := ⟨fun t => ⟨_, Complex.exp_ne_zero _⟩, by fun_prop⟩)
    (γ₁ := ⟨fun t => ⟨_, Complex.exp_ne_zero _⟩, by fun_prop⟩)
    (γ₂ := ⟨fun t => ⟨_, Complex.exp_ne_zero _⟩, by fun_prop⟩)
    (γ₃ := ⟨fun t => ⟨_, Complex.exp_ne_zero _⟩, by fun_prop⟩), key h₀, key h₁, key h₂, key h₃]
  simp only [Complex.sub_im, Complex.add_im]
  ring

end Published2.Winding
