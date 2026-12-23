import Canon.Lemmas.Links2.Proofs.TriangleGluing.InnerFlip
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.FlipReach
import Canon.Published2.SideLabelling.Flip

/-!
# Flips described by bijections of the sides

The proofs describe the flip of a triangle gluing at a side by a bijection `σ` from the sides of the
triangles to the sides of the new triangles, `Canon.TriangleGluing.IsFlipSides`. There is such a
bijection exactly when the new gluing is the official flip of the edge of that side.
-/

open Canon Canon.TriangleGluing Surface

namespace Published2.Links.TriangleGluing

variable {E F F' : Type*} {G : TriangleGluing E F} {G' : TriangleGluing E F'} {h : F × Fin 3}
  {σ : F × Fin 3 ≃ F' × Fin 3}

/-- A bijection of the sides that describes a flip in the proofs comes from an official flip. -/
theorem isFlip_of_isFlipSides (hσ : G.IsFlipSides G' h σ) :
    SideLabelling.IsFlip G.side G'.side (Equiv.refl E) (G.side h.1 h.2) := by
  classical
  obtain ⟨-, hne, hside, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := hσ
  have hg := side_glueSide (G := G) h
  generalize G.glueSide h = g at *
  obtain ⟨f₁, k₁⟩ := h
  obtain ⟨f₂, k₂⟩ := g
  simp only [nextSide, prevSide] at *
  let τ : Equiv.Perm (F × Fin 3) := Equiv.swap (f₁, k₁) (f₂, k₂) *
    Equiv.swap (f₁, k₁ + 1) (f₁, k₁ + 2) * Equiv.swap (f₁, k₁ + 2) (f₂, k₂ + 1) *
    Equiv.swap (f₂, k₂ + 1) (f₂, k₂ + 2)
  have t₁₀ : τ (f₁, k₁) = (f₂, k₂) := by simp [τ, Equiv.swap_apply_def, hne.symm]
  have t₁₁ : τ (f₁, k₁ + 1) = (f₁, k₁ + 2) := by simp [τ, Equiv.swap_apply_def, hne.symm]
  have t₁₂ : τ (f₁, k₁ + 2) = (f₂, k₂ + 1) := by simp [τ, Equiv.swap_apply_def, hne, hne.symm]
  have t₂₀ : τ (f₂, k₂) = (f₁, k₁) := by simp [τ, Equiv.swap_apply_def, hne]
  have t₂₁ : τ (f₂, k₂ + 1) = (f₂, k₂ + 2) := by simp [τ, Equiv.swap_apply_def, hne]
  have t₂₂ : τ (f₂, k₂ + 2) = (f₁, k₁ + 1) := by simp [τ, Equiv.swap_apply_def, hne.symm]
  have t : ∀ f k, f ≠ f₁ → f ≠ f₂ → τ (f, k) = (f, k) := fun f k h₁ h₂ => by
    simp [τ, Equiv.swap_apply_def, h₁, h₂]
  have hcases : ∀ s : F × Fin 3, (s = (f₁, k₁) ∨ s = (f₁, k₁ + 1) ∨ s = (f₁, k₁ + 2)) ∨
      (s = (f₂, k₂) ∨ s = (f₂, k₂ + 1) ∨ s = (f₂, k₂ + 2)) ∨ s.1 ≠ f₁ ∧ s.1 ≠ f₂ := by
    have key : ∀ k l : Fin 3, k = l ∨ k = l + 1 ∨ k = l + 2 := by decide
    rintro ⟨f, k⟩
    by_cases h₁ : f = f₁
    · exact .inl (by simpa [h₁] using key k k₁)
    by_cases h₂ : f = f₂
    · exact .inr (.inl (by simpa [h₂] using key k k₂))
    · exact .inr (.inr ⟨h₁, h₂⟩)
  obtain ⟨π, hπ⟩ := exists_faceEquiv (side := flipSide G.side f₁ k₁ f₂ k₂) (side₁ := G'.side)
    (τ.trans σ) (fun s => by
      have h3 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k := by decide
      rcases hcases s with (rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨h₁, h₂⟩
      · simp [t₁₀, t₁₁, e₄]
      · simp [t₁₁, t₁₂, e₃, h3]
      · simp [t₁₂, t₁₀, e₅, h3]
      · simp [t₂₀, t₂₁, e₁]
      · simp [t₂₁, t₂₂, e₆, h3]
      · simp [t₂₂, t₂₀, e₂, h3]
      · simp [t _ _ h₁ h₂, e₇ s h₁ h₂])
    (fun s => by
      rcases hcases s with (rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨h₁, h₂⟩
      · simp [t₁₀, hside, hg, flipSide_fst _ _ _ _ _ hne.symm]
      · simp [t₁₁, hside, flipSide_fst_add_one _ _ _ _ _ hne.symm]
      · simp [t₁₂, hside, flipSide_fst_add_two _ _ _ _ _ hne.symm]
      · simp [t₂₀, hside, hg, flipSide_snd _ _ _ _ _ hne.symm]
      · simp [t₂₁, hside, flipSide_snd_add_one _ _ _ _ _ hne.symm]
      · simp [t₂₂, hside, flipSide_snd_add_two _ _ _ _ _ hne.symm]
      · simp [t _ _ h₁ h₂, hside, flipSide_of_ne G.side f₁ k₁ f₂ k₂ h₁ h₂])
  refine ⟨f₁, k₁, f₂, k₂, hne.symm, rfl, hg, π, fun f => (hπ f).imp fun r hr k => ?_⟩
  exact (hr k).symm.trans (by congr!)

/-- **The flips agree**: the sides of the gluing `G` are carried to those of `G'` by a flip at the
side `h` in the sense of the proofs exactly when `G'` is the official flip of the edge of `h`. -/
theorem exists_isFlipSides_iff [Finite F] :
    (∃ σ, G.IsFlipSides G' h σ) ↔
      SideLabelling.IsFlip G.side G'.side (Equiv.refl E) (G.side h.1 h.2) := by
  classical
  refine ⟨fun ⟨σ, hσ⟩ => isFlip_of_isFlipSides hσ, fun ⟨f, i, g, j, hne, hi, hj, φ, hφ⟩ => ?_⟩
  have key : G.IsFlip G' (G.side h.1 h.2) := isFlip_iff.2 ⟨f, i, g, j, φ, hne, hi, hj, fun f => by
    obtain ⟨r, hr⟩ := hφ f
    exact isRotation_symm ⟨r, fun n => (Eq.trans (hr n) (by congr!)).symm⟩⟩
  obtain ⟨h', σ, hh, hσ⟩ := key.exists_isFlipSides
  obtain rfl | rfl := side_eq_side_iff.1 hh
  · exact ⟨σ, hσ⟩
  · exact ⟨σ, involutive_glueSide (G := G) h ▸ hσ.symm⟩

end Published2.Links.TriangleGluing
