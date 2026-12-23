/-
Two systems of orientations at all heights differ by one sign.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightSign

/-!
# Uniqueness of systems of orientations

The potentials at all heights, read at the least one by moves, fill a convex set, so two systems
of orientations that moves respect differ by one sign for all heights.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSignSystem.exists_eq_mul`: **one sign for all heights**.
-/

open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped Real Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {φ : Fin 4 → Fin d → ℝ}
  {sgn sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **Two systems with the same ends differ by one sign at all heights.** -/
theorem IsRectangleSignSystem.exists_eq_mul (hs : IsRectangleSignSystem φ sgn)
    (hs' : IsRectangleSignSystem φ sgn') (hφ : IsGenericEnds φ) :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ (H : ℝ) (hH : 1 / 5 ≤ H) (B : ℝ × ℝ → _)
      (b : RectangleBorder d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgn' H hH B b = η * sgn H hH B b := by
  by_cases hne : ∃ (H : ℝ) (hH : 1 / 5 ≤ H) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
    IsRectanglePotential H φ B
  swap
  · exact ⟨1, Or.inl rfl, fun H hH B _ hB => absurd ⟨H, hH, B, hB⟩ hne⟩
  obtain ⟨H₀, hH₀, B₀, hB₀⟩ := hne
  obtain ⟨f₀, hf₀⟩ := exists_rectangleFraming hφ hH₀ hB₀
  refine ⟨sgn H₀ hH₀ B₀ f₀ * sgn' H₀ hH₀ B₀ f₀, ?_, fun H₁ hH₁ B₁ f₁ hB₁ hf₁ => ?_⟩
  · rcases (hs.model H₀ hH₀).eq_one_or _ _ hB₀ hf₀ with e | e <;>
      rcases (hs'.model H₀ hH₀).eq_one_or _ _ hB₀ hf₀ with e' | e' <;> simp [e, e']
  have h0 : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  have hg₀ := isHeightMove_stretch hH₀
  have hg₁ := isHeightMove_stretch hH₁
  have hcomb : ∀ τ : ℝ, τ ∈ Icc (0 : ℝ) 1 → ∃ (hK : 1 / 5 ≤ (1 - τ) * H₀ + τ * H₁)
      (C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      IsRectanglePotential ((1 - τ) * H₀ + τ * H₁) φ C ∧
      ∀ hk, moveOperator hk h0 hK (rectangleModelMap hK C) =
        (1 - τ) • moveOperator hg₀ h0 hH₀ (rectangleModelMap hH₀ B₀) +
          τ • moveOperator hg₁ h0 hH₁ (rectangleModelMap hH₁ B₁) := fun τ hτ => by
    obtain ⟨hK, C, hC, e⟩ := exists_moveOperator_combination hg₀ h0 hH₀ hg₁ hH₁ hB₀ hB₁
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
    exact ⟨hK, C, hC, fun _ => e⟩
  classical
  let C : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ =>
    if τ = 0 then B₀ else if τ = 1 then B₁ else
      if h : τ ∈ Icc (0 : ℝ) 1 then (hcomb τ h).choose_spec.choose else B₀
  set K : ℝ → ℝ := fun τ => (1 - τ) * H₀ + τ * H₁
  set g : ℝ → ℝ → ℝ := fun τ t =>
    (1 - τ) * (t + (H₀ - 1 / 5) * Real.smoothTransition (20 * t - 1)) +
      τ * (t + (H₁ - 1 / 5) * Real.smoothTransition (20 * t - 1))
  set D : ℝ → RectangleW d h0 →L[ℝ] RectangleE d (1 / 5) := fun τ =>
    (1 - τ) • moveOperator hg₀ h0 hH₀ (rectangleModelMap hH₀ B₀) +
      τ • moveOperator hg₁ h0 hH₁ (rectangleModelMap hH₁ B₁)
  have hg : ∀ τ ∈ Icc (0 : ℝ) 1, IsHeightMove (1 / 5) (K τ) (g τ) := fun τ hτ =>
    hg₀.combination hg₁ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hK : ∀ τ ∈ Icc (0 : ℝ) 1, 1 / 5 ≤ K τ := fun τ hτ => (hcomb τ hτ).choose
  have eg0 : g 0 = fun t => t + (H₀ - 1 / 5) * Real.smoothTransition (20 * t - 1) := by
    funext t; simp [g]
  have eg1 : g 1 = fun t => t + (H₁ - 1 / 5) * Real.smoothTransition (20 * t - 1) := by
    funext t; simp [g]
  have eK0 : K 0 = H₀ := by simp [K]
  have eK1 : K 1 = H₁ := by simp [K]
  have key : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), IsRectanglePotential (K τ) φ (C τ) ∧
      D τ = moveOperator (hg τ hτ) h0 (hK τ hτ) (rectangleModelMap (hK τ hτ) (C τ)) := by
    intro τ hτ
    by_cases h₀ : τ = 0
    · subst h₀
      simp only [C, if_true]
      refine ⟨eK0.symm ▸ hB₀, ?_⟩
      simp only [D, sub_zero, one_smul, zero_smul, add_zero]
      congr! 2 <;> simp [eK0, eg0]
    by_cases h₁ : τ = 1
    · subst h₁
      simp only [C, if_neg one_ne_zero, if_true]
      refine ⟨eK1.symm ▸ hB₁, ?_⟩
      simp only [D, sub_self, one_smul, zero_smul, zero_add]
      congr! 2 <;> simp [eK1, eg1]
    simp only [C, if_neg h₀, if_neg h₁, dif_pos hτ]
    exact ⟨(hcomb τ hτ).choose_spec.choose_spec.1,
      ((hcomb τ hτ).choose_spec.choose_spec.2 _).symm⟩
  have hDc : ContinuousOn D (Icc 0 1) := Continuous.continuousOn (by fun_prop)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hC0 : C 0 = B₀ := if_pos rfl
  have hC1 : C 1 = B₁ := by simp [C]
  have transfer : ∀ {H H' : ℝ} (e : H' = H) (hH : 1 / 5 ≤ H) (hH' : 1 / 5 ≤ H')
      (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : RectangleBorder d hH),
      IsRectangleFraming b (rectangleModelMap hH B) → ∃ b' : RectangleBorder d hH',
        IsRectangleFraming b' (rectangleModelMap hH' B) ∧
          sgn H' hH' B b' = sgn H hH B b ∧ sgn' H' hH' B b' = sgn' H hH B b := by
    rintro H H' rfl hH hH' B b hb
    exact ⟨b, hb, rfl, rfl⟩
  obtain ⟨b, hb, eb, eb'⟩ := transfer eK0 hH₀ (hK 0 i0) B₀ f₀ hf₀
  obtain ⟨b', hb', ec, ec'⟩ := transfer eK1 hH₁ (hK 1 i1) B₁ f₁ hf₁
  rw [← hC0] at hb
  rw [← hC1] at hb'
  obtain ⟨σ, hσ⟩ := (banachRealisation _ _).exists_transportSign (Dt := fun τ => ⇑(D τ))
    (fun _ _ => banachRealisation_realises _)
    (fun τ hτ => by
      rw [(key τ hτ).2]
      exact isFredholm_moveOperator _ h0 _ ((key τ hτ).1.isFredholm_index hφ _).1)
    hDc (moveBorder (hg 0 i0) h0 (hK 0 i0) b) (moveBorder (hg 1 i1) h0 (hK 1 i1) b')
  have a1 := hs.moved h0 hK hg (fun τ hτ => (key τ hτ).1) (fun τ hτ => (key τ hτ).2) hDc i0 i1
    hb hb' hσ
  have a2 := hs'.moved h0 hK hg (fun τ hτ => (key τ hτ).1) (fun τ hτ => (key τ hτ).2) hDc i0 i1
    hb hb' hσ
  rw [hC0, hC1] at a1 a2
  rw [eb, ec] at a1
  rw [eb', ec'] at a2
  rw [a1, a2]
  rcases (hs.model H₀ hH₀).eq_one_or _ _ hB₀ hf₀ with e | e <;> simp [e] <;> ring

end FloerTheory.RectangleSigns

end
