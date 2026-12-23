/-
The height column of a rectangle and the value at a disc as blocks of one border.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.PatchedValue

/-!
# A column and an equation as blocks

At an infinite end the height column is seen by the rectangle and the value at a point by the
disc.  So the border of the glued operator by both is the border of one added unknown followed by
that of one equation, and where all fine blocks of the two pieces have the value `z` its sign is
minus the product of `z` and the signs of the two pieces (Ozsváth and Szabó, proof of Theorem
8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.append_column_equation`: the coordinate border as two blocks.
* `FloerTheory.RectangleSigns.exists_isFraming_coordinateBorder_of_patched`: it is a framing.
* `FloerTheory.RectangleSigns.sign_coordinateBorder_of_hasValue`: its sign from the value.
-/

open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

variable {W E X Y X' Y' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- **The border by a column and an equation** is the one of the column followed by the one of the
equation. -/
theorem append_column_equation (D : ℝ × W →L[ℝ] E) (g : W →L[ℝ] ℝ) (Q₀ : W → Fin 0 → ℝ)
    (ψ₀ : Fin 0 → E) (M : Matrix (Fin 0) (Fin 1) ℝ) (M' : Matrix (Fin 1) (Fin 0) ℝ) :
    Border.append (⟨1, 0, fun _ => D (1, 0), Q₀, M⟩ : Border W E)
      (⟨0, 1, ψ₀, fun w _ => g w, M'⟩ : Border W E) = coordinateBorder D 0 g := by
  have hψ : Fin.append (fun _ : Fin 1 => D (1, 0)) ψ₀ = fun _ : Fin (1 + 0) => D (1, 0) :=
    funext fun j => by
      induction j using Fin.addCases with
      | left j => exact Fin.append_left _ _ j
      | right j => exact j.elim0
  have hQ : (fun u => Fin.append (Q₀ u) fun _ : Fin 1 => g u) =
      fun w (_ : Fin (0 + 1)) => g w :=
    funext fun u => funext fun i => by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i => exact Fin.append_right _ _ i
  have hM : (Matrix.of fun (i : Fin (0 + 1)) (j : Fin (1 + 0)) =>
      Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i) =
      fun _ _ => (0 : ℝ) :=
    Matrix.ext fun i j => by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]
          rfl
        | right j => exact j.elim0
  show (⟨1 + 0, 0 + 1, Fin.append (fun _ : Fin 1 => D (1, 0)) ψ₀,
    fun u => Fin.append (Q₀ u) fun _ : Fin 1 => g u, _⟩ : Border W E) = _
  rw [hψ, hQ, hM]
  rfl

variable {U₁ T₁ U₂ T₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]
  [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup T₂] [Module ℝ T₂] {U0₁ : Submodule ℝ U₁}
  {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)} {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂}
  {Q0₂ : Set (U₂ → ℝ)} {R₁ : Realisation U0₁ T0₁ Q0₁ X Y} {R₂ : Realisation U0₂ T0₂ Q0₂ X' Y'}
  {P : Patching X X' W Y Y' E} {o : Border W E → ℤ} {o₁ : Border U₁ T₁ → ℤ}
  {o₂ : Border U₂ T₂ → ℤ} {η : ℝ} {z : ℤ}

/-- **The column and the equation frame.**  When each frames its piece, their fine blocks frame
every operator finely patched from the two. -/
theorem exists_isFraming_coordinateBorder_of_patched [CompleteSpace W] [CompleteSpace E]
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] {D₁ : U₁ → T₁}
    {L₁ : X →L[ℝ] Y} {D₂ : U₂ → T₂} {L₂ : X' →L[ℝ] Y'}
    (hR₁ : R₁.Realises D₁ L₁) (hF₁ : L₁.IsFredholm) (hR₂ : R₂.Realises D₂ L₂) (hF₂ : L₂.IsFredholm)
    {ψ : Fin 1 → T₁} {Q : U₁ → Fin 0 → ℝ} {M : Matrix (Fin 0) (Fin 1) ℝ} {ψ' : Fin 0 → T₂}
    {Q' : U₂ → Fin 1 → ℝ} {M' : Matrix (Fin 1) (Fin 0) ℝ} {ℓ : Fin 0 → X →L[ℝ] ℝ}
    {ℓ' : Fin 1 → X' →L[ℝ] ℝ}
    (hf : Border.IsFraming (⟨1, 0, ψ, Q, M⟩ : Border U₁ T₁) D₁ U0₁ T0₁ Q0₁)
    (hf' : Border.IsFraming (⟨0, 1, ψ', Q', M'⟩ : Border U₂ T₂) D₂ U0₂ T0₂ Q0₂)
    (hℓ' : ∀ i, ∀ u : U0₂, Q' u i = ℓ' i (R₂.emb u)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ η > 0, ∀ (P : Patching X X' W Y Y' E) (D : ℝ × W →L[ℝ] E) (g : W →L[ℝ] ℝ),
      (D.comp (ContinuousLinearMap.inr ℝ ℝ W)).IsFredholm →
      P.IsPatched (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) L₁ L₂ c η →
      P.IsBorderBlock R₁ (banachRealisation W E) ψ ℓ (fun _ => D (1, 0))
        (fun _ => Fin.elim0) Fin.elim0 η →
      P.swap.IsBorderBlock R₂ (banachRealisation W E) ψ' ℓ' Fin.elim0 (fun w _ => g w)
        (fun _ => g) η →
      (coordinateBorder D 0 g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
        ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) := by
  obtain ⟨a, ha⟩ := exists_equiv_of_isFraming R₁ hR₁ hF₁ hf (ℓ := ℓ) fun i : Fin 0 => i.elim0
  obtain ⟨a', ha'⟩ := exists_equiv_of_isFraming R₂ hR₂ hF₂ hf' hℓ'
  set M₀ := max ‖(a.symm : Y × (Fin 0 → ℝ) →L[ℝ] X × (Fin 1 → ℝ))‖
    ‖(a'.symm : Y' × (Fin 1 → ℝ) →L[ℝ] X' × (Fin 0 → ℝ))‖
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨1 / (8 * c * M₀ + 8), by positivity, fun P D g hF hP hb hb' => ?_⟩
  have hfr := Patching.isFraming_append (banachRealisation W E)
    (banachRealisation_realises (D.comp (ContinuousLinearMap.inr ℝ ℝ W))) hF hP
    (⟨1, 0, fun _ => D (1, 0), fun _ => Fin.elim0, M⟩ : Border W E)
    (⟨0, 1, Fin.elim0, fun w _ => g w, M'⟩ : Border W E) hb.mem_whole hb'.mem_whole hb.mem_forms
    hb'.mem_forms hb.forms_eq hb'.forms_eq hb.block hb'.block a a' ha ha' (le_max_left _ _)
    (le_max_right _ _) (by positivity) (by positivity) ?_
  · rwa [append_column_equation] at hfr
  · have h : 4 * c * M₀ * (1 / (8 * c * M₀ + 8)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    calc 2 * c * M₀ * (1 / (8 * c * M₀ + 8) + ((1 : ℕ) + (0 : ℕ) : ℝ) * (1 / (8 * c * M₀ + 8)))
        = 4 * c * M₀ * (1 / (8 * c * M₀ + 8)) := by push_cast; ring
      _ ≤ 1 / 2 := h

/-- **The sign of the column and the equation.**  Where all fine blocks of a border by one column
of the first piece and one by an equation of the second have the value `z`, the border of the
whole by the column and the equation has minus the product of `z` and the two signs, these being
`1` or `-1`. -/
theorem sign_coordinateBorder_of_hasValue {ψ : Fin 1 → T₁} {Q : U₁ → Fin 0 → ℝ}
    {M : Matrix (Fin 0) (Fin 1) ℝ} {ψ' : Fin 0 → T₂} {Q' : U₂ → Fin 1 → ℝ}
    {M' : Matrix (Fin 1) (Fin 0) ℝ} {ℓ : Fin 0 → X →L[ℝ] ℝ} {ℓ' : Fin 1 → X' →L[ℝ] ℝ}
    (hv : HasValue P R₁ R₂ (banachRealisation W E) o o₁ o₂ ⟨1, 0, ψ, Q, M⟩ ⟨0, 1, ψ', Q', M'⟩
      ℓ ℓ' η z)
    (h₁ : o₁ ⟨1, 0, ψ, Q, M⟩ = 1 ∨ o₁ ⟨1, 0, ψ, Q, M⟩ = -1)
    (h₂ : o₂ ⟨0, 1, ψ', Q', M'⟩ = 1 ∨ o₂ ⟨0, 1, ψ', Q', M'⟩ = -1)
    {D : ℝ × W →L[ℝ] E} {g : W →L[ℝ] ℝ}
    (hb : P.IsBorderBlock R₁ (banachRealisation W E) ψ ℓ (fun _ => D (1, 0))
      (fun _ => Fin.elim0) Fin.elim0 η)
    (hb' : P.swap.IsBorderBlock R₂ (banachRealisation W E) ψ' ℓ' Fin.elim0 (fun w _ => g w)
      (fun _ => g) η) :
    o (coordinateBorder D 0 g) = -(z * (o₁ ⟨1, 0, ψ, Q, M⟩ * o₂ ⟨0, 1, ψ', Q', M'⟩)) := by
  have h : o (Border.append (⟨1, 0, fun _ => D (1, 0), fun _ => Fin.elim0, M⟩ : Border W E)
      ⟨0, 1, Fin.elim0, fun w _ => g w, M'⟩) *
      pieceValue o₁ o₂ ⟨1, 0, ψ, Q, M⟩ ⟨0, 1, ψ', Q', M'⟩ = z := hv _ _ _ _ _ _ hb hb'
  rw [append_column_equation] at h
  have e : ((-1 : ℤ) ^ (1 * (0 + 1))) = -1 := rfl
  simp only [pieceValue] at h
  rw [← h]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂, e]

end FloerTheory.RectangleSigns

end
