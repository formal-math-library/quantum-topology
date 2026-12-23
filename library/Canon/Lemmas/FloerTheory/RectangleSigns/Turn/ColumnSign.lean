/-
Borders by two height columns that differ by a factor and a vector of the range.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign

/-!
# Signs under a change of the height column

Let `D` and `D₁` be operators on heights and sections with `D₁ (t, w) = D (κ t, w + t • Δ)`: they
have one part in the sections, and the column of the second is `κ` times that of the first up to
the range of that part.  So their borders by the height alone differ by the sign of `κ`, and their
borders by one equation by the sign of `κ` times those of the equations on the kernel vectors
that correspond.

## Main results

* `FloerTheory.RectangleSigns.comp_inr_of_columnChange`,
  `FloerTheory.RectangleSigns.bijective_of_columnChange`: the two operators.
* `FloerTheory.RectangleSigns.relSign_heightBorder_columnChange`: the height alone.
* `FloerTheory.RectangleSigns.relSign_coordinateBorder_columnChange`: one equation.
-/

open Set SingularInstanton FloerAnalysis

noncomputable section

namespace FloerTheory.RectangleSigns

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {D D₁ : ℝ × W →L[ℝ] E} {κ : ℝ} {Δ : W} {α α' : ℝ} {g g' : W →L[ℝ] ℝ}

/-- The two operators have one part in the sections. -/
theorem comp_inr_of_columnChange (h : ∀ t w, D₁ (t, w) = D (κ * t, w + t • Δ)) :
    D₁.comp (ContinuousLinearMap.inr ℝ ℝ W) = D.comp (ContinuousLinearMap.inr ℝ ℝ W) :=
  ContinuousLinearMap.ext fun w => by simp [h]

/-- The second is bijective when the first is. -/
theorem bijective_of_columnChange (h : ∀ t w, D₁ (t, w) = D (κ * t, w + t • Δ)) (hκ : κ ≠ 0)
    (hD : Function.Bijective D) : Function.Bijective D₁ := by
  refine ⟨fun z z' e => ?_, fun f => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (hD.1 (((h z.1 z.2).symm.trans e).trans (h z'.1 z'.2)))
    have e1 : z.1 = z'.1 := mul_left_cancel₀ hκ h1
    simp only [e1] at h2
    exact Prod.ext e1 (add_right_cancel h2)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hD.2 f
    refine ⟨(κ⁻¹ * t, w - (κ⁻¹ * t) • Δ), ?_⟩
    rw [h, sub_add_cancel, mul_inv_cancel_left₀ hκ]

/-- **The height alone**: the sign of the factor. -/
theorem relSign_heightBorder_columnChange (h : ∀ t w, D₁ (t, w) = D (κ * t, w + t • Δ))
    (hκ : κ ≠ 0) (hD : Function.Bijective D) :
    relSign (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) ((⊤ : Submodule ℝ W) : Set W)
        (⊤ : Submodule ℝ E) (boundedForms W) (heightBorder D) (heightBorder D₁) =
      (SignType.sign κ : ℤ) := by
  have hD₁ := bijective_of_columnChange h hκ hD
  have hf := (isFraming_heightBorder_iff D).2 hD
  have hg := comp_inr_of_columnChange h ▸ (isFraming_heightBorder_iff D₁).2 hD₁
  have hlin := (banachRealisation_realises (D.comp (ContinuousLinearMap.inr ℝ ℝ W))).isLinearMap
  refine (Orientation.relSign_eq_sign_compMatrix hlin hf hg).trans ?_
  have hsol : Border.solve (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (univ : Set W)
      (fun _ : Fin 1 => D₁ (1, 0)) (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 1) ℝ)
      (D (1, 0) - D₁ (1, 0), 0) = (-(κ⁻¹) • Δ, fun _ => κ⁻¹ - 1) := by
    refine Border.solve_eq (hg.2.2.2.2 _ trivial 0) ⟨trivial, Prod.ext ?_ ?_⟩
    · show D.comp (ContinuousLinearMap.inr ℝ ℝ W) (-(κ⁻¹) • Δ) +
        ∑ _i : Fin 1, (κ⁻¹ - 1) • D₁ (1, 0) = D (1, 0) - D₁ (1, 0)
      simp only [Fin.sum_univ_one, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply]
      rw [h, ← map_smul, ← map_add, ← map_sub]
      refine congrArg D (Prod.ext ?_ ?_)
      · simp [sub_mul, hκ]
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, one_smul, zero_add, zero_sub]
        module
    · exact funext fun i => i.elim0
  have hM : (Border.compMatrix (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (fun _ : Fin 1 => D (1, 0)) (fun _ : Fin 1 => D₁ (1, 0))
      (fun _ => Fin.elim0) (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 1) ℝ) 0).det = κ⁻¹ := by
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) (Sum.inl 0)]
    have e := congrArg (fun x : W × (Fin 1 → ℝ) => 1 + x.2 0) hsol
    simp [Border.compMatrix]
    rw [Subsingleton.elim (![] : Fin 0 → ℝ) 0]
    exact e.trans (add_sub_cancel _ _)
  show (SignType.sign (Border.compMatrix (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (fun _ : Fin 1 => D (1, 0)) (fun _ : Fin 1 => D₁ (1, 0))
      (fun _ => Fin.elim0) (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 1) ℝ) 0).det : ℤ) = _
  rw [hM]
  rcases lt_or_gt_of_ne hκ with h' | h'
  · rw [sign_neg h', sign_neg (inv_lt_zero.2 h')]
  · rw [sign_pos h', sign_pos (inv_pos.2 h')]

/-- **One equation**: the sign of the factor times the signs of the equations on the kernel
vectors `(t, w)` of the second operator and `(κ t, w + t • Δ)` of the first. -/
theorem relSign_coordinateBorder_columnChange (h : ∀ t w, D₁ (t, w) = D (κ * t, w + t • Δ))
    (hκ : κ ≠ 0)
    (hf : (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W))
    (hg : (coordinateBorder D₁ α' g').IsFraming (D₁.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W))
    {t : ℝ} {w : W} (hz : D₁ (t, w) = 0) (hne : α' * t + g' w ≠ 0) :
    relSign (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) ((⊤ : Submodule ℝ W) : Set W)
        (⊤ : Submodule ℝ E) (boundedForms W) (coordinateBorder D α g)
          (coordinateBorder D₁ α' g') =
      (SignType.sign (κ * (α' * t + g' w) * (α * (κ * t) + g (w + t • Δ))) : ℤ) := by
  have hu := (isFraming_coordinateBorder_iff D₁).1 hg
  rw [comp_inr_of_columnChange h] at hg
  have hlin := (banachRealisation_realises (D.comp (ContinuousLinearMap.inr ℝ ℝ W))).isLinearMap
  refine (Orientation.relSign_eq_sign_compMatrix hlin hf hg).trans ?_
  set L := D.comp (ContinuousLinearMap.inr ℝ ℝ W) with hL
  set v := (α' * t + g' w)⁻¹ with hv
  have hv1 : v * (α' * t + g' w) = 1 := inv_mul_cancel₀ hne
  set a := α * (κ * t) + g (w + t • Δ) with ha
  set r := -(α' * (κ⁻¹ - 1) + g' (-(κ⁻¹) • Δ)) * v with hr
  have hext : ∀ x : W × (Fin 1 → ℝ), Border.extend L (fun _ : Fin 1 => D₁ (1, 0))
      (fun w (_ : Fin 1) => g' w) (fun (_ _ : Fin 1) => α') x =
        (D₁ (x.2 0, x.1), fun _ => α' * x.2 0 + g' x.1) := fun x => by
    rw [hL, ← comp_inr_of_columnChange h]
    exact extend_coordinateBorder D₁ x
  have huniq : ∀ (f : E) (y : Fin 1 → ℝ), ∃! x : W × (Fin 1 → ℝ), x.1 ∈ (univ : Set W) ∧
      Border.extend L (fun _ : Fin 1 => D₁ (1, 0)) (fun w (_ : Fin 1) => g' w)
        (fun (_ _ : Fin 1) => α') x = (f, y) :=
    fun f => hg.2.2.2.2 f trivial
  have h0 : Border.solve L (univ : Set W) (fun _ : Fin 1 => D₁ (1, 0))
      (fun w (_ : Fin 1) => g' w) (fun (_ _ : Fin 1) => α')
      (D (1, 0) - D₁ (1, 0), 0) = (-(κ⁻¹) • Δ + r • w, fun _ => κ⁻¹ - 1 + r * t) := by
    refine Border.solve_eq (huniq _ _) ⟨trivial, (hext _).trans (Prod.ext ?_ (funext fun _ => ?_))⟩
    · show D₁ (κ⁻¹ - 1 + r * t, -(κ⁻¹) • Δ + r • w) = _
      rw [show ((κ⁻¹ - 1 + r * t, -(κ⁻¹) • Δ + r • w) : ℝ × W) =
          (κ⁻¹ - 1, -(κ⁻¹) • Δ) + r • (t, w) by simp, map_add, map_smul, hz, smul_zero,
        add_zero, h, h, ← map_sub]
      refine congrArg D (Prod.ext ?_ ?_)
      · simp [mul_sub, hκ]
      · simp only [Prod.snd_sub, one_smul, zero_add, zero_sub]
        module
    · show α' * (κ⁻¹ - 1 + r * t) + g' (-(κ⁻¹) • Δ + r • w) = 0
      rw [map_add, map_smul g' r, smul_eq_mul, hr]
      linear_combination (-(α' * (κ⁻¹ - 1) + g' (-(κ⁻¹) • Δ))) * hv1
  have h1 : Border.solve L (univ : Set W) (fun _ : Fin 1 => D₁ (1, 0))
      (fun w (_ : Fin 1) => g' w) (fun (_ _ : Fin 1) => α') (0, Pi.single 0 1) =
        (v • w, fun _ => v * t) := by
    refine Border.solve_eq (huniq 0 _) ⟨trivial, (hext _).trans (Prod.ext ?_ (funext fun i => ?_))⟩
    · show D₁ (v * t, v • w) = 0
      rw [← smul_eq_mul, ← Prod.smul_mk, map_smul, hz, smul_zero]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      show α' * (v * t) + g' (v • w) = (Pi.single 0 1 : Fin 1 → ℝ) 0
      rw [map_smul, smul_eq_mul, Pi.single_eq_same, mul_left_comm, ← mul_add]
      exact hv1
  have hM : Border.compMatrix L ((⊤ : Submodule ℝ W) : Set W) (fun _ : Fin 1 => D (1, 0))
      (fun _ : Fin 1 => D₁ (1, 0)) (fun w (_ : Fin 1) => g w) (fun w (_ : Fin 1) => g' w)
      (fun (_ _ : Fin 1) => α) (fun (_ _ : Fin 1) => α') =
      Matrix.fromBlocks (Matrix.of fun _ _ => κ⁻¹ + r * t) (Matrix.of fun _ _ => v * t)
        (Matrix.of fun _ _ => α * (κ⁻¹ - 1 + r * t) + g (-(κ⁻¹) • Δ + r • w))
        (Matrix.of fun _ _ => v * (α * t + g w)) := by
    ext l k
    rcases k with j | i
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rcases l with j' | i'
      · obtain rfl : j' = 0 := Subsingleton.elim j' 0
        simp [Border.compMatrix, h0]
        ring
      · obtain rfl : i' = 0 := Subsingleton.elim i' 0
        simp [Border.compMatrix, h0, Matrix.mulVec, dotProduct, -map_add, -neg_smul]
        erw [Pi.sub_apply, Pi.sub_apply]
        rw [map_add g', map_smul g' r, smul_eq_mul, hr]
        linear_combination (α' * (κ⁻¹ - 1) + g' (-(κ⁻¹) • Δ)) * hv1
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases l with j' | i'
      · simp [Border.compMatrix, h1]
      · obtain rfl : i' = 0 := Subsingleton.elim i' 0
        simp [Border.compMatrix, h1, Matrix.mulVec, dotProduct]
        erw [Pi.sub_apply, Pi.sub_apply]
        linear_combination -hv1
  show (SignType.sign (Border.compMatrix L ((⊤ : Submodule ℝ W) : Set W)
      (fun _ : Fin 1 => D (1, 0)) (fun _ : Fin 1 => D₁ (1, 0)) (fun w (_ : Fin 1) => g w)
      (fun w (_ : Fin 1) => g' w) (fun (_ _ : Fin 1) => α) (fun (_ _ : Fin 1) => α')).det : ℤ) = _
  rw [hM, ← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm, Matrix.det_fin_two]
  have he : κ⁻¹ * v * a = (κ⁻¹ + r * t) * (v * (α * t + g w)) -
      v * t * (α * (κ⁻¹ - 1 + r * t) + g (-(κ⁻¹) • Δ + r • w)) := by
    simp only [ha, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  refine (congrArg (fun x : ℝ => (SignType.sign x : ℤ)) (Eq.trans ?_ he.symm)).trans ?_
  · rfl
  · have hs : ∀ x : ℝ, SignType.sign x⁻¹ = SignType.sign x := fun x => by
      rcases lt_trichotomy x 0 with hx | hx | hx
      · rw [sign_neg hx, sign_neg (inv_lt_zero.2 hx)]
      · simp [hx]
      · rw [sign_pos hx, sign_pos (inv_pos.2 hx)]
    simp only [sign_mul, hv, hs]

end FloerTheory.RectangleSigns

end
