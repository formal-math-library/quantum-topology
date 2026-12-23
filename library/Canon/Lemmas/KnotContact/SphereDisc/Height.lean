/-
The equation for complex functions with given boundary values on the punctured half plane.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Glue
import Canon.Lemmas.KnotContact.SphereDisc.Scalar
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeSections

/-!
# The scalar equation with given boundary values

The equation `h_x + i h_y = g` has a solution with given imaginary part on the boundary, if near the
ends the boundary values extend to functions that tend to affine functions of the coordinate of the
strip.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ} {e : Option (Fin k)}

/-- The operator `∂/∂x + i ∂/∂y` in the coordinate of a strip. -/
theorem conj_exp_mul_fderivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℂ → F}
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (Λ : F →L[ℝ] ℂ) {w : ℂ} (hw : w ∈ endStrip)
    (h : endPoint x e w ∈ puncturedHalf x) :
    conj (Complex.exp w) * (Λ (fderivWithin ℝ u upperHalf (endPoint x e w) 1) +
        I * Λ (fderivWithin ℝ u upperHalf (endPoint x e w) I)) =
      Λ (fderivWithin ℝ (fun w => u (endPoint x e w)) endStrip w 1) +
        I * Λ (fderivWithin ℝ (fun w => u (endPoint x e w)) endStrip w I) := by
  have h1 : DifferentiableWithinAt ℝ (fun w => u (endPoint x e w)) endStrip w :=
    (((hu _ h).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin h)).differentiableWithinAt
      (by simp)).comp w (((differentiable_const _).add Complex.differentiable_exp)
        w).differentiableWithinAt fun v hv => add_exp_mem hv _
  have h2 (a : ℂ) : fderivWithin ℝ (fun w => u (endPoint x e w)) endStrip w a =
      fderivWithin ℝ u upperHalf (endPoint x e w) (Complex.exp w * a) :=
    fderivWithin_comp_exp hw h1 a
  rw [h2, h2]
  exact (apply_add_I_smul (Λ.comp (fderivWithin ℝ u upperHalf (endPoint x e w))).toLinearMap
    (Complex.exp w)).symm

/-- **The equation with given boundary values**. -/
theorem exists_height (hx : Function.Injective x) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (puncturedHalf x))
    (hgd : ∀ e, IsExpDecaying (endSign e) fun w => conj (Complex.exp w) * g (endPoint x e w))
    {ℓ : ℝ → ℝ} (hℓ : ∀ s, (∀ i, s ≠ x i) → ContDiffAt ℝ ∞ ℓ s) {E : Option (Fin k) → ℂ → ℂ}
    (hE : ∀ e, ∀ᶠ z in endNhds x e, z ∈ puncturedHalf x →
      ContDiffWithinAt ℝ ∞ (E e) upperHalf z ∧ (z.im = 0 → (E e z).im = ℓ z.re))
    {κ : Option (Fin k) → ℝ} {a : Option (Fin k) → ℂ}
    (hEd : ∀ e, IsExpDecaying (endSign e) fun w => E e (endPoint x e w) - (κ e * w + a e)) :
    ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H (puncturedHalf x) ∧ (∀ s : ℝ, (∀ i, s ≠ x i) → (H s).im = ℓ s) ∧
      (∀ z ∈ puncturedHalf x,
        fderivWithin ℝ H upperHalf z 1 + I * fderivWithin ℝ H upperHalf z I = g z) ∧
      ∀ e, ∃ ρ : ℝ, IsExpDecaying (endSign e) fun w =>
        H (endPoint x e w) - (κ e * w + a e + ρ) := by
  obtain ⟨H, hH, hHℓ, hHE⟩ := exists_eq_ends hx hℓ hE
  have hd : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ H upperHalf z 1 +
      I * fderivWithin ℝ H upperHalf z I) (puncturedHalf x) :=
    ((contDiffOn_fderivWithin hH).clm_apply contDiffOn_const).add
      (contDiffOn_const.mul ((contDiffOn_fderivWithin hH).clm_apply contDiffOn_const))
  have hHd (e) : IsExpDecaying (endSign e) fun w => H (endPoint x e w) - (κ e * w + a e) := by
    obtain ⟨R, hR⟩ := exists_forall_of_endNhds (hHE e)
    exact (hEd e).congr (R := R) fun w _ hw => by rw [hR w hw]
  have ha (e) : ContDiff ℝ ∞ fun w : ℂ => κ e * w + a e := by fun_prop
  have hc (e : Option (Fin k)) : ContDiff ℝ ∞ fun z : ℂ => conj (z - (e.elim 0 x : ℝ)) :=
    Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨h, hh, hr, heq, he⟩ := exists_scalar_solution (hg.sub hd) fun e => by
    refine (isExpDecaying_add_smul ((hc e).contDiffOn.mul hg) ((hc e).contDiffOn.mul hd) (e := e)
      ?_ ?_ (-1)).congr (R := 0) fun w _ _ => ?_
    · simpa [endPoint] using hgd e
    · obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hH e
      obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint x e
      have hs := hR.sub (ha e).contDiffOn
      let L : ℂ × (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) + I • ContinuousLinearMap.apply ℝ ℂ I).comp
          (.snd ℝ _ _)
      refine ((isEndBounded_const (endSign e) L).clm_apply (endSign_eq e)
        ((hHd e).prodMk_fderivWithin hs) (R := R) fun w hw => ((contDiffWithinAt_of_end hs hw.1
          hw.2).prodMk ((contDiffWithinAt_of_end hs hw.1 hw.2).fderivWithin_right
            uniqueDiffOn_endStrip (by simp) hw.1)).mono fun _ h => h.1).congr (R := max R R')
              fun w hw hw' => ?_
      have h1 : HasFDerivAt (fun w : ℂ => κ e * w + a e) ((κ e : ℂ) • (.id ℝ ℂ)) w :=
        ((hasFDerivAt_id w).const_mul (κ e : ℂ)).add_const (a e)
      have h2 := fderivWithin_fun_sub (uniqueDiffOn_endStrip w hw) ((contDiffWithinAt_of_end hR hw
        ((le_max_left _ _).trans_lt hw')).differentiableWithinAt (by simp))
        h1.differentiableAt.differentiableWithinAt
      rw [h1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_endStrip w hw)] at h2
      have h3 : endPoint x e w - (e.elim 0 x : ℝ) = Complex.exp w := add_sub_cancel_left _ _
      show _ = fderivWithin ℝ (fun w => H (endPoint x e w) - (κ e * w + a e)) endStrip w 1 +
        I • fderivWithin ℝ (fun w => H (endPoint x e w) - (κ e * w + a e)) endStrip w I
      rw [h2, h3]
      refine (conj_exp_mul_fderivWithin hH (.id ℝ ℂ) hw
        (hR' ⟨hw, (le_max_right _ _).trans_lt hw'⟩)).trans ?_
      simp only [ContinuousLinearMap.id_apply, sub_apply, smul_apply, smul_eq_mul]
      linear_combination (κ e : ℂ) * Complex.I_mul_I
    · simp [endPoint]
      ring
  refine ⟨fun z => H z + h z, hH.add hh, fun s hs => ?_, fun z hz => ?_, fun e => ?_⟩
  · rw [Complex.add_im, hHℓ s hs, hr s hs, add_zero]
  · have hz' := puncturedHalf_mem_nhdsWithin hz
    rw [fderivWithin_fun_add (uniqueDiffOn_upperHalf z hz.1)
      (((hH z hz).mono_of_mem_nhdsWithin hz').differentiableWithinAt (by simp))
      (((hh z hz).mono_of_mem_nhdsWithin hz').differentiableWithinAt (by simp))]
    simp only [add_apply]
    linear_combination heq z hz
  · obtain ⟨ρ, hρ⟩ := he e
    obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hH e
    obtain ⟨R', hR'⟩ := exists_contDiffOn_comp_endPoint hh e
    refine ⟨ρ, ((hHd e).add hρ (hR.sub (ha e).contDiffOn) (hR'.sub contDiffOn_const)).congr
      (R := 0) fun w _ _ => ?_⟩
    rw [Pi.add_apply]
    ring

end KnotContact

end
