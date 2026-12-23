/-
The cylinder over the end of a capping operator.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ConicTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndCylinder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MatchedTargets

/-!
# Cylinders over chords

A capping operator of a chord is the linearised equation of the cylinder over this chord outside a
disc.  So the cylinder over its end is this equation on the whole half plane.

## Main results

* `KnotContact.EndOperator.IsStatic.cylinder_congr`: the radius does not matter.
* `KnotContact.EndOperator.IsStaticBeyond.cylinder_eq`: the linearised equation of the cylinder over
  a chord.
-/

open Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {C : EndOperator}
  {R R' : ℝ} {c : LinkChord K p}

/-- The cylinder over an end does not depend on the radius. -/
theorem EndOperator.IsStatic.cylinder_congr (h : C.IsStatic R) (h' : C.IsStatic R') (r : Vec) :
    (C.cylinder R r).frame = (C.cylinder R' r).frame ∧
      EqOn (C.cylinder R r).potential (C.cylinder R' r).potential (upperHalf \ {0}) := by
  refine ⟨funext fun s => ?_, fun z hz => ?_⟩
  · change C.frame (if 0 ≤ s then R else -R) = C.frame (if 0 ≤ s then R' else -R')
    split_ifs
    exacts [h'.frame_eq h, h'.frame_neg_eq h]
  · have h0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz.2
    have h1 (R : ℝ) : (C.cylinder R r).potential z =
        ‖z‖⁻¹ • R • C.potential (R * ((‖z‖⁻¹ : ℝ) * z)) := by
      change (R / ‖z‖) • C.potential ((R / ‖z‖ : ℝ) * z) = _
      rw [smul_smul, ← mul_assoc, ← Complex.ofReal_mul, div_eq_mul_inv, mul_comm ‖z‖⁻¹]
    rw [h1, h1, h'.smul_potential_eq h]
    · simpa [upperHalf] using mul_nonneg (inv_nonneg.2 h0.le) hz.1
    · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

/-- **The linearised equation of the cylinder over a chord** is that over the end of its capping
operators. -/
theorem EndOperator.IsStaticBeyond.cylinder_eq (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p)
    (h : C.IsStaticBeyond J (c.cylinder false) (linkCondition K p J c.start)
      (linkCondition K p J c.finish) R) (r : Vec) :
    (∀ s : ℝ, s ≠ 0 → (C.cylinder R r).frame s =
      (linkTarget K p J).boundaryFrame (fun z => c.cylinder false (halfLog z)) s) ∧
    EqOn (C.cylinder R r).potential
      ((linkTarget K p J).potential fun z => c.cylinder false (halfLog z)) (upperHalf \ {0}) := by
  have hT := isComplex_linkTarget (K := K) (p := p) hJ
  have hU := c.isCylinderMap false
  have hs {x : Phase} {a s : ℝ} (ha : 0 < a) (hx : x ∈ conormalCone K ∪ fibreCone p)
      (hxs : c.cylinder false (halfLog s) = scaleFibre a x) : linkCondition K p J x =
        (linkTarget K p J).boundaryFrame (fun z => c.cylinder false (halfLog z)) s := by
    have h0 := (Compactness.isLagrangianCone_union hp).subset hx
    have h1 := (FramedTarget.IsConic.matchesAt (isConic_linkTarget hJ hp) ha h0).boundaryFrame_eq
      hT hT ha h0 hx
    rw [← hxs] at h1
    exact h1.symm
  refine ⟨fun s h0 => ?_, fun z hz => ?_⟩
  · have h1 : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
    have h2 := hU.eq_scaleFibre (halfLog s)
    rw [halfLog_im h1 (Complex.ofReal_ne_zero.2 h0)] at h2
    change C.frame (if 0 ≤ s then R else -R) = _
    split_ifs with h4
    · rw [Complex.arg_ofReal_of_nonneg h4, c.cylinder_zero_mul_I] at h2
      rw [h.2.1 R le_rfl]
      exact hs (Real.exp_pos _) (Compactness.union_subset_union c.start_mem) h2
    · rw [Complex.arg_ofReal_of_neg (not_le.1 h4), c.cylinder_pi_mul_I] at h2
      rw [h.2.2.1 (-R) le_rfl]
      exact hs (Real.exp_pos _) (Compactness.union_subset_union c.finish_mem) h2
  · obtain ⟨w, hw, rfl, -⟩ := exists_exp_eq hz.1 hz.2
    have h0 : conj (Complex.exp w) ≠ 0 := (map_ne_zero _).2 (Complex.exp_ne_zero w)
    have h1 := FramedTarget.potential_of_eq_cylinder hT (isInvariant_linkTarget hJ) hU
      (c.fderiv_cylinder hJ false) one_pos (x := 0)
      (u := fun z => c.cylinder false (halfLog z)) (fun w hw => by
        rw [Complex.ofReal_zero, zero_add, halfLog_exp hw.1 hw.2]
        simp [scaleFibre]) hw
    rw [Complex.ofReal_zero, zero_add] at h1 ⊢
    have h2 := EndOperator.conj_smul_potential_cylinder (C := C) (R := R) (r := r) w
    have h3 : w.im ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩
    have h4 : (R * Complex.exp (w.im * Complex.I) : ℂ) ∈ upperHalf := by
      change 0 ≤ (R * Complex.exp (w.im * Complex.I) : ℂ).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg h.1.le (Real.sin_nonneg_of_mem_Icc hw)
    refine smul_right_injective _ h0 (h2.trans (Eq.trans ?_ h1.symm))
    ext1 v
    rw [smul_apply, h.2.2.2 _ h4 (by simp [abs_of_pos h.1]), smul_inv_smul₀ (by simp [h.1.ne']),
      Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I h.1 h3]
    rfl

end KnotContact

end
