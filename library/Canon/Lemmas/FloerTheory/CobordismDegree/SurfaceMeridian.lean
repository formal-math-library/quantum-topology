/-
The meridian of a curve on a Heegaard surface and the dual map of the curve.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.DualMap
import Canon.Lemmas.FloerAnalysis.Contact.TubeOrientation
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.HeegaardFloer.Exchange
import Canon.Lemmas.Knot.TubeFlipOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Meridians of curves on a Heegaard surface

A positively oriented tube of a curve on a Heegaard surface reads the two bodies as half planes.
The surface is the real axis, which crosses the curve from the left to the right.  A map which is
one on the upper half of the meridian and on the lower half the inverse of the dual map, read along
the real axis, has degree `-1`.

## Main results

* `FloerTheory.CobordismDegree.exists_transverseLine`: the real axis of the tube on the surface.
* `FloerTheory.CobordismDegree.degree_eq_neg_one`: the degree along the meridian.
-/

open Set Filter Topology Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.CobordismDegree

/-- **The degree along the meridian.**  Let `f` take the value `-1` at zero only and let its
imaginary part change from positive to negative there.  A map of the circle which is one on the
upper half and the inverse of `f` at twice the real part on the lower half has degree `-1`. -/
theorem degree_eq_neg_one {f : ℝ → Circle} (h0 : ∀ s, f s = -1 ↔ s = 0)
    (hf : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s * (f (Real.sin s) : ℂ).im < 0) {c : C(Circle, Circle)}
    (hc : ∀ u : Circle, 0 ≤ (u : ℂ).im → c u = 1)
    (hc' : ∀ u : Circle, (u : ℂ).im < 0 → c u = (f (2 * (u : ℂ).re))⁻¹) :
    Circle.degree c = -1 := by
  let z : Circle := Circle.exp (-(π / 2))
  have hz : ∀ t, Circle.exp t = z → ∀ u, (Circle.exp u : ℂ).re = Real.sin (u - t) ∧
      (Circle.exp u : ℂ).im = -Real.cos (u - t) := fun t ht u => by
    have h : Circle.exp u = Circle.exp (u - t - π / 2) := by
      rw [sub_eq_add_neg (u - t), Circle.exp_add, show Circle.exp (-(π / 2)) = _ from ht.symm,
        ← Circle.exp_add, sub_add_cancel]
    rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    exact ⟨rfl, rfl⟩
  have hsq : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith [sq (u : ℂ).re, sq (u : ℂ).im]
  have hz0 := hz (-(π / 2)) rfl (-(π / 2))
  rw [sub_self, Real.sin_zero, Real.cos_zero] at hz0
  have hroot : ∀ u, c u = -1 ↔ u = z := fun u => by
    rcases le_or_gt 0 (u : ℂ).im with h | h
    · refine iff_of_false (fun h1 => ?_) ?_
      · have := congrArg (fun z : Circle => (z : ℂ).re) ((hc u h).symm.trans h1)
        norm_num at this
      · rintro rfl
        linarith [hz0.2]
    · rw [hc' u h, inv_eq_iff_eq_inv, inv_neg, inv_one, h0, mul_eq_zero_iff_left two_ne_zero]
      refine ⟨fun h1 => Circle.ext (Complex.ext (h1.trans hz0.1.symm) ?_), ?_⟩
      · have h2 := hsq u
        rw [h1] at h2
        rw [hz0.2]
        nlinarith
      · rintro rfl
        exact hz0.1
  have hev : ∀ t, Circle.exp t = z → ∀ᶠ u in 𝓝[≠] t, (u - t) * (c (Circle.exp u) : ℂ).im > 0 :=
      fun t ht => by
    have h1 : Tendsto (fun u => Real.arcsin (2 * Real.sin (u - t))) (𝓝[≠] t) (𝓝[≠] 0) := by
      have h := ((Real.hasDerivAt_arcsin (x := 2 * Real.sin (t - t)) (by simp) (by simp)).comp t
        (((hasDerivAt_id t).sub_const t).sin.const_mul 2)).tendsto_nhdsNE (by simp)
      simpa [comp_def] using h
    filter_upwards [h1.eventually hf, nhdsWithin_le_nhds (Ioo_mem_nhds
      (show t - 1 / 2 < t by simp) (show t < t + 1 / 2 by simp)), self_mem_nhdsWithin]
      with u hu hu' (hne : u ≠ t)
    have h5 := abs_lt.1 ((Real.abs_sin_lt_abs (sub_ne_zero.2 hne)).trans
      (abs_lt.2 ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ : |u - t| < 1 / 2))
    rw [Real.sin_arcsin (by linarith [h5.1]) (by linarith [h5.2])] at hu
    obtain ⟨h2, h3⟩ := hz t ht u
    have hπ := Real.pi_gt_three
    have h4 : 0 < Real.cos (u - t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    rw [hc' _ (by linarith), h2, Circle.coe_inv_eq_conj, Complex.conj_im]
    rcases lt_or_gt_of_ne hne with h | h
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := u - t) (by linarith) (by linarith [hu'.1])
      have := Real.arcsin_lt_zero.2 (mul_neg_of_pos_of_neg two_pos this)
      nlinarith
    · have := Real.sin_pos_of_pos_of_lt_pi (x := u - t) (by linarith) (by linarith [hu'.2])
      have := Real.arcsin_pos.2 (mul_pos two_pos this)
      nlinarith
  have := FloerAnalysis.BDC.degree_eq_sum_of_crossings (φ := c) (fun _ : Unit => z)
    (injective_of_subsingleton _) (fun u => by simp [hroot]) (fun _ => -1)
    (fun _ t ht => by
      filter_upwards [nhdsGT_le_nhdsNE t (hev t ht), self_mem_nhdsWithin] with u hu (hu' : t < u)
      have := (pos_iff_pos_of_mul_pos hu).1 (sub_pos.2 hu')
      simpa using this)
    (fun _ t ht => by
      filter_upwards [nhdsLT_le_nhdsNE t (hev t ht), self_mem_nhdsWithin] with u hu (hu' : u < t)
      have := neg_of_mul_pos_right hu (sub_neg.2 hu').le
      simpa using this)
  simpa using this

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {H₁ H₂ : Set M} {ι : S → M}
  {K : Knot.Link (𝓡 3) M 1} {U : Knot.Tube K}

/-- **The real axis of a surface tube.**  A positively oriented tube of a curve on the Heegaard
surface which reads the bodies as half planes has a smooth line on the surface as its real axis,
and this line crosses the curve positively. -/
theorem exists_transverseLine (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hU : FloerLinks.Greene.IsSurfaceTube H₁ H₂ U) (hUo : U.PreservesOrientation o)
    {b : Circle → S} (hb : ∀ t, ι (b (Circle.exp t)) = K 0 t) :
    ∃ x : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ x ∧ (∀ s : ℝ, ι (x s) = U 0 (0, (s : ℂ))) ∧
      0 < (conj (velocity b 1) * velocity (fun u : Circle => x (u : ℂ).im) 1).im := by
  have : Nonempty S := ⟨b 1⟩
  have h' := Reversal.isSurfaceComplexStructure_exchange h
  have h₁ : ∀ (t : ℝ) (w : ℂ), U.rev 0 (t, w) ∈ H₂ ↔ w.im ≤ 0 := fun t w => by
    rw [U.rev_apply, (hU _ _).2, Complex.conj_im, Left.nonneg_neg_iff]
  have h₂ : ∀ (t : ℝ) (w : ℂ), U.rev 0 (t, w) ∈ H₁ ↔ 0 ≤ w.im := fun t w => by
    rw [U.rev_apply, (hU _ _).1, Complex.conj_im, Left.neg_nonpos_iff]
  have hγ := Contact.comp_tubeCoord h'.range_eq h₁ h₂ 0
  have hγs := Contact.contMDiff_tubeCoord h' h₁ h₂ 0
  obtain ⟨D, hD, hDd⟩ := Contact.exists_hasFDerivAt_tubeCoord (hUo.rev) h' h₁ h₂ 0
  set γ := Contact.tubeCoord ι U.rev 0 0
  refine ⟨fun s => γ s, hγs.comp Complex.ofRealCLM.contDiff.contMDiff, fun s => ?_, ?_⟩
  · rw [hγ, Contact.planeMap, U.rev_apply]
    simp
  have hbγ : ∀ θ : ℝ, b (Circle.exp θ) = γ (((-θ : ℝ) : ℂ) * Complex.I) := fun θ =>
    h.isEmbedding.injective (by
      rw [hγ, hb, ← U.core, Contact.planeMap, U.rev_apply]
      simp)
  have hb1 : b 1 = γ 0 := by simpa using hbγ 0
  have key : ∀ {f : ℝ → ℂ} {v : ℂ}, HasDerivAt f v 0 → f 0 = 0 →
      deriv (fun θ => chartAt ℂ (γ 0) (γ (f θ))) 0 = D v := fun {f v} hf hf0 => by
    have hD' : HasFDerivAt (fun ζ => chartAt ℂ (γ 0) (γ ζ)) D (f 0) := by rwa [hf0]
    exact (hD'.comp_hasDerivAt (0 : ℝ) hf).deriv
  have hvb : velocity b 1 = D (-Complex.I) := by
    simp only [velocity, one_mul, hbγ, hb1]
    refine key ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.ofReal_comp).mul_const Complex.I
  have hvx : velocity (fun u : Circle => γ ((u : ℂ).im : ℂ)) 1 = D 1 := by
    simp only [velocity, one_mul, Circle.coe_one, Complex.one_im, Complex.ofReal_zero,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact key (by simpa using (Real.hasDerivAt_sin 0).ofReal_comp) (by simp)
  rw [hvb, hvx]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two] at hD
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.mul_im] at hD ⊢
  linarith

end FloerTheory.CobordismDegree

end
