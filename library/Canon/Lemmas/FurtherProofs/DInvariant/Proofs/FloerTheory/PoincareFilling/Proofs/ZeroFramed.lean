import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.LinkingDeterminant
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.Basic

/-!
# Circles over real points of the plane

Two circles `φ ↦ sphereCoord (φ, c)` over real points do not link when the segment of multiples
of the first point by numbers in `(0, 1]` misses the second: the second circle bounds a disc off
the first.  So the tube of the key chain is zero-framed.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.PoincareFilling.sphereLinkingNumber_eq_zero_of_real`: the
  criterion.
* `FurtherProofs.DInvariant.FloerTheory.PoincareFilling.isZeroFramed_keyChain_tube`: the tube of the
  key chain. -/

open Set Metric Function

open scoped Manifold ContDiff

open Manifold3.KeyChain

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.PoincareFilling

/-- Two circles over real points in the coordinates of the key chain do not link when no multiple
by a number in `(0, 1]` of the first point is the second one. -/
theorem sphereLinkingNumber_eq_zero_of_real {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (j k : Fin n)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) {c r a b : ℝ} (hr : r ≠ 0)
    (hr4 : |r| < 4) (hne : ∀ N ∈ Ioc (0 : ℝ) 1, r ≠ c * N)
    (hj : ∀ t, (L j t : EuclideanSpace ℝ (Fin 4)) = e (coordFun (t + a, (c : ℂ))))
    (hk : ∀ t, (L k t : EuclideanSpace ℝ (Fin 4)) = e (coordFun (t + b, (r : ℂ)))) :
    L.sphereLinkingNumber j k = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hρ : 0 < 1 - r ^ 2 / 16 := by nlinarith [abs_lt.1 hr4]
  set ρ := √(1 - r ^ 2 / 16)
  have hρ2 : ρ ^ 2 = 1 - r ^ 2 / 16 := Real.sq_sqrt hρ.le
  let u : ℂ → ℂ := fun w => w * Complex.exp ((b : ℂ) * Complex.I)
  let v : ℂ → EuclideanSpace ℝ (Fin 4) := fun w =>
    !₂[r / 4, 0, ρ * (u w).re, ρ * (u w).im]
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_euclidean.2 fun i => ?_
    have hu : ContDiff ℝ ∞ u := contDiff_id.mul contDiff_const
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.mul (Complex.reCLM.contDiff.comp hu)
    · exact contDiff_const.mul (Complex.imCLM.contDiff.comp hu)
  have hv0 : ∀ w, v w ≠ 0 := fun w h => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
    simp [v, hr] at this
  have hvn : ∀ w, ‖v w‖ ^ 2 = r ^ 2 / 16 + ρ ^ 2 * ‖w‖ ^ 2 := fun w => by
    have hu : ‖u w‖ = ‖w‖ := by simp [u, Complex.norm_exp_ofReal_mul_I]
    rw [← hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_four]
    ring
  let f : ℂ → EuclideanSpace ℝ (Fin 4) := fun w => e (‖v w‖⁻¹ • v w)
  have hf : ContDiff ℝ ∞ f :=
    e.contDiff.comp (((hv.norm ℝ hv0).inv fun w => norm_ne_zero_iff.2 (hv0 w)).smul hv)
  have hfm : ∀ w, f w ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun w => by
    simp [f, norm_smul, hv0 w]
  refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc L j k
    (d := Set.codRestrict f _ hfm) (hf.contMDiff.codRestrict_sphere hfm) (fun t => ?_) ?_
  · refine Subtype.ext ?_
    rw [hk, val_codRestrict_apply]
    have hn : ‖v (Complex.exp (t * Complex.I))‖ = 1 := by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, hvn,
        Complex.norm_exp_ofReal_mul_I, hρ2]
      ring
    simp only [f, hn, inv_one, one_smul]
    congr 1
    have hu : u (Complex.exp (t * Complex.I)) = Complex.exp (((t + b : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ext i
    fin_cases i <;>
      simp only [v, coordFun, hu, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_div, zero_pow two_ne_zero, add_zero] <;> rfl
  · rintro w hw ⟨t, ht⟩
    have h := congrArg Subtype.val ht
    rw [hj, val_codRestrict_apply] at h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) (e.injective h)
    simp [coordFun, v] at h0
    have hN : ‖v w‖ ≤ 1 := by
      have hw' : ‖w‖ ≤ 1 := by simpa using hw
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero, hvn, hρ2]
      nlinarith [pow_le_one₀ (norm_nonneg w) hw' (n := 2)]
    refine hne ‖v w‖ ⟨norm_pos_iff.2 (hv0 w), hN⟩ ?_
    change c / 4 = ‖v w‖⁻¹ * (r / 4) at h0
    rw [show c = ‖v w‖⁻¹ * r by linarith, mul_right_comm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 w)), one_mul]

/-- The tube of the key chain is zero-framed. -/
theorem isZeroFramed_keyChain_tube : tube.IsZeroFramed := by
  rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair]
  intro i
  have hσ : ∀ k m : ℝ, squash k m 1 = ((k / √(1 + m) : ℝ) : ℂ) := fun k m => by
    simp [squash, Complex.real_smul]
  have hn : ∀ w : ℂ, ∀ t, ‖(discPoint i (t, w)).2‖ < 4 := fun w t => norm_discPoint_lt i (t, w)
  have hs : 0 < factor i / √(1 + weight i) := by
    have := factor_pos i
    have := weight_pos i
    positivity
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ centre i = c := by
    fin_cases i
    exacts [⟨0, le_rfl, by simp [centre]⟩, ⟨0, le_rfl, by simp [centre]⟩,
      ⟨3 / 4, by norm_num, by simp [centre]⟩]
  set r : ℝ := c + factor i / √(1 + weight i) with hr
  have h1 : centre i + squash (factor i) (weight i) 1 = (r : ℂ) := by
    rw [hc, hσ, hr]
    push_cast
    ring
  have hr4 : |r| < 4 := by
    have h := hn 1 0
    simp only [discPoint, h1, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ x, ‖(discPoint i x).2‖ < 4 →
        (tubeFun i x : EuclideanSpace ℝ (Fin 4)) = e (coordFun (discPoint i x)) := by
    fin_cases i
    exacts [⟨Manifold.swapPairs, fun x h => coe_coSphereCoord h⟩,
      ⟨LinearIsometryEquiv.refl ℝ _, fun x h => coe_sphereCoord h⟩,
      ⟨LinearIsometryEquiv.refl ℝ _, fun x h => coe_sphereCoord h⟩]
  have hj : ∀ (j : Fin 2) t, (tube.corePair i j t : EuclideanSpace ℝ (Fin 4)) =
      e (coordFun (discPoint i (t, ((j : ℕ) : ℂ)))) := fun j t => he _ (hn _ t)
  refine sphereLinkingNumber_eq_zero_of_real (tube.corePair i) 0 1 e (c := c) (a := 0) (b := 0)
    (by linarith) hr4 (fun N hN h => ?_) (fun t => ?_) (fun t => ?_)
  · nlinarith [mul_nonneg hc0 (sub_nonneg.2 hN.2)]
  · rw [hj]
    simp [discPoint, squash_zero, hc]
  · rw [hj]
    simp [discPoint, h1]

end FurtherProofs.DInvariant.FloerTheory.PoincareFilling

end
