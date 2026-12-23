/-
The critical points of a function with a bump at a saddle.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Bordism.OpenSurgery.Tube
import Canon.Lemmas.Manifold.RadialShift
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.CrossingMap

/-!
# The slope at a saddle with a bump

A flat bump is smooth and does not change the critical points at a saddle.
-/

open Set Function Metric Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {m p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {f : X → ℝ} {φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))} {e R : ℝ} {x : X}

/-- The slope of the profile. -/
theorem exists_hasDerivAt_profile (he : 0 ≤ e) (hR : 0 < R) (s : ℝ) :
    ∃ d, |d| * R ≤ 6 * e ∧ HasDerivAt (profile e R) d s := by
  have h1 : HasDerivAt (fun s => 2 - 3 * s / R) (-(3 * 1 / R)) s :=
    (((hasDerivAt_id s).const_mul 3).div_const R).const_sub 2
  have h2 := ((Real.hasDerivAt_smoothTransition _).comp s h1).const_mul e
  refine ⟨_, ?_, h2⟩
  have h3 := Real.deriv_smoothTransition_le_two (2 - 3 * s / R)
  have h4 := Real.deriv_smoothTransition_nonneg (2 - 3 * s / R)
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg he, abs_of_nonneg h4, abs_of_pos (by positivity)]
  rw [show e * (deriv Real.smoothTransition (2 - 3 * s / R) * (3 * 1 / R)) * R =
    3 * e * deriv Real.smoothTransition (2 - 3 * s / R) by field_simp]
  nlinarith

namespace IsSaddle

/-- The bump is smooth. -/
theorem contMDiff_dent [T2Space X] (h : IsSaddle m f φ R) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (dent φ e R) := fun x => by
  by_cases hx : x ∈ φ.source
  · have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (p + 1)) ×
        EuclideanSpace ℝ (Fin (q + 1)) => profile e R (sizeSq w) := (contDiff_profile e R).comp
      (((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd))
    refine ((h1.contMDiff.comp_contMDiffOn h.contMDiffOn).contMDiffAt
      (φ.open_source.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h.isClosed_region.isOpen_compl.mem_nhds fun h1 => hx h1.1] with y hy
    exact dent_eq_zero h.pos hy

/-- Away from the saddle point the function with a bump is not critical in the chart. -/
theorem mfderiv_ne_zero (h : IsSaddle m f φ R) (he : 0 < e) (heR : 6 * e < R) {g : X → ℝ}
    (hg : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x) (hx : x ∈ φ.source) (hx0 : φ x ≠ 0) {t a : ℝ}
    (ht : |t| ≤ 1) (hgx : ∀ y ∈ φ.source, g y = f y + t * dent φ e R y + a) :
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x ≠ 0 := by
  set w := φ x
  let γ : ℝ → EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) := fun l =>
    ((1 - l) • w.1, (1 + l) • w.2)
  have hγ : ContDiff ℝ ∞ γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).prodMk
      ((contDiff_const.add contDiff_id).smul contDiff_const)
  have hγ0 : γ 0 = w := by
    show ((1 - (0 : ℝ)) • w.1, (1 + (0 : ℝ)) • w.2) = w
    rw [sub_zero, add_zero, one_smul, one_smul]
  have hw : w ∈ φ.target := φ.map_source hx
  have hpos : 0 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
    by_contra h1
    have h2 : ‖w.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
    have h3 : ‖w.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
    exact hx0 (Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
      (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)))
  -- the function along a curve
  obtain ⟨d, hd, hdp⟩ := exists_hasDerivAt_profile he.le h.pos (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
  have h1 : HasDerivAt (fun l : ℝ => (1 - l) ^ 2 * ‖w.1‖ ^ 2) (-2 * ‖w.1‖ ^ 2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).mul_const (‖w.1‖ ^ 2)
    simpa using this
  have h2 : HasDerivAt (fun l : ℝ => (1 + l) ^ 2 * ‖w.2‖ ^ 2) (2 * ‖w.2‖ ^ 2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖w.2‖ ^ 2)
    simpa using this
  have h3 : HasDerivAt
      (fun l : ℝ => profile e R ((1 - l) ^ 2 * ‖w.1‖ ^ 2 + (1 + l) ^ 2 * ‖w.2‖ ^ 2))
      (d * (-2 * ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2)) 0 :=
    HasDerivAt.comp (h₂ := profile e R) (0 : ℝ) (by simpa using hdp) (h1.add h2)
  have h4 := ((h2.sub h1).add (h3.const_mul t)).add_const a
  have hval : ∀ᶠ l in 𝓝 (0 : ℝ), γ l ∈ φ.target :=
    hγ.continuous.continuousAt (φ.open_target.mem_nhds (by rwa [hγ0]))
  have hcomp : HasDerivAt (g ∘ φ.symm ∘ γ) (2 * ‖w.2‖ ^ 2 - -2 * ‖w.1‖ ^ 2 +
      t * (d * (-2 * ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2))) 0 := by
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hval] with l hl
    have h5 : ‖(γ l).1‖ ^ 2 = (1 - l) ^ 2 * ‖w.1‖ ^ 2 := by
      show ‖(1 - l) • w.1‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h6 : ‖(γ l).2‖ ^ 2 = (1 + l) ^ 2 * ‖w.2‖ ^ 2 := by
      show ‖(1 + l) • w.2‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    show g (φ.symm (γ l)) = _
    rw [hgx _ (φ.map_target hl), h.apply_symm hl, dent_symm hl, sizeSq, h5, h6]
    rfl
  have hx' : (φ.symm ∘ γ) 0 = x := by
    show φ.symm (γ 0) = x
    rw [hγ0, φ.left_inv hx]
  have hsurj := surjective_mfderiv_of_hasDerivAt_comp (by rwa [hx'])
    (((h.isLocalDiffeomorphAt_symm hw).mdifferentiableAt (by simp)).comp_of_eq (0 : ℝ)
      (hγ.contMDiff.mdifferentiableAt (by simp)) hγ0) hcomp ?_ hx'
  · intro h0
    obtain ⟨v, hv⟩ := hsurj (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one (α := ℝ) hv
  · have h7 : |t * d| < 1 := by
      rw [abs_mul]
      have h8 : |d| * R < 1 * R := by linarith
      nlinarith [lt_of_mul_lt_mul_right h8 h.pos.le, abs_nonneg d, abs_nonneg t]
    obtain ⟨h9, h10⟩ := abs_lt.1 h7
    have h11 := sq_nonneg ‖w.1‖
    have h12 := sq_nonneg ‖w.2‖
    rw [show 2 * ‖w.2‖ ^ 2 - -2 * ‖w.1‖ ^ 2 + t * (d * (-2 * ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2)) =
      2 * (1 + t * d) * ‖w.2‖ ^ 2 + 2 * (1 - t * d) * ‖w.1‖ ^ 2 by ring]
    rcases h11.lt_or_eq with h13 | h13
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h12)
        (mul_pos (by linarith) h13)).ne'
    · exact (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
        (mul_nonneg (by linarith) h11)).ne'

end IsSaddle

end FurtherTheorems.StableTheory
