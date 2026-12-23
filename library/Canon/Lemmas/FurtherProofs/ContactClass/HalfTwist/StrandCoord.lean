/-
The coordinates of a screw near its two strands.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Plane
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.StripPoint
import Canon.Manifold3.OrientedSurgery

/-!
# The coordinates of a screw near its two strands

* `HalfTwist.isLocalDiffeomorphAt_screwCoord`: the height and the disc coordinate at a strand are
  oriented coordinates of the screw.
* `HalfTwist.exp_mul_screwCoord`: in them the function of the screw is a positive multiple of the
  disc coordinate.
* `HalfTwist.exists_screwCoord_eq`: the points near the strands.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- The disc coordinate turned back by the height. -/
theorem norm_exp_mul (v : ℝ) (w : ℂ) : ‖Complex.exp (-(v * Complex.I)) * w‖ = ‖w‖ := by
  rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The map near the strand is inverse to the coordinates of the strand. -/
theorem endMap_screwCoord {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) : endMap 0 16 1 (screwCoord 1 p) = p := by
  obtain ⟨v, w⟩ := p
  have hn := norm_exp_mul v w
  set ξ := Complex.exp (-(v * Complex.I)) * w with hξ
  have hre : 0 < (1 - ξ).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.1 (Complex.abs_re_le_norm ξ)).2, show ‖w‖ < 1 from hp]
  have h0 : 1 - ξ ≠ 0 := fun h0 => by simp [h0] at hre
  have h1 : 1 + strandPoint ξ = (2 : ℝ) * (1 - ξ)⁻¹ := by
    rw [strandPoint]
    push_cast
    field_simp
    ring
  have harg : (1 + strandPoint ξ).arg = -(1 - ξ).arg := by
    rw [h1, Complex.arg_real_mul _ two_pos, Complex.arg_inv, if_neg]
    intro h2
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    rw [h2, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  have h2 : (strandPoint ξ - 1) / (strandPoint ξ + 1) = ξ := by
    rw [strandPoint]
    field_simp
    ring
  have h3 : screwCoord 1 (v, w) = (v + 2 * (1 - ξ).arg, strandPoint ξ) := by
    rw [screwCoord, Complex.ofReal_one, one_mul]
  rw [h3, endMap]
  simp only [harg, h2]
  refine Prod.ext ?_ ?_
  · simp
    ring
  · rw [show v + 2 * (1 - ξ).arg + 2 * -(1 - ξ).arg = v by ring, hξ, Complex.ofReal_one, one_mul,
      mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The coordinates of the strand are inverse to the map near the strand. -/
theorem screwCoord_endMap {q : ℝ × ℂ} (hq : 0 < q.2.re) :
    screwCoord 1 (endMap 0 16 1 q) = q ∧
      ‖(endMap 0 16 1 q).2‖ = ‖q.2 - 1‖ / ‖q.2 + 1‖ := by
  obtain ⟨τ, z⟩ := q
  have hre : 0 < (1 + z).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith [show 0 < z.re from hq]
  have h0 : z + 1 ≠ 0 := fun h0 => by simp [add_comm 1 z, h0] at hre
  set v := τ + 2 * (1 + z).arg with hv
  have he : endMap 0 16 1 (τ, z) =
      (v, (z - 1) / (z + 1) * Complex.exp (v * Complex.I)) := by
    rw [endMap]
    refine Prod.ext ?_ ?_
    · simp [hv]
      ring
    · simp [hv]
  have h1 : Complex.exp (-(v * Complex.I)) * ((z - 1) / (z + 1) * Complex.exp (v * Complex.I)) =
      (z - 1) / (z + 1) := by
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have h2 : 1 - (z - 1) / (z + 1) = (2 : ℝ) * (1 + z)⁻¹ := by
    rw [add_comm 1 z]
    push_cast
    field_simp
    ring
  have harg : (1 - (z - 1) / (z + 1)).arg = -(1 + z).arg := by
    rw [h2, Complex.arg_real_mul _ two_pos, Complex.arg_inv, if_neg]
    intro h2
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    rw [h2, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [screwCoord]
    simp only [h1, harg]
    refine Prod.ext ?_ ?_
    · simp only [hv]
      ring
    · have h3 : strandPoint ((z - 1) / (z + 1)) = z := by
        have h4 : 1 - (z - 1) / (z + 1) ≠ 0 := by
          rw [h2, add_comm 1 z]
          simp [h0]
        rw [strandPoint, div_eq_iff h4]
        field_simp
        ring
      simp only [h3, Complex.ofReal_one, one_mul]
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div]

/-- The coordinates of a strand are oriented and have a smooth inverse. -/
theorem isLocalDiffeomorphAt_screwCoord {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (screwCoord σ) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        (screwCoord σ) p := by
  have hre : 0 < (screwCoord 1 p).2.re := by
    rw [screwCoord, Complex.ofReal_one, one_mul]
    exact re_strandPoint_pos (by rwa [norm_exp_mul])
  have hslit : ∀ q ∈ {q : ℝ × ℂ | 0 < q.2.re}, 1 + q.2 ∈ Complex.slitPlane := fun q hq => Or.inl (by
    rw [Complex.add_re, Complex.one_re]
    linarith [show 0 < q.2.re from hq])
  have hU : Convex ℝ {q : ℝ × ℂ | 0 < q.2.re} := convex_halfSpace_gt
    (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).isLinear 0
  have hend : ∀ q ∈ {q : ℝ × ℂ | 0 < q.2.re}, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (endMap 0 16 1) q := fun q hq =>
    isLocalDiffeomorphAt_endMap 0 (by norm_num) one_ne_zero (hslit q hq)
  have hid : endMap 0 16 1 ∘ screwCoord 1 =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    exact endMap_screwCoord hq
  have hcont : ContinuousAt (screwCoord 1) p := by
    have h1 : ContinuousAt (fun q : ℝ × ℂ => Complex.exp (-(q.1 * Complex.I)) * q.2) p := by
      fun_prop
    have h2 : 1 - Complex.exp (-(p.1 * Complex.I)) * p.2 ∈ Complex.slitPlane := Or.inl (by
      have := (abs_le.1 (Complex.abs_re_le_norm (Complex.exp (-(p.1 * Complex.I)) * p.2))).2
      rw [norm_exp_mul] at this
      rw [Complex.sub_re, Complex.one_re]
      linarith)
    exact (continuousAt_fst.add (continuousAt_const.mul ((Complex.continuousAt_arg h2).comp
      (f := fun q : ℝ × ℂ => 1 - Complex.exp (-(q.1 * Complex.I)) * q.2)
      (continuousAt_const.sub h1)))).prodMk (continuousAt_const.mul
        ((continuousAt_const.add h1).div (continuousAt_const.sub h1)
          (Complex.slitPlane_ne_zero h2)))
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (screwCoord 1) p :=
    IsLocalDiffeomorphAt.of_comp_left hcont (hend _ hre)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞).isLocalDiffeomorph p) hid.symm)
  have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) (screwCoord 1) p := by
    refine Manifold.Orientation.PreservesAt.of_comp_left
      (Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        hU.isPreconnected hend (x₀ := (0, 1)) (by simp)
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
          (det_fderiv_endMap_pos 0 (by norm_num) one_ne_zero)) hre)
      ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq hid.symm)
      ((hend _ hre).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  rcases hσ with rfl | rfl
  · exact ⟨h1, h2⟩
  · let N : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.neg ℝ)
    have hN : screwCoord (-1) = N ∘ screwCoord 1 := funext screwCoord_neg_one
    rw [hN]
    refine ⟨IsLocalDiffeomorphAt.comp _ _ h1 (N.toDiffeomorph.isLocalDiffeomorph _), ?_⟩
    refine Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_) h2
      N.toContinuousLinearMap.mdifferentiableAt (h1.mdifferentiableAt (by simp))
    rw [N.fderiv]
    refine (det_triangular_real_complex (b := 1) (c := -1) 0 fun v => ?_).symm.subst
      (motive := fun x => 0 < x) (by norm_num)
    exact Prod.ext (by simp [N]) (by simp [N])

/-- In the coordinates of a strand the function of the screw is a positive multiple of the disc
coordinate. -/
theorem exp_mul_screwCoord {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ Complex.exp ((screwCoord σ p).1 * Complex.I) * ((screwCoord σ p).2 ^ 2 - 1) =
      c • p.2 := by
  obtain ⟨v, w⟩ := p
  have hn := norm_exp_mul v w
  set ξ := Complex.exp (-(v * Complex.I)) * w with hξ
  have h0 : 1 - ξ ≠ 0 := fun h0 => by
    rw [← sub_eq_zero.1 h0, norm_one] at hn
    exact (show ‖w‖ < 1 from hp).ne hn.symm
  have hc : 0 < ‖1 - ξ‖ := norm_pos_iff.2 h0
  have hc' : ((‖1 - ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine ⟨4 / ‖1 - ξ‖ ^ 2, by positivity, ?_⟩
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  have h1 : Complex.exp ((1 - ξ).arg * Complex.I) = (1 - ξ) / ‖1 - ξ‖ := by
    rw [eq_div_iff hc', mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have h2 : Complex.exp ((v + 2 * (1 - ξ).arg : ℝ) * Complex.I) =
      Complex.exp (v * Complex.I) * ((1 - ξ) / ‖1 - ξ‖) ^ 2 := by
    rw [← h1, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : w = Complex.exp (v * Complex.I) * ξ := by
    rw [hξ, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  show Complex.exp ((v + 2 * (1 - ξ).arg : ℝ) * Complex.I) * ((σ * strandPoint ξ) ^ 2 - 1) = _ • w
  rw [h2, mul_pow, hσ2, one_mul, strandPoint, Complex.real_smul]
  refine Eq.trans ?_ (congrArg _ h3.symm)
  push_cast
  field_simp
  ring

/-- The points near the strands have small disc coordinates at one of the strands. -/
theorem exists_screwCoord_eq {q : ℝ × ℂ} (hq : ‖q.2 ^ 2 - 1‖ < 1) :
    ∃ (σ : ℝ) (p : ℝ × ℂ), (σ = 1 ∨ σ = -1) ∧ screwCoord σ p = q ∧ ‖p.2‖ ≤ ‖q.2 ^ 2 - 1‖ ∧
      |p.1 - q.1| ≤ 4 * ‖q.2 ^ 2 - 1‖ := by
  obtain ⟨τ, z⟩ := q
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < (σ * z).re := by
    have h0 : z.re ≠ 0 := fun h0 => by
      have h1 := (abs_lt.1 ((Complex.abs_re_le_norm (z ^ 2 - 1)).trans_lt hq)).1
      rw [sq, Complex.sub_re, Complex.mul_re, h0, Complex.one_re] at h1
      nlinarith [mul_self_nonneg z.im]
    rcases h0.lt_or_gt with h1 | h1
    · exact ⟨-1, Or.inr rfl, by simpa using h1⟩
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  have hsq : ‖σ * z - 1‖ * ‖σ * z + 1‖ = ‖z ^ 2 - 1‖ := by
    rw [← norm_mul]
    congr 1
    linear_combination z ^ 2 * hσ2
  have h1 : 1 ≤ ‖σ * z + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    linarith
  obtain ⟨he, hn⟩ := screwCoord_endMap (q := (τ, σ * z)) hσz
  have h2 : ‖σ * z - 1‖ ≤ ‖z ^ 2 - 1‖ := by
    rw [← hsq]
    exact le_mul_of_one_le_right (norm_nonneg _) h1
  refine ⟨σ, endMap 0 16 1 (τ, σ * z), hσ, ?_, ?_, ?_⟩
  · rcases hσ with rfl | rfl
    · simpa using he
    · rw [screwCoord_neg_one, he]
      simp
  · rw [hn]
    exact (div_le_self (norm_nonneg _) h1).trans h2
  · have hre : 0 < (1 + σ * z).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith
    have h3 : |Real.sin (1 + σ * z).arg| ≤ ‖z ^ 2 - 1‖ := by
      rw [Complex.sin_arg, abs_div, abs_norm, add_comm 1]
      refine (div_le_self (abs_nonneg _) h1).trans (le_trans ?_ h2)
      have := Complex.abs_im_le_norm (σ * z - 1)
      simpa using this
    have h4 := (Real.mul_abs_le_abs_sin (Complex.abs_arg_le_pi_div_two_iff.2 hre.le)).trans h3
    have h5 : |(1 + σ * z).arg| ≤ 2 * ‖z ^ 2 - 1‖ := by
      have h6 : |(1 + σ * z).arg| = Real.pi / 2 * (2 / Real.pi * |(1 + σ * z).arg|) := by
        have := Real.pi_ne_zero
        field_simp
      rw [h6]
      exact mul_le_mul (by linarith [Real.pi_le_four]) h4 (by positivity) (by norm_num)
    have h6 : (endMap 0 16 1 (τ, σ * z)).1 - τ = 2 * (1 + σ * z).arg := by
      simp only [endMap]
      ring
    rw [h6, abs_mul, abs_two]
    linarith

end FurtherProofs.ContactClass.HalfTwist
