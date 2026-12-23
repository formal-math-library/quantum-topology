/-
The curve in which a hypersurface round two saddles meets their surface.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Arc
import Canon.Lemmas.Manifold.EquationIsotopy

/-!
# The curve round two saddles

A hypersurface which goes round two saddles that follow each other meets their surface in a curve.
In coordinates of the hypersurface this is the zero set of `neckCurve K`.  An isotopy carries it to
a round circle: the saddles are replaced by planes, then the planes are turned.  The zeros stay
simple on the way.

## Main definitions

* `FurtherProofs.SingularCube.neckCurve`: the equation of the curve.
* `FurtherProofs.SingularCube.neckPath`: the equations on the way to the circle.

## Main results

* `FurtherProofs.SingularCube.surjective_fderiv_neckPath`: the zeros stay simple.
* `FurtherProofs.SingularCube.exists_isotopy_neckCurve`: the isotopy.
-/

open Function Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The equation of the curve.  The coordinates are the time and the horizontal coordinates of the
ball. -/
def neckCurve (K : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨9 - ‖x‖ ^ 2 - K * (x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2)),
    x 2 ^ 2 - x 1 ^ 2 - saddleTime ((1 - x 0) / 2) * bend (2 - (x 1 ^ 2 + x 2 ^ 2))⟩

/-- The time function is monotone. -/
theorem monotone_saddleTime : Monotone saddleTime := by
  intro s t hst
  have h0 (t : ℝ) := Real.smoothTransition.nonneg (4 * (2 * t - 1) ^ 2 - 1)
  have h1 (t : ℝ) := Real.smoothTransition.le_one (4 * (2 * t - 1) ^ 2 - 1)
  obtain hs | hs := lt_or_ge s (1 / 2) <;> obtain ht | ht := lt_or_ge t (1 / 2)
  · by_cases hs1 : s ≤ 0
    · rw [saddleTime_of_le (by linarith)]
      exact (abs_le.1 (abs_saddleTime_le t)).1
    · have hm : Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) ≤
          Real.smoothTransition (4 * (2 * s - 1) ^ 2 - 1) :=
        Real.smoothTransition.monotone (by
          linarith [mul_nonneg (sub_nonneg.2 hst) (show 0 ≤ 1 - s - t by linarith)])
      rw [saddleTime, saddleTime, if_pos hs, if_pos ht]
      linarith [mul_le_mul (sub_le_sub_left hm 1) (show 2 * s ≤ 2 * t by linarith)
        (by linarith) (sub_nonneg.2 (h1 t))]
  · obtain rfl | ht := ht.eq_or_lt
    · exact (saddleTime_neg hs).le.trans (by rw [saddleTime_of_sq_le] <;> norm_num)
    · exact ((saddleTime_neg hs).trans (saddleTime_pos ht)).le
  · linarith
  · by_cases ht1 : 1 ≤ t
    · rw [saddleTime_of_ge (t := t) (by linarith)]
      exact (abs_le.1 (abs_saddleTime_le s)).2
    · have hm : Real.smoothTransition (4 * (2 * s - 1) ^ 2 - 1) ≤
          Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) :=
        Real.smoothTransition.monotone (by
          linarith [mul_nonneg (sub_nonneg.2 hst) (show 0 ≤ s + t - 1 by linarith)])
      rw [saddleTime, saddleTime, if_neg hs.not_gt, if_neg ht.not_gt]
      linarith [mul_le_mul (sub_le_sub_left hm 1) (show 2 - 2 * t ≤ 2 - 2 * s by linarith)
        (by linarith) (sub_nonneg.2 (h1 s))]

/-- A path from the curve (at `r = θ = 0`) to a round circle (at `r = θ = 1`): first the saddles are
replaced by planes, then the planes are turned. -/
def neckPath (K r θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨9 - ‖x‖ ^ 2 - (1 - r) * K * (x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2)),
    (1 - r) * (x 2 ^ 2 - x 1 ^ 2) + (1 - θ) * ((r * x 0 - (1 - r) * saddleTime ((1 - x 0) / 2)) *
      (r + (1 - r) * bend (2 - (x 1 ^ 2 + x 2 ^ 2)))) + θ * x 1⟩

theorem neckPath_zero (K : ℝ) : neckPath K 0 0 = neckCurve K := by
  ext x
  apply Complex.ext <;> simp [neckPath, neckCurve]
  ring

theorem neckPath_one (K : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    neckPath K 1 1 x = ⟨9 - ‖x‖ ^ 2, x 1⟩ := by
  simp [neckPath]

theorem contDiff_neckPath (K : ℝ) {r θ : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => neckPath K (r p.1) (θ p.1) p.2 := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 1 ^ 2 + p.2 2 ^ 2 :=
    ((hc 1).pow 2).add ((hc 2).pow 2)
  have hr := hr.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)))
  have hθ := hθ.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)))
  have hr1 := contDiff_const (c := (1 : ℝ)).sub hr
  have hμ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => shear (p.2 1 ^ 2 + p.2 2 ^ 2) :=
    contDiff_iff_contDiffAt.2 fun p => ContDiffAt.comp (g := shear) p
      (contDiffAt_shear (by positivity)) hs.contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk
    ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).sub ((hr1.mul contDiff_const).mul
      (((hc 1).mul (hc 2)).mul hμ)))
    (((hr1.mul (((hc 2).pow 2).sub ((hc 1).pow 2))).add ((contDiff_const.sub hθ).mul
      (((hr.mul (hc 0)).sub (hr1.mul (contDiff_saddleTime.comp
        ((contDiff_const.sub (hc 0)).div_const 2)))).mul
          (hr.add (hr1.mul (contDiff_bend.comp (contDiff_const.sub hs))))))).add (hθ.mul (hc 1))))

/-- The derivative of the path in the space directions. -/
theorem fderiv_neckPath (K r θ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (neckPath K r θ) x v =
      ⟨-(2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2)) - (1 - r) * K *
          ((v 1 * x 2 + x 1 * v 2) * shear (x 1 ^ 2 + x 2 ^ 2) +
            x 1 * x 2 * (deriv shear (x 1 ^ 2 + x 2 ^ 2) * (2 * (x 1 * v 1 + x 2 * v 2)))),
        (1 - r) * (2 * (x 2 * v 2 - x 1 * v 1)) + (1 - θ) *
          ((r + (1 - r) * (deriv saddleTime ((1 - x 0) / 2) / 2)) * v 0 *
              (r + (1 - r) * bend (2 - (x 1 ^ 2 + x 2 ^ 2))) -
            (r * x 0 - (1 - r) * saddleTime ((1 - x 0) / 2)) *
              ((1 - r) * (deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) *
                (2 * (x 1 * v 1 + x 2 * v 2))))) + θ * v 1⟩ := by
  have hX (i : Fin 3) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hS : HasDerivAt (fun t : ℝ => (x 1 + t * v 1) ^ 2 + (x 2 + t * v 2) ^ 2)
      (2 * (x 1 * v 1 + x 2 * v 2)) 0 :=
    (((hX 1).pow 2).add ((hX 2).pow 2)).congr_deriv (by simp; ring)
  have hμ : HasDerivAt (fun t : ℝ => shear ((x 1 + t * v 1) ^ 2 + (x 2 + t * v 2) ^ 2))
      (deriv shear (x 1 ^ 2 + x 2 ^ 2) * (2 * (x 1 * v 1 + x 2 * v 2))) 0 :=
    HasDerivAt.comp (h₂ := shear) (0 : ℝ) (by
      simpa using ((contDiffAt_shear (by positivity)).differentiableAt (by simp)).hasDerivAt) hS
  have hσ : HasDerivAt (fun t : ℝ => saddleTime ((1 - (x 0 + t * v 0)) / 2))
      (deriv saddleTime ((1 - x 0) / 2) * (-v 0 / 2)) 0 :=
    HasDerivAt.comp (h₂ := saddleTime) (0 : ℝ) (by
      simpa using ((contDiff_saddleTime.differentiable (by simp)) _).hasDerivAt)
        (((hX 0).const_sub 1).div_const 2)
  have hφ : HasDerivAt (fun t : ℝ => bend (2 - ((x 1 + t * v 1) ^ 2 + (x 2 + t * v 2) ^ 2)))
      (deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) * -(2 * (x 1 * v 1 + x 2 * v 2))) 0 :=
    HasDerivAt.comp (h₂ := bend) (0 : ℝ) (by
      simpa using ((contDiff_bend.differentiable (by simp)) _).hasDerivAt) (hS.const_sub 2)
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2)
      (2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2)) 0 := by
    refine ((((hX 0).pow 2).add hS).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp
      ring
    · simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, add_assoc]
  have h1 : HasDerivAt (fun t : ℝ => neckPath K r θ (x + t • v)) _ 0 :=
    hasDerivAt_equiv_symm
      ((hn.const_sub 9).sub ((((hX 1).mul (hX 2)).mul hμ).const_mul ((1 - r) * K)))
      ((((((hX 2).pow 2).sub ((hX 1).pow 2)).const_mul (1 - r)).add
        ((((((hX 0).const_mul r).sub (hσ.const_mul (1 - r))).mul
          ((hφ.const_mul (1 - r)).const_add r))).const_mul (1 - θ))).add ((hX 1).const_mul θ))
  have h2 := ((contDiff_neckPath K (contDiff_const (c := r)) (contDiff_const (c := θ))).comp
    (contDiff_prodMk_right (0 : ℝ))).differentiable (by simp) x
  have h3 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h4 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2.hasFDerivAt h3 (by simp)
  refine (h4.unique h1).trans ?_
  apply Complex.ext
  · simp
  · simp
    ring

/-- A linear map into the plane is onto if it has a value off the real line and a value other than
zero on it. -/
private theorem surjective_of_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℂ)
    {v w : E} (hv : (L v).im = 0) (hv' : (L v).re ≠ 0) (hw : (L w).im ≠ 0) : Surjective L := by
  intro c
  refine ⟨((c.re - c.im / (L w).im * (L w).re) / (L v).re) • v + (c.im / (L w).im) • w, ?_⟩
  rw [map_add, map_smul, map_smul]
  apply Complex.ext <;> simp [hv, hv', hw]

/-- The zeros stay simple. -/
theorem surjective_fderiv_neckPath {K r θ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hrθ : r = 1 ∨ θ = 0)
    (hK : |K * (shear (x 1 ^ 2 + x 2 ^ 2) +
      (x 1 ^ 2 + x 2 ^ 2) * deriv shear (x 1 ^ 2 + x 2 ^ 2))| ≤ 1)
    (hx0 : x ≠ 0) (hx : neckPath K r θ x = 0) : Surjective (fderiv ℝ (neckPath K r θ) x) := by
  have hx0 : 0 < x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
    rw [← add_assoc, ← Fin.sum_univ_three fun i => x i ^ 2, ← EuclideanSpace.real_norm_sq_eq]
    exact pow_pos (norm_pos_iff.2 hx0) 2
  have him := congrArg Complex.im hx
  simp only [neckPath, Complex.zero_im] at him
  obtain rfl | hr := hr1.eq_or_lt
  · refine surjective_of_im _ (v := x) (w := !₂[1, 1, 0]) ?_ (ne_of_lt ?_) ?_ <;>
      rw [fderiv_neckPath]
    · linear_combination him
    · linear_combination 2 * hx0
    · simp
  obtain rfl : θ = 0 := hrθ.resolve_left hr.ne
  have hκ : 0 < 1 - r := sub_pos.2 hr
  have hσ' : 0 ≤ deriv saddleTime ((1 - x 0) / 2) := monotone_saddleTime.deriv_nonneg
  have hb' : 0 ≤ deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) := monotone_bend.deriv_nonneg
  have hb := bend_nonneg (2 - (x 1 ^ 2 + x 2 ^ 2))
  have hb'0 : bend (2 - (x 1 ^ 2 + x 2 ^ 2)) = 0 → deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) = 0 :=
    fun h => IsLocalMin.deriv_eq_zero (.of_forall fun u => by rw [h]; exact bend_nonneg u)
  have hb0 : x 1 ^ 2 + x 2 ^ 2 = 0 → 0 < bend (2 - (x 1 ^ 2 + x 2 ^ 2)) := fun h => by
    rw [h, bend_of_ge] <;> norm_num
  have hσ0 : x 0 = 0 → deriv saddleTime ((1 - x 0) / 2) = 2 := fun h => by
    rw [h, sub_zero]
    exact hasDerivAt_saddleTime_half.deriv
  have hσ : x 0 ≠ 0 → 0 < x 0 * (r * x 0 - (1 - r) * saddleTime ((1 - x 0) / 2)) := fun h => by
    have h1 : x 0 * saddleTime ((1 - x 0) / 2) < 0 := by
      obtain h | h := h.lt_or_gt
      · exact mul_neg_of_neg_of_pos h (saddleTime_pos (by linarith))
      · exact mul_neg_of_pos_of_neg h (saddleTime_neg (by linarith))
    linear_combination mul_nonneg hr0 (sq_nonneg (x 0)) + mul_neg_of_pos_of_neg hκ h1
  set S := x 1 ^ 2 + x 2 ^ 2 with hS
  set φ := r + (1 - r) * bend (2 - S) with hφ
  set σ := r * x 0 - (1 - r) * saddleTime ((1 - x 0) / 2) with hσd
  set σ' := r + (1 - r) * (deriv saddleTime ((1 - x 0) / 2) / 2) with hσ'd
  have hαβ : |2 * (x 1 * x 2)| ≤ S := abs_le.2 ⟨by linear_combination sq_nonneg (x 1 + x 2) - hS,
    by linear_combination sq_nonneg (x 1 - x 2) - hS⟩
  have hφ0 : 0 ≤ φ := add_nonneg hr0 (mul_nonneg hκ.le hb)
  have hσ'0 : 0 ≤ σ' := add_nonneg hr0 (mul_nonneg hκ.le (by linarith))
  have h0 : (1 - r) * (x 2 ^ 2 - x 1 ^ 2) + σ * φ = 0 := by linarith
  have hm : |2 * (x 1 * x 2) * (K * (shear S + S * deriv shear S))| ≤ S := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hK).trans hαβ
  have hS0 : 0 < S := by
    refine lt_of_le_of_ne (by positivity) fun h => ?_
    have h1 : x 0 ≠ 0 := fun h1 => by simp [h1, ← h] at hx0
    have h2 : 0 < φ := add_pos_of_nonneg_of_pos hr0 (mul_pos hκ (hb0 h.symm))
    have h3 : x 2 ^ 2 - x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h4 := hσ h1
    rw [h3, mul_zero, zero_add] at h0
    rw [(mul_eq_zero.1 h0).resolve_right h2.ne', mul_zero] at h4
    exact lt_irrefl 0 h4
  have hw : (fderiv ℝ (neckPath K r 0) x !₂[0, -x 1, x 2]).im ≠ 0 := by
    rw [fderiv_neckPath]
    refine ne_of_gt ?_
    have h1 : 0 < 2 * ((1 - r) * S) + 2 * (σ * σ * φ * deriv bend (2 - S)) :=
      add_pos_of_pos_of_nonneg (by positivity) (by have := mul_self_nonneg σ; positivity)
    refine h1.trans_eq ?_
    simp only [Matrix.cons_val, ← hS, ← hφ, ← hσd, ← hσ'd]
    linear_combination (2 * σ * deriv bend (2 - S)) * h0 + 2 * (1 - r) * hS
  have hm1 : -S ≤ (1 - r) * (2 * (x 1 * x 2) * (K * (shear S + S * deriv shear S))) := by
    linear_combination mul_nonneg hκ.le (neg_le_iff_add_nonneg.1 (abs_le.1 hm).1) +
      mul_nonneg hr0 hS0.le
  obtain hφ1 | hφ1 := hφ0.eq_or_lt
  · have h1 : bend (2 - S) = 0 := by
      by_contra h
      have := mul_pos hκ (lt_of_le_of_ne hb (Ne.symm h))
      linarith
    refine surjective_of_im _ (v := x) ?_ (ne_of_lt ?_) hw <;> rw [fderiv_neckPath]
    · simp only [← hS, ← hφ, ← hσd, ← hσ'd, hb'0 h1, ← hφ1]
      linear_combination 2 * h0 + 2 * σ * hφ1
    · refine lt_of_le_of_lt ?_ (neg_neg_of_pos (show 0 < 2 * x 0 ^ 2 + S by positivity))
      simp only [← hS]
      linear_combination hm1 + 2 * (1 + (1 - r) * x 1 * x 2 * K * deriv shear S) * hS
  · refine surjective_of_im _ (v := !₂[2 * σ * (φ + S * ((1 - r) * deriv bend (2 - S))),
      σ' * φ * x 1, σ' * φ * x 2]) ?_ (ne_of_lt ?_) hw <;> rw [fderiv_neckPath]
    · simp only [Matrix.cons_val, ← hS, ← hφ, ← hσd, ← hσ'd]
      linear_combination 2 * σ' * φ * h0 - 2 * σ * σ' * φ * (1 - r) * deriv bend (2 - S) * hS
    · have h1 : 0 < 4 * (x 0 * σ * (φ + S * ((1 - r) * deriv bend (2 - S)))) + σ' * φ * S := by
        by_cases h : x 0 = 0
        · have h2 : σ' = 1 := by rw [hσ'd, hσ0 h]; ring
          rw [h, h2]
          have := mul_pos hφ1 hS0
          linarith
        · have := hσ h
          positivity
      refine lt_of_le_of_lt ?_ (neg_neg_of_pos h1)
      simp only [Matrix.cons_val, ← hS]
      linear_combination mul_le_mul_of_nonneg_left hm1 (mul_nonneg hσ'0 hφ0) +
        2 * σ' * φ * (1 + (1 - r) * x 1 * x 2 * K * deriv shear S) * hS

private theorem sq_add_sq_le (x : EuclideanSpace ℝ (Fin 3)) : x 1 ^ 2 + x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  linarith [sq_nonneg (x 0)]

/-- The zeros stay between two spheres. -/
theorem norm_of_neckPath_eq_zero {K r θ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hK0 : 0 ≤ K)
    (hK : K ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : neckPath K r θ x = 0) :
    2 < ‖x‖ ∧ ‖x‖ < 7 / 2 := by
  have hre := congrArg Complex.re hx
  simp only [neckPath, Complex.zero_re] at hre
  have hS : 0 ≤ x 1 ^ 2 + x 2 ^ 2 := by positivity
  have hn := sq_add_sq_le x
  have hm : |x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2)| ≤ ‖x‖ := by
    refine abs_le_of_sq_le_sq (LE.le.trans ?_ hn) (norm_nonneg x)
    have h1 := shear_radicand_pos hS
    have h2 := bend_nonneg (2 - (x 1 ^ 2 + x 2 ^ 2))
    rw [mul_pow, shear_sq hS, mul_div_assoc', div_le_iff₀ (by linarith)]
    linear_combination sq_nonneg (x 1 ^ 2) + sq_nonneg (x 2 ^ 2) + mul_nonneg hS h2
  have h1 : |(1 - r) * K * (x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2))| ≤ 1 / 2 * ‖x‖ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hr1) hK0)]
    exact mul_le_mul ((mul_le_of_le_one_left hK0 (by linarith)).trans hK) hm (abs_nonneg _)
      (by norm_num)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  constructor <;> by_contra! h <;> linarith [mul_nonneg (norm_nonneg x) (sub_nonneg.2 h)]

/-- **The curve is unknotted**, with its equation. -/
theorem exists_isotopy_neckCurve : ∃ K₀ > 0, ∀ K, 0 < K → K ≤ K₀ →
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ ∧
        (∀ t x, 4 ≤ ‖x‖ → ψ t x = x) ∧
        ∀ x, Manifold.IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (neckCurve K ∘ ψ 1)
          (fun x => ⟨9 - ‖x‖ ^ 2, x 1⟩) x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s : ℝ => shear s + s * deriv shear s) (s := Icc 0 13) fun s hs =>
      ((contDiffAt_shear hs.1).continuousAt.add (continuousAt_id.mul
        ((contDiffAt_shear hs.1).derivWithin (m := 0) (by simp)).continuousAt)).continuousWithinAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨min (1 / 2) (1 / (C + 1)), by positivity, fun K hK0 hK => ?_⟩
  have hK1 := hK.trans (min_le_left _ _)
  have hK2 := hK.trans (min_le_right _ _)
  let r (t : ℝ) : ℝ := 1 - Real.smoothTransition (2 * t - 1)
  let θ (t : ℝ) : ℝ := 1 - Real.smoothTransition (2 * t)
  have hr : ContDiff ℝ ∞ r := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hr0 (t : ℝ) : 0 ≤ r t := sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hr1 (t : ℝ) : r t ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hrθ (t : ℝ) : r t = 1 ∨ θ t = 0 := by
    obtain h | h := le_total t (1 / 2)
    · left
      simp [r, Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith)]
    · right
      simp [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t by linarith)]
  let G (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ := neckPath K (r p.1) (θ p.1) p.2
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, ℂ) ∞ G :=
    (contDiff_neckPath K hr hθ).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hGx (t : ℝ) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun x : EuclideanSpace ℝ (Fin 3) => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  have hn {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : G (t, x) = 0) : 2 < ‖x‖ ∧ ‖x‖ < 7 / 2 :=
    norm_of_neckPath_eq_zero hK0.le hK1 (hr0 t) (hr1 t) h
  have hs {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : G (t, x) = 0) :
      Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) (fun y => G (t, y)) x) := by
    rw [mfderiv_eq_fderiv]
    refine surjective_fderiv_neckPath (hr0 t) (hr1 t) (hrθ t) ?_
      (norm_pos_iff.1 (by linarith [(hn h).1])) h
    have h1 := hC (x 1 ^ 2 + x 2 ^ 2) ⟨by positivity, (sq_add_sq_le x).trans
      ((pow_le_pow_left₀ (norm_nonneg x) (hn h).2.le 2).trans (by norm_num))⟩
    rw [abs_mul, abs_of_pos hK0]
    rw [le_div_iff₀ (by positivity)] at hK2
    exact (mul_le_mul_of_nonneg_left h1 hK0.le).trans (by linarith)
  have hsys : Manifold.IsEquationSystem (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) {p | G p = 0}
      (fun i => Prod.snd ⁻¹' (![ball 0 (15 / 4), (closedBall 0 (7 / 2))ᶜ] : Fin 2 → Set _) i)
      ![G, fun _ => 1] := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, ℂ) ∞
      fun _ : ℝ × EuclideanSpace ℝ (Fin 3) => (1 : ℂ) := contMDiff_const
    have h0 {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p.2 ∈ (closedBall 0 (7 / 2))ᶜ) : G p ≠ 0 :=
      fun h => hp (mem_closedBall_zero_iff.2 (hn h).2.le)
    refine ⟨fun i => ?_, fun i => ?_, fun {i p} hp => ?_, fun {i p} hp h => ?_,
      fun {i j p} hi hj => ?_⟩
    · fin_cases i
      · exact isOpen_ball.preimage continuous_snd
      · exact isClosed_closedBall.isOpen_compl.preimage continuous_snd
    · fin_cases i
      · exact hG.contMDiffOn
      · exact h1.contMDiffOn
    · fin_cases i
      · exact Iff.rfl
      · exact iff_of_false one_ne_zero (h0 hp)
    · fin_cases i
      · refine Surjective.of_comp (g := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (fun x : EuclideanSpace ℝ (Fin 3) => (p.1, x)) p.2) ?_
        have h2 := mfderiv_comp p.2 (hG.mdifferentiableAt (by simp))
          ((hGx p.1).mdifferentiableAt (by simp))
        have h3 := hs h
        rw [show (fun y => G (p.1, y)) = G ∘ fun x => (p.1, x) from rfl, h2] at h3
        exact h3
      · exact absurd h (h0 hp)
    · fin_cases i <;> fin_cases j
      · exact .refl _ _
      · exact .of_ne_zero (.of_forall hG) (.of_forall h1) (h0 hj) one_ne_zero
      · exact .of_ne_zero (.of_forall h1) (.of_forall hG) one_ne_zero (h0 hi)
      · exact .refl _ _
  obtain ⟨ψ, hψ, hψS, hψZ, hψc⟩ := hsys.exists_isotopy (K := closedBall 0 (15 / 4))
    (S := ∅) (isClosed_singleton.preimage hG.continuous)
    (fun i p hp h => by
      fin_cases i
      · exact hs h
      · exact absurd h fun h => hp (mem_closedBall_zero_iff.2 (hn h).2.le))
    (isCompact_closedBall _ _) fun p hp => by
      have h1 : p.2 ∈ ball 0 (15 / 4) := mem_ball_zero_iff.2 ((hn hp).2.trans (by norm_num))
      refine ⟨0, h1, ?_⟩
      filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds h1] with q hq h2
      exact absurd (ball_subset_closedBall hq) (h2.resolve_right id)
  refine ⟨ψ, hψ, fun t x hx => hψS t x (.inl fun h => ?_), fun x => ?_⟩
  · linarith [mem_closedBall_zero_iff.1 h]
  have h1 : (fun y => G (1, y)) = neckCurve K := by
    rw [← neckPath_zero]
    simp only [G, r, θ]
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), sub_self]
  have h0 : (fun y => G (0, y)) = fun x => (⟨9 - ‖x‖ ^ 2, x 1⟩ : ℂ) := by
    simp only [G, r, θ, ← neckPath_one K]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]
  rw [← h1, ← h0]
  by_cases hx : G (0, x) = 0
  · exact hψc 1 0 0 x (mem_ball_zero_iff.2 ((hn ((hψZ 1 x).2 hx)).2.trans (by norm_num)))
      (mem_ball_zero_iff.2 ((hn hx).2.trans (by norm_num)))
  · exact .of_ne_zero (.of_forall ((hG.comp (hGx 1)).comp (ψ 1).contMDiff))
      (.of_forall (hG.comp (hGx 0))) (fun h => hx ((hψZ 1 x).1 h)) hx

end FurtherProofs.SingularCube
