/-
Knots winding several times along the tube, on the surface of genus two of one tunnel.
-/
import Canon.Lemmas.Manifold3.TunnelOneTrefoil

/-!
# Knots winding along the surface of one tunnel

The curve `(W t, e^{i w t})`, normalised to length one, is a knot when the plane vectors at the `w`
parameters over one angle differ.  The surface of the great circle with one tunnel is given, in
these coordinates, by `X² = (1 - Y²) T` with `T` the height left by the tunnel, so a curve of
this kind lies on the surface when its plane vector satisfies this equation.  Where the
tunnel leaves the whole height the equation is that of the unit circle, so there the plane vector
is the meridian angle of the torus; the height vanishes to the second order at the hole, so a
curve may pass over the tunnel by changing the sign of `X`.

## Main results

* `FloerLinks.Greene.windingKnot`: the knot.
* `FloerLinks.Greene.doubledPoint_mem_compl_sideOne_iff`: the outside of the first side in
  these coordinates.
-/

open Set Complex Filter Manifold3 Manifold3.TunnelFilling Manifold3.TunnelOne
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Greene

open Knot.SphereTunnel (S3)

/-! ### The knot -/

/-- The point over the angle `w t`. -/
def windingPoint (w : ℕ) (W : ℝ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  doubledPoint W (w * t / 2)

/-- The point depends smoothly on the plane vector and the angle. -/
theorem contDiff_windingPoint (w : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ × ℝ} {θ : E → ℝ} (hW : ContDiff ℝ ∞ W) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun p => windingPoint w (W p) (θ p) :=
  contDiff_doubledPoint hW ((contDiff_const.mul hθ).div_const 2)

/-- The point lies on the sphere. -/
theorem windingPoint_mem (w : ℕ) (W : ℝ × ℝ) (t : ℝ) :
    windingPoint w W t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  doubledPoint_mem W _

/-- The velocity does not vanish. -/
theorem deriv_windingPoint_ne_zero {w : ℕ} (hw : 0 < w) {W : ℝ → ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (t : ℝ) : deriv (fun t => windingPoint w (W t) t) t ≠ 0 := by
  have hc : (w : ℝ) / 2 ≠ 0 := by positivity
  have hW' : ContDiff ℝ ∞ fun s => W (s / ((w : ℝ) / 2)) := hW.comp (contDiff_id.div_const _)
  have e : (fun t => windingPoint w (W t) t) =
      fun t => (fun s => doubledPoint (W (s / ((w : ℝ) / 2))) s) ((w : ℝ) / 2 * t) := by
    funext s
    show doubledPoint (W s) _ = doubledPoint (W _) _
    rw [mul_div_cancel_left₀ _ hc]
    congr 1
    ring
  rw [e, deriv_comp_mul_left ((w : ℝ) / 2) (fun s => doubledPoint (W (s / ((w : ℝ) / 2))) s) t]
  exact smul_ne_zero hc (deriv_doubledPoint_ne_zero hW' _)

/-- Equal points have equal plane vectors and equal angles. -/
theorem doubledPoint_eq {U V : ℝ × ℝ} {s t : ℝ} (h : doubledPoint U s = doubledPoint V t) :
    U = V ∧ Real.cos (2 * s) = Real.cos (2 * t) ∧ Real.sin (2 * s) = Real.sin (2 * t) := by
  set a := (√(U.1 ^ 2 + U.2 ^ 2 + 1))⁻¹ with hadef
  set b := (√(V.1 ^ 2 + V.2 ^ 2 + 1))⁻¹ with hbdef
  have ha : 0 < a := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hb : 0 < b := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have e : ∀ i, a * doubledVec U s i = b * doubledVec V t i := fun i =>
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) h
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [doubledVec] at e0 e1 e2 e3
  have hab : a = b := by
    refine (sq_eq_sq₀ ha.le hb.le).1 ?_
    linear_combination (a * Real.cos (2 * s) + b * Real.cos (2 * t)) * e2 +
      (a * Real.sin (2 * s) + b * Real.sin (2 * t)) * e3 -
      a ^ 2 * Real.sin_sq_add_cos_sq (2 * s) + b ^ 2 * Real.sin_sq_add_cos_sq (2 * t)
  rw [← hab] at e0 e1 e2 e3
  exact ⟨Prod.ext (mul_left_cancel₀ ha.ne' e0) (mul_left_cancel₀ ha.ne' e1),
    mul_left_cancel₀ ha.ne' e2, mul_left_cancel₀ ha.ne' e3⟩

/-- Two parameters with the same point differ by a period, if the plane vectors over one angle
differ. -/
theorem windingPoint_injective {w : ℕ} (hw : 0 < w) {W : ℝ → ℝ × ℝ}
    (hper : Function.Periodic W (2 * Real.pi))
    (hne : ∀ t, ∀ j : ℕ, 0 < j → j < w → W (t + j * (2 * Real.pi / w)) ≠ W t) {s t : ℝ}
    (h : windingPoint w (W s) s = windingPoint w (W t) t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨hW, hc, hs⟩ := doubledPoint_eq h
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hw' : (w : ℝ) ≠ 0 := by positivity
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (by omega : (w : ℤ) ≠ 0))
  have hjw : j < w := by
    have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < w)
    omega
  have hdiv : (n : ℝ) = w * (n / (w : ℤ) : ℤ) + j := by
    have := Int.mul_ediv_add_emod n w
    rw [hj] at this
    exact_mod_cast this.symm
  have hst : s = t + j * (2 * Real.pi / w) + (n / (w : ℤ) : ℤ) * (2 * Real.pi) := by
    have : (w : ℝ) * (s - t) = 2 * Real.pi * n := by linarith
    rw [hdiv] at this
    field_simp
    linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨n / (w : ℤ), by rw [hst]; simp⟩
  · refine absurd ?_ (hne t j hj0 hjw)
    rw [← hW, hst, hper.int_mul _ _]

/-- The knot over the angle `w t`. -/
def windingKnot (w : ℕ) (hw : 0 < w) (W : ℝ → ℝ × ℝ) (hW : ContDiff ℝ ∞ W)
    (hper : Function.Periodic W (2 * Real.pi))
    (hne : ∀ t, ∀ j : ℕ, 0 < j → j < w → W (t + j * (2 * Real.pi / w)) ≠ W t) :
    Knot.Link (𝓡 3) S3 1 :=
  Knot.Link.ofSphereCurve (fun _ t => windingPoint w (W t) t)
    (fun _ => contDiff_windingPoint w hW contDiff_id) (fun _ _ => windingPoint_mem _ _ _)
    (fun _ t => by
      have h : 2 * ((w : ℝ) * (t + 2 * Real.pi) / 2) =
          2 * ((w : ℝ) * t / 2) + w * (2 * Real.pi) := by ring
      simp only [windingPoint, doubledPoint, doubledVec, hper t, h,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi])
    (fun _ => deriv_windingPoint_ne_zero hw hW)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, windingPoint_injective hw hper hne h⟩)

/-! ### The surface -/

/-- The point of the solid torus coordinates under height `Y` and angle `φ`. -/
def planeHeight (Y φ : ℝ) : ℂ := (√((5 + 4 * Y) / 9) : ℂ) * Complex.exp ((φ : ℝ) * Complex.I)

/-- The square of the height of the surface over `(Y, φ)`. -/
def surfaceHeightSq (Y φ : ℝ) : ℝ :=
  (1 - Y ^ 2) * tunnelHeight (unradial (planeHeight Y φ))

/-- The squared distance from the axis at height `Y`. -/
theorem normSq_planeHeight {Y : ℝ} (hY : -5 / 4 ≤ Y) (φ : ℝ) :
    normSq (planeHeight Y φ) = (5 + 4 * Y) / 9 := by
  rw [planeHeight, map_mul, normSq_ofReal, normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    one_pow, mul_one, Real.mul_self_sqrt (by linarith)]

/-- The thickness at height `Y`. -/
theorem thickness_planeHeight {Y : ℝ} (hY : -5 / 4 ≤ Y) (φ : ℝ) :
    thickness (planeHeight Y φ) = 16 / 81 * (1 - Y ^ 2) := by
  rw [thickness, normSq_planeHeight hY]
  ring

/-- The coordinates of the solid torus of a point over the doubled angle. -/
theorem torusMap_spacePoint {W : ℝ × ℝ} (hY : -5 / 4 < W.2) (θ : ℝ) :
    (torusMap (spacePoint (planeHeight W.2 (2 * θ)) (4 / 9 * W.1))).1 = doubledPoint W θ := by
  set q := spacePoint (planeHeight W.2 (2 * θ)) (4 / 9 * W.1) with hq
  have hL : 0 < (5 + 4 * W.2) / 9 := by linarith
  have hax : CliffordSplitting.axisDist q = (5 + 4 * W.2) / 9 := by
    rw [axisDist_eq, hq, planePart_spacePoint, normSq_planeHeight hY.le]
  have hlift : reorder (CliffordSplitting.lift q) = doubledVec W θ := by
    obtain ⟨e0, e1, e2, e3⟩ := reorder_apply (CliffordSplitting.lift q)
    have hs : √((5 + 4 * W.2) / 9) ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    have q0 : q 0 = √((5 + 4 * W.2) / 9) * Real.cos (2 * θ) := by
      rw [← (planePart_re_im _).1, hq, planePart_spacePoint, planeHeight, re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
    have q1 : q 1 = √((5 + 4 * W.2) / 9) * Real.sin (2 * θ) := by
      rw [← (planePart_re_im _).2, hq, planePart_spacePoint, planeHeight, im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
    have q2 : q 2 = 4 / 9 * W.1 := by rw [hq, spacePoint_two]
    ext i
    fin_cases i
    · refine e0.trans ?_
      simp [CliffordSplitting.lift, doubledVec, q2]
      ring
    · refine e1.trans ?_
      simp [CliffordSplitting.lift, hax, doubledVec]
      ring
    · refine e2.trans ?_
      simp [-Real.sqrt_div', -Real.sqrt_div, CliffordSplitting.lift, hax, doubledVec, q0,
        mul_div_cancel_left₀ _ hs]
    · refine e3.trans ?_
      simp [-Real.sqrt_div', -Real.sqrt_div, CliffordSplitting.lift, hax, doubledVec, q1,
        mul_div_cancel_left₀ _ hs]
  show reorder (‖CliffordSplitting.lift q‖⁻¹ • CliffordSplitting.lift q) = _
  rw [map_smul, ← reorder.norm_map, hlift, doubledPoint]
  congr 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  congr 1
  simp [doubledVec]
  linear_combination Real.cos_sq_add_sin_sq (2 * θ)

/-- **The outside of the first side** in the coordinates over the doubled angle. -/
theorem doubledPoint_mem_compl_sideOne_iff {W : ℝ × ℝ} (hY : -5 / 4 < W.2) {θ : ℝ} {y : S3}
    (hy : y.1 = doubledPoint W θ) :
    y ∈ sideOneᶜ ↔ W.2 ^ 2 < 1 ∧ W.1 ^ 2 < surfaceHeightSq W.2 (2 * θ) := by
  set q := spacePoint (planeHeight W.2 (2 * θ)) (4 / 9 * W.1) with hq
  obtain rfl : y = torusMap q := Subtype.ext (hy.trans (torusMap_spacePoint hY θ).symm)
  have hp : planePart q = planeHeight W.2 (2 * θ) := planePart_spacePoint _ _
  have hz : q 2 = 4 / 9 * W.1 := spacePoint_two _ _
  have hq0 : 0 < normSq (planePart q) := by rw [hp, normSq_planeHeight hY.le]; linarith
  have hmem : q ∈ openExterior ↔ W.2 ^ 2 < 1 ∧ W.1 ^ 2 < surfaceHeightSq W.2 (2 * θ) := by
    simp only [openExterior, mem_ofPred_eq, hp, hz, thickness_planeHeight hY.le, surfaceHeightSq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  rw [compl_sideOne, ← hmem]
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨p, hpm, he⟩
  obtain ⟨hp0, -⟩ := annulus_of_thickness_pos hpm.1
  rwa [← injOn_torusMap (show 0 < normSq (planePart p) by linarith) hq0 he]

/-- Away from the chart of the tunnel the height is that of the torus. -/
theorem surfaceHeightSq_eq {Y φ : ℝ} (h : 1 ≤ holeDist (unradial (planeHeight Y φ))) :
    surfaceHeightSq Y φ = 1 - Y ^ 2 := by
  rw [surfaceHeightSq, tunnelHeight, cover_eq_zero h, mul_zero, sub_zero, mul_one]

end FloerLinks.Greene

end
