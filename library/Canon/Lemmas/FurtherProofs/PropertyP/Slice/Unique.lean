/-
Gauge transformations between two forms close to a connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed

/-!
# Uniqueness in slices of gauge transformations

Let the gauge transformation `u` carry `A + a` to `A + b`.  Up to terms with the factor `im u`, the
difference `b - a` is the covariant derivative of `re u • im u`.  If the covariant derivative
controls the functions with imaginary values, then `im u` is small with `a` and `b`.  So a coclosed
form is almost orthogonal to `b - a`, and if `a` and `b` are coclosed and small, they are equal.

## Main results

* `FurtherProofs.PropertyP.orbit_estimates`, `FurtherProofs.PropertyP.slice_estimates`: the
  difference at a point.
* `FurtherProofs.PropertyP.exists_abs_integral_inner_sub_le`: differences on one orbit are almost
  orthogonal to coclosed forms.
* `FurtherProofs.PropertyP.eq_of_isGaugeEquivalent`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Mean

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The integral of a product of square integrable functions. -/
theorem integral_mul_le_eLpNorm_mul {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, f x * g x ∂ν ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have h := real_inner_le_norm (hg.toLp g) (hf.toLp f)
  rw [Lp.norm_toLp, Lp.norm_toLp, L2.inner_def, mul_comm] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx']
  rfl

/-- The integral of the square of the norm. -/
theorem integral_sq_norm_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : X → F}
    (hf : MemLp f 2 ν) : ∫ x, ‖f x‖ ^ 2 ∂ν = (eLpNorm f 2 ν).toReal ^ 2 := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The sum of the norms of two functions. -/
theorem eLpNorm_norm_add_norm_le {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a b : X → F} (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν) :
    eLpNorm (fun x => ‖a x‖ + ‖b x‖) p ν ≤ eLpNorm a p ν + eLpNorm b p ν := by
  have h := eLpNorm_add_le ha.norm hb.norm hp
  rwa [eLpNorm_norm, eLpNorm_norm] at h

/-- The product of a square integrable function with small bounded functions is small. -/
theorem exists_eLpNorm_norm_mul_le {F : Type*} [NormedAddCommGroup F] {k : X → F}
    (hk : MemLp k 2 ν) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ f : X → ℍ[ℝ],
      AEStronglyMeasurable f ν → (∀ x, ‖f x‖ ≤ 1) → eLpNorm f 2 ν ≤ δ →
        eLpNorm (fun x => ‖f x‖ * ‖k x‖) 2 ν ≤ ε := by
  obtain ⟨g, hg, hg2⟩ := hk.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
    (ENNReal.half_pos hε).ne'
  obtain ⟨R, hR⟩ := g.exists_forall_norm_le
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.coe_ne_top (r := R.toNNReal))
    (ENNReal.half_pos hε).ne'
  refine ⟨δ, hδ0, fun f hf h1 hfδ => ?_⟩
  refine (eLpNorm_mono_real (g := fun x => ‖(k - g) x‖ + R.toNNReal * ‖f x‖) fun x => ?_).trans
    ((eLpNorm_add_le (hk.sub hg2).1.norm (hf.norm.const_mul _) one_le_two).trans ?_)
  · rw [norm_mul, norm_norm, norm_norm]
    have h2 : ‖k x‖ ≤ ‖(k - g) x‖ + R.toNNReal := by
      have h3 := norm_add_le ((k - g) x) (g x)
      rw [Pi.sub_apply, sub_add_cancel] at h3
      exact h3.trans (add_le_add le_rfl ((hR x).trans (Real.le_coe_toNNReal R)))
    nlinarith [norm_nonneg (f x), norm_nonneg ((k - g) x), h1 x]
  · rw [← ENNReal.add_halves ε]
    refine add_le_add ((eLpNorm_norm _).trans_le hg.le) (le_trans ?_ hδ.le)
    have h2 := eLpNorm_const_smul (R.toNNReal : ℝ) (fun x => ‖f x‖) 2 ν
    have h3 : ‖(R.toNNReal : ℝ)‖ₑ = R.toNNReal := by
      rw [Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [h3, eLpNorm_norm] at h2
    refine h2.le.trans ?_
    rw [mul_comm]
    exact mul_le_mul' hfδ le_rfl

section Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a b : X → V} {f : X → ℍ[ℝ]}

/-- The product of a square integrable function `k` with `b - a`, if `b - a` is orthogonal to `k` up
to terms with a small factor `f`. -/
theorem abs_integral_inner_sub_le {k Z : X → V} (hk : MemLp k 2 ν) (ha : MemLp a 2 ν)
    (hb : MemLp b 2 ν) (hZ : MemLp Z 2 ν) (hf : AEStronglyMeasurable f ν)
    (h0 : ∫ x, ⟪k x, Z x⟫ ∂ν = 0)
    (hest : ∀ x, ‖b x - a x - Z x‖ ≤ 3 * (‖f x‖ * (‖a x‖ + ‖b x‖))) {c : ℝ} (hc : 0 < c)
    (hfk : eLpNorm (fun x => ‖f x‖ * ‖k x‖) 2 ν ≤ ENNReal.ofReal (c / 3)) :
    |∫ x, ⟪k x, b x - a x⟫ ∂ν| ≤ c * ((eLpNorm a 2 ν).toReal + (eLpNorm b 2 ν).toReal) := by
  have h4 : ∫ x, ⟪k x, b x - a x⟫ ∂ν = ∫ x, ⟪k x, b x - a x - Z x⟫ ∂ν := by
    have h6 := integral_sub (integrable_inner_of_memLp (g := fun x => b x - a x) hk (hb.sub ha))
      (integrable_inner_of_memLp hk hZ)
    rw [h0, sub_zero] at h6
    simp only [inner_sub_right (k _) (b _ - a _) (Z _)]
    exact h6.symm
  have h6 : MemLp (fun x => ‖f x‖ * ‖k x‖) 2 ν :=
    ⟨hf.norm.mul hk.1.norm, hfk.trans_lt ENNReal.ofReal_lt_top⟩
  have h7 : MemLp (fun x => ‖a x‖ + ‖b x‖) 2 ν := ha.norm.add hb.norm
  rw [h4]
  calc |∫ x, ⟪k x, b x - a x - Z x⟫ ∂ν|
      ≤ ∫ x, 3 * ((‖f x‖ * ‖k x‖) * (‖a x‖ + ‖b x‖)) ∂ν := by
        refine norm_integral_le_of_norm_le (f := fun x => ⟪k x, b x - a x - Z x⟫)
          ((h6.integrable_mul h7).const_mul 3) (ae_of_all _ fun x =>
            (abs_real_inner_le_norm _ _).trans ?_)
        refine (mul_le_mul_of_nonneg_left (hest x) (norm_nonneg _)).trans (le_of_eq ?_)
        ring
    _ ≤ 3 * (c / 3 * (eLpNorm (fun x => ‖a x‖ + ‖b x‖) 2 ν).toReal) := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ((integral_mul_le_eLpNorm_mul h6 h7).trans
          (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)) (by norm_num)
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfk).trans
          (ENNReal.toReal_ofReal (by positivity)).le
    _ ≤ c * ((eLpNorm a 2 ν).toReal + (eLpNorm b 2 ν).toReal) := by
        rw [← ENNReal.toReal_add ha.2.ne hb.2.ne, ← mul_assoc, mul_div_cancel₀ _ three_ne_zero]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨ha.2.ne, hb.2.ne⟩) (eLpNorm_norm_add_norm_le one_le_two ha.1 hb.1)) hc.le

/-- If the square of `D` is a product with integral zero up to terms with the factor `f`, and `D`
bounds `f`, then `D` vanishes for small `a` and `b`. -/
theorem eLpNorm_eq_zero_of_orbit {D Z : X → V} (ha : AEStronglyMeasurable a ν)
    (hb : AEStronglyMeasurable b ν) (hf : AEStronglyMeasurable f ν) (hD : MemLp D 2 ν)
    (hi : Integrable (fun x => ⟪Z x, b x - a x⟫) ν) (h0 : ∫ x, ⟪Z x, b x - a x⟫ ∂ν = 0)
    (hest : ∀ x, ‖D x‖ ^ 2 ≤ ⟪Z x, b x - a x⟫ + (‖f x‖ * (‖a x‖ + ‖b x‖)) ^ 2 +
      ‖D x‖ * (‖f x‖ * (‖a x‖ + ‖b x‖))) {C : ℝ≥0}
    (hfD : eLpNorm f 4 ν ≤ C * eLpNorm D 2 ν)
    (hab : 2 * C * (eLpNorm a 4 ν + eLpNorm b 4 ν) ≤ 1) : eLpNorm D 2 ν = 0 := by
  set m : X → ℝ := fun x => ‖f x‖ * (‖a x‖ + ‖b x‖)
  -- the quadratic term is at most half the derivative
  have hm : 2 * eLpNorm m 2 ν ≤ eLpNorm D 2 ν := by
    have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    have h1 : eLpNorm m 2 ν ≤ eLpNorm f 4 ν * (eLpNorm a 4 ν + eLpNorm b 4 ν) := by
      refine le_trans ?_ (mul_le_mul' le_rfl (eLpNorm_norm_add_norm_le (by norm_num) ha hb))
      have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (r := 2) (p := 4) (q := 4) (μ := ν)
        (g := fun x => ‖a x‖ + ‖b x‖) hf (ha.norm.add hb.norm)
        (fun (v : ℍ[ℝ]) (w : ℝ) => ‖v‖ * w) 1 (ae_of_all _ fun x => by simp)
      rwa [ENNReal.coe_one, one_mul] at h2
    calc 2 * eLpNorm m 2 ν
        ≤ 2 * (C * eLpNorm D 2 ν * (eLpNorm a 4 ν + eLpNorm b 4 ν)) :=
          mul_le_mul' le_rfl (h1.trans (mul_le_mul' hfD le_rfl))
      _ = 2 * C * (eLpNorm a 4 ν + eLpNorm b 4 ν) * eLpNorm D 2 ν := by ring
      _ ≤ eLpNorm D 2 ν := mul_le_of_le_one_left' hab
  have hm2 : MemLp m 2 ν := ⟨hf.norm.mul (ha.norm.add hb.norm),
    ((le_mul_of_one_le_left' one_le_two).trans hm).trans_lt hD.2⟩
  have hD' : (eLpNorm D 2 ν).toReal ^ 2 ≤ (eLpNorm m 2 ν).toReal ^ 2 +
      (eLpNorm D 2 ν).toReal * (eLpNorm m 2 ν).toReal := by
    have i2 : Integrable (fun x => ‖m x‖ ^ 2) ν := hm2.norm.integrable_sq
    have i3 : Integrable (fun x => ‖D x‖ * m x) ν := hD.norm.integrable_mul hm2
    have h1 := integral_mul_le_eLpNorm_mul hD.norm hm2
    rw [eLpNorm_norm] at h1
    rw [← integral_sq_norm_eq hD, ← integral_sq_norm_eq hm2]
    refine le_trans ?_ (add_le_add le_rfl h1)
    rw [← integral_add i2 i3]
    have h2 := integral_add hi (i2.add i3)
    rw [h0, zero_add] at h2
    refine le_trans (integral_mono hD.norm.integrable_sq (hi.add (i2.add i3)) fun x => ?_) h2.le
    have h3 := hest x
    simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
    linarith
  have h1 := ENNReal.toReal_mono hD.2.ne hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1
  have h2 : (eLpNorm D 2 ν).toReal = 0 := by
    have h3 := ENNReal.toReal_nonneg (a := eLpNorm D 2 ν)
    have h4 := ENNReal.toReal_nonneg (a := eLpNorm m 2 ν)
    nlinarith
  exact ((ENNReal.toReal_eq_zero_iff _).1 h2).resolve_right hD.2.ne

end Orbit

end Mean

/-- Forms whose coefficients are bounded by those of two others. -/
private theorem norm_toLp_le {n : ℕ} {x : Fin n → ℍ[ℝ]} {a b : PiLp 2 fun _ : Fin n => ℍ[ℝ]} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖x i‖ ≤ c * (‖a i‖ + ‖b i‖)) :
    ‖(WithLp.toLp 2 x : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ ≤ c * (‖a‖ + ‖b‖) := by
  have hn : ∀ v : PiLp 2 fun _ : Fin n => ℍ[ℝ],
      ‖v‖ = ‖(WithLp.toLp 2 fun i => ‖v i‖ : EuclideanSpace ℝ (Fin n))‖ :=
    fun v => by simp [PiLp.norm_eq_of_L2]
  rw [hn a, hn b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc)
  rw [← Real.norm_of_nonneg hc, ← norm_smul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ((h i).trans (le_abs_self _)) 2

/-- The algebra behind the uniqueness: `s` and `t` are the norms of the real and the imaginary part
of a unit quaternion, `c` is the difference of two forms, and `s • c + Q` the derivative of the
imaginary part. -/
private theorem norm_sub_le_and_sq_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {s t m : ℝ} (hst : s ^ 2 + t ^ 2 = 1) (ht : 0 ≤ t) {c Q R : V}
    (hc : ‖c‖ ≤ m) (hQ : ‖Q‖ ≤ t * m) (hR : ‖R‖ ≤ t ^ 2 * m) :
    ‖c - (s • (s • c + Q) + R)‖ ≤ 3 * (t * m) ∧
      ‖s • c + Q‖ ^ 2 ≤ ⟪s • (s • c + Q) + R, c⟫ + (t * m) ^ 2 + ‖s • c + Q‖ * (t * m) := by
  have hm : 0 ≤ m := (norm_nonneg c).trans hc
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg s]
  have hs1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg t])
  have htm : t ^ 2 * m ≤ t * m := by
    rw [sq, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg ht hm) ht1
  constructor
  · have h1 : c - (s • (s • c + Q) + R) = t ^ 2 • c - s • Q - R := by
      rw [show t ^ 2 = 1 - s ^ 2 by linarith]
      module
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hR).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg t), Real.norm_eq_abs]
    have h2 : t ^ 2 * ‖c‖ ≤ t ^ 2 * m := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
    have h3 : |s| * ‖Q‖ ≤ t * m := (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hQ
    linarith
  · obtain ⟨D, hD⟩ : ∃ D, D = s • c + Q := ⟨_, rfl⟩
    rw [← hD]
    have h1 : ‖D‖ ^ 2 = ⟪s • D + R, c⟫ - ⟪R, c⟫ + ⟪D, Q⟫ := by
      have h2 : ⟪D, D⟫ = s * ⟪D, c⟫ + ⟪D, Q⟫ := by
        conv_lhs => rw [hD, inner_add_right, real_inner_smul_right, ← hD]
      rw [← real_inner_self_eq_norm_sq, h2, inner_add_left, real_inner_smul_left]
      ring
    have h2 : |⟪R, c⟫| ≤ (t * m) ^ 2 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hR hc (norm_nonneg _) (by positivity)).trans (by rw [mul_pow, mul_assoc, sq m]))
    have h3 : ⟪D, Q⟫ ≤ ‖D‖ * (t * m) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    have := neg_abs_le ⟪R, c⟫
    linarith

/-- **The difference of two forms on one orbit, at a point.**  Let `D` and `Z` be the derivatives of
`im u` and `re u • im u`, for a unit `u` with the derivative `u b - a u`.  Up to terms with the
factor `im u`, the difference `b - a` is `Z`, and its product with `Z` is the square of `D`. -/
theorem orbit_estimates {n : ℕ} {u : ℍ[ℝ]} (hu : ‖u‖ = 1) {a b D Z : PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : ∀ i, (a i).re = 0) (hb : ∀ i, (b i).re = 0) (hD : ∀ i, D i = (u * b i - a i * u).im)
    (hZ : ∀ i, Z i = u.re • D i + (u * b i - a i * u).re • u.im) :
    ‖b - a - Z‖ ≤ 3 * (‖u.im‖ * (‖a‖ + ‖b‖)) ∧
      ‖D‖ ^ 2 ≤ ⟪Z, b - a⟫ + (‖u.im‖ * (‖a‖ + ‖b‖)) ^ 2 + ‖D‖ * (‖u.im‖ * (‖a‖ + ‖b‖)) ∧
      ‖D‖ ≤ 2 * (‖a‖ + ‖b‖) := by
  have hst := sq_re_add_sq_norm_im u
  rw [hu, one_pow] at hst
  have hη1 : ‖u.im‖ ≤ 1 := (norm_im_le _).trans hu.le
  have hs1 : |u.re| ≤ 1 := (abs_re_le_norm _).trans hu.le
  set w : Fin n → ℍ[ℝ] := fun i => u.im * b i - a i * u.im with hw
  have hwn : ∀ i, ‖w i‖ ≤ ‖u.im‖ * (‖a i‖ + ‖b i‖) := fun i => by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul]
    ring
  have hd : ∀ i, u * b i - a i * u = u.re • (b - a) i + w i := fun i => by
    nth_rw 1 2 [← Quaternion.re_add_im u]
    rw [hw, PiLp.sub_apply, ← Quaternion.coe_mul_eq_smul, mul_sub, Quaternion.coe_commutes _ (a i)]
    noncomm_ring
  have hab : ∀ i, ((b - a) i).re = 0 := fun i => by
    rw [PiLp.sub_apply, Quaternion.re_sub, ha i, hb i, sub_self]
  -- the two derivatives
  set Q : PiLp 2 fun _ : Fin n => ℍ[ℝ] := WithLp.toLp 2 fun i => (w i).im with hQ
  set R : PiLp 2 fun _ : Fin n => ℍ[ℝ] := WithLp.toLp 2 fun i => (w i).re • u.im with hR
  have hD' : D = u.re • (b - a) + Q := by
    ext i : 1
    have h3 : ((b - a) i).im = (b - a) i := by
      have h4 := Quaternion.re_add_im ((b - a) i)
      rwa [hab, Quaternion.coe_zero, zero_add] at h4
    rw [hD, hd, Quaternion.im_add, Quaternion.im_smul, h3]
    rfl
  have hZ' : Z = u.re • (u.re • (b - a) + Q) + R := by
    rw [← hD']
    ext i : 1
    rw [hZ, hd, Quaternion.re_add, Quaternion.re_smul, hab, smul_zero, zero_add]
    rfl
  have hQn : ‖Q‖ ≤ ‖u.im‖ * (‖a‖ + ‖b‖) := norm_toLp_le (norm_nonneg _) fun i =>
    (norm_im_le _).trans (hwn i)
  have hRn : ‖R‖ ≤ ‖u.im‖ ^ 2 * (‖a‖ + ‖b‖) := norm_toLp_le (by positivity) fun i => by
    rw [norm_smul, Real.norm_eq_abs, sq, mul_assoc, mul_comm ‖u.im‖]
    exact mul_le_mul_of_nonneg_right ((abs_re_le_norm _).trans (hwn i)) (norm_nonneg _)
  have hc : ‖b - a‖ ≤ ‖a‖ + ‖b‖ := (norm_sub_le _ _).trans (add_comm _ _).le
  have key := norm_sub_le_and_sq_norm_le hst (norm_nonneg _) hc hQn hRn
  rw [hZ', hD']
  refine ⟨key.1, key.2, ?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hs1).trans hc)
    (hQn.trans (mul_le_of_le_one_left (by positivity) hη1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]} {a b : M → FormSpace} {u : M → ℍ[ℝ]}

/-- The derivatives of a function which carries `A + a` to `A + b`. -/
theorem covDeriv_of_gaugeTransform (h0 : ∀ x, u x ≠ 0)
    (h : gaugeTransform e u (fun i x => A i x + a x i) = fun i x => A i x + b x i) (i : Fin 4)
    (x : M) : covDeriv e A u i x = u x * b x i - a x i * u x := by
  have h1 : (u x)⁻¹ * ((A i x + a x i) * u x + frameDeriv e i u x) = A i x + b x i := by
    rw [← congrFun (congrFun h i) x, gaugeTransform, mul_add, mul_assoc]
  rw [inv_mul_eq_iff_eq_mul₀ (h0 x)] at h1
  rw [covDeriv, Ring.lie_def, eq_sub_of_add_eq' h1]
  noncomm_ring

/-- The covariant derivative of the imaginary part. -/
theorem covDeriv_im (hu : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) u) (i : Fin 4) (x : M) :
    covDeriv e A (fun y => (u y).im) i x = (covDeriv e A u i x).im ∧
      frameDeriv e i (fun y => (u y).re) x = (covDeriv e A u i x).re := by
  have h1 : frameDeriv e i (fun y => (u y).im) x = (frameDeriv e i u x).im :=
    frameDeriv_clm_apply e i imaginaryPart (hu x)
  have h2 : frameDeriv e i (fun y => (u y).re) x = (frameDeriv e i u x).re :=
    frameDeriv_clm_apply e i realPart (hu x)
  have h3 : (⁅A i x, u x⁆).re = 0 := by
    rw [Ring.lie_def, Quaternion.re_sub, re_mul_comm, sub_self]
  have h4 : ⁅A i x, (u x).im⁆ = (⁅A i x, u x⁆).im := by
    have h5 := Quaternion.re_add_im ⁅A i x, u x⁆
    rw [h3, Quaternion.coe_zero, zero_add] at h5
    rw [h5]
    nth_rw 2 [← Quaternion.re_add_im (u x)]
    rw [Ring.lie_def, Ring.lie_def, mul_add, add_mul, Quaternion.coe_commutes]
    abel
  rw [covDeriv, covDeriv, h1, h2, h4, Quaternion.im_add, Quaternion.re_add, h3, add_zero]
  exact ⟨rfl, rfl⟩

/-- **The difference of two forms on one orbit, at a point.**  Let `u` carry `A + a` to `A + b`.  Up
to terms with the factor `im u`, the difference `b - a` is the derivative of `re u • im u`, and its
product with this derivative is the square of the derivative of `im u`. -/
theorem slice_estimates (hu : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) u) (h1 : ∀ x, ‖u x‖ = 1)
    (ha : ∀ x, a x ∈ imaginaryForms) (hb : ∀ x, b x ∈ imaginaryForms)
    (h : gaugeTransform e u (fun i x => A i x + a x i) = fun i x => A i x + b x i) (x : M) :
    ‖b x - a x - covForm e A (fun y => (u y).re • (u y).im) x‖ ≤
        3 * (‖(u x).im‖ * (‖a x‖ + ‖b x‖)) ∧
      ‖covForm e A (fun y => (u y).im) x‖ ^ 2 ≤
        ⟪covForm e A (fun y => (u y).re • (u y).im) x, b x - a x⟫ +
          (‖(u x).im‖ * (‖a x‖ + ‖b x‖)) ^ 2 +
          ‖covForm e A (fun y => (u y).im) x‖ * (‖(u x).im‖ * (‖a x‖ + ‖b x‖)) ∧
      ‖covForm e A (fun y => (u y).im) x‖ ≤ 2 * (‖a x‖ + ‖b x‖) := by
  have h0 : ∀ x, u x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [h1 x])
  have hd := fun i => covDeriv_of_gaugeTransform h0 h i x
  refine orbit_estimates (h1 x) (ha x) (hb x) (fun i => ?_) fun i => ?_
  · rw [← hd]
    exact (covDeriv_im hu i x).1
  · have h3 : MDifferentiableAt I 𝓘(ℝ) (fun y => (u y).re) x :=
      realPart.mdifferentiableAt.comp x (hu x)
    have h4 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y).im) x :=
      imaginaryPart.mdifferentiableAt.comp x (hu x)
    rw [← hd, covForm_fun_smul h3 h4, ← (covDeriv_im (A := A) (e := e) hu i x).2]
    rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

section Estimates

variable (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)

include he ht

/-- The imaginary part of a gauge transformation between two forms which differ from `A` by square
integrable forms, and its product with the real part. -/
theorem isBoundedSection_im (hA : ∀ i, Continuous (A i)) (hu : u ∈ gaugeGroup I q)
    (ha : ∀ x, a x ∈ imaginaryForms) (hb : ∀ x, b x ∈ imaginaryForms)
    (ha2 : MemLp a 2 (frameVolume e)) (hb2 : MemLp b 2 (frameVolume e))
    (h : gaugeTransform e u (fun i x => A i x + a x i) = fun i x => A i x + b x i) :
    IsBoundedSection e q A (fun x => (u x).im) ∧
      IsBoundedSection e q A fun x => (u x).re • (u x).im := by
  have hest := slice_estimates (hu.1.mdifferentiable (by simp)) hu.2.1 ha hb h
  have hm := (ha2.norm.add hb2.norm)
  have htw := isTwisted_of_mem_gaugeGroup ht hu
  have him : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (u x).im :=
    imaginaryPart.contDiff.comp_contMDiff hu.1
  have hre : ContMDiff I 𝓘(ℝ) ∞ fun x => (u x).re := realPart.contDiff.comp_contMDiff hu.1
  have hn : ∀ x, ‖(u x).im‖ ≤ 1 := fun x => (norm_im_le _).trans (hu.2.1 x).le
  have hr : ∀ x, |(u x).re| ≤ 1 := fun x => (abs_re_le_norm _).trans (hu.2.1 x).le
  refine ⟨⟨him, hn, fun x => rfl, htw.im ht.ne_zero, ?_⟩, ⟨hre.smul him, fun x => ?_, fun x => ?_,
    (htw.im ht.ne_zero).smul (htw.re_smul ht.ne_zero), ?_⟩⟩
  · refine hm.of_le_mul (c := 2) (continuous_covForm he hA him).aestronglyMeasurable
      (ae_of_all _ fun x => (hest x).2.2.trans (le_of_eq ?_))
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  · rw [norm_smul]
    exact mul_le_one₀ (hr x) (norm_nonneg _) (hn x)
  · simp
  · refine hm.of_le_mul (c := 4) (continuous_covForm he hA (hre.smul him)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    have h1 := (hest x).1
    have h2 := norm_sub_norm_le (covForm e A (fun y => (u y).re • (u y).im) x) (b x - a x)
    rw [norm_sub_rev _ (b x - a x)] at h2
    have h3 := norm_sub_le (b x) (a x)
    have h4 : ‖(u x).im‖ * (‖a x‖ + ‖b x‖) ≤ ‖a x‖ + ‖b x‖ :=
      mul_le_of_le_one_left (by positivity) (hn x)
    linarith

variable {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hA : ∀ i, Continuous (A i))

include hχ hA

/-- **Differences on one orbit are almost orthogonal to coclosed forms.** -/
theorem exists_abs_integral_inner_sub_le {C : ℝ≥0} (hC : ∀ f, IsTwistedTest I q f →
      eLpNorm f 2 (frameVolume e) ≤ C * eLpNorm (covForm e A f) 2 (frameVolume e))
    {k : M → FormSpace} (hk : IsCoclosed e q A k) (hk2 : MemLp k 2 (frameVolume e)) {c : ℝ}
    (hc : 0 < c) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ a b : M → FormSpace, (∀ x, a x ∈ imaginaryForms) →
      (∀ x, b x ∈ imaginaryForms) → MemLp a 2 (frameVolume e) → MemLp b 2 (frameVolume e) →
      eLpNorm a 2 (frameVolume e) ≤ δ → eLpNorm b 2 (frameVolume e) ≤ δ →
      IsGaugeEquivalent e q (fun i x => A i x + a x i) (fun i x => A i x + b x i) →
      |∫ x, ⟪k x, b x - a x⟫ ∂frameVolume e| ≤
        c * ((eLpNorm a 2 (frameVolume e)).toReal + (eLpNorm b 2 (frameVolume e)).toReal) := by
  set μ := frameVolume e
  obtain ⟨δ, hδ0, hδ⟩ := exists_eLpNorm_norm_mul_le hk2 (ε := ENNReal.ofReal (c / 3))
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ⟨δ / (4 * (C + 1)), by positivity, fun a b ha hb ha2 hb2 haδ hbδ ⟨u, hu, h⟩ => ?_⟩
  have hest := slice_estimates (hu.1.mdifferentiable (by simp)) hu.2.1 ha hb h
  obtain ⟨hf, hg⟩ := isBoundedSection_im he ht hA hu ha hb ha2 hb2 h
  set Z := covForm e A fun x => (u x).re • (u x).im
  -- the imaginary part is small
  have hf2 : eLpNorm (fun x => (u x).im) 2 μ ≤ δ := by
    refine (hχ.eLpNorm_le hf he hC).trans ?_
    have h1 : eLpNorm (covForm e A fun x => (u x).im) 2 μ ≤
        2 * (eLpNorm a 2 μ + eLpNorm b 2 μ) := by
      refine le_trans ?_ (mul_le_mul' le_rfl (eLpNorm_norm_add_norm_le one_le_two ha2.1 hb2.1))
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => ‖a x‖ + ‖b x‖) (c := 2)
        (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2)
      refine (hest x).2.2.trans (le_of_eq ?_)
      simp only [NNReal.coe_mul, coe_nnnorm, NNReal.coe_ofNat]
      rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (add_le_add haδ hbδ)))).trans ?_
    have h2 : C * (2 * (δ / (4 * (C + 1)) + δ / (4 * (C + 1)))) ≤ δ := by
      rw [← two_mul, show C * (2 * (2 * (δ / (4 * (C + 1))))) = δ * (C / (C + 1)) by
        field_simp
        ring]
      exact mul_le_of_le_one_right' (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le)
    exact_mod_cast h2
  exact abs_integral_inner_sub_le hk2 ha2 hb2 hg.memLp hf.contMDiff.continuous.aestronglyMeasurable
    (hχ.integral_inner_eq_zero hg he hk hk2) (fun x => (hest x).1) hc
      (hδ _ hf.contMDiff.continuous.aestronglyMeasurable hf.norm_le_one hf2)

/-- **Uniqueness in the slice.** -/
theorem eq_of_isGaugeEquivalent [BoundarylessManifold I M] {C : ℝ≥0}
    (hC : ∀ f, IsTwistedTest I q f →
      eLpNorm f 4 (frameVolume e) ≤ C * eLpNorm (covForm e A f) 2 (frameVolume e))
    {a b : M → FormSpace} (ha : ∀ x, a x ∈ imaginaryForms) (hb : ∀ x, b x ∈ imaginaryForms)
    (ha2 : MemLp a 2 (frameVolume e)) (hb2 : MemLp b 2 (frameVolume e))
    (hak : IsCoclosed e q A a) (hbk : IsCoclosed e q A b)
    (hab : 2 * C * (eLpNorm a 4 (frameVolume e) + eLpNorm b 4 (frameVolume e)) ≤ 1)
    (h : IsGaugeEquivalent e q (fun i x => A i x + a x i) fun i x => A i x + b x i) : a = b := by
  have := isOpenPosMeasure_frameVolume he
  set μ := frameVolume e
  obtain ⟨u, hu, h⟩ := h
  have hest := slice_estimates (hu.1.mdifferentiable (by simp)) hu.2.1 ha hb h
  obtain ⟨hf, hg⟩ := isBoundedSection_im he ht hA hu ha hb ha2 hb2 h
  set D := covForm e A fun x => (u x).im
  set Z := covForm e A fun x => (u x).re • (u x).im
  have hf4 := hχ.eLpNorm_le hf he hC
  have hZ : ∫ x, ⟪Z x, b x - a x⟫ ∂μ = 0 := by
    simp only [real_inner_comm (_ - _), inner_sub_left]
    rw [integral_sub (integrable_inner_of_memLp hb2 hg.memLp)
      (integrable_inner_of_memLp ha2 hg.memLp), hχ.integral_inner_eq_zero hg he hbk hb2,
      hχ.integral_inner_eq_zero hg he hak ha2, sub_zero]
  have hD0 : eLpNorm D 2 μ = 0 := eLpNorm_eq_zero_of_orbit ha2.1 hb2.1
    hf.contMDiff.continuous.aestronglyMeasurable hf.memLp
    (integrable_inner_of_memLp hg.memLp (hb2.sub ha2)) hZ (fun x => (hest x).2.1) hf4 hab
  have h0 : ∀ x, (u x).im = 0 := by
    have h1 : eLpNorm (fun x => (u x).im) 4 μ = 0 := by
      rw [hD0, mul_zero] at hf4
      exact le_antisymm hf4 zero_le
    rw [eLpNorm_eq_zero_iff hf.contMDiff.continuous.aestronglyMeasurable (by norm_num)] at h1
    exact congrFun ((hf.contMDiff.continuous.ae_eq_iff_eq μ continuous_const).1 h1)
  have hZ0 : Z = covForm e A fun _ => 0 := congrArg (covForm e A) (funext fun x => by
    rw [h0, smul_zero])
  funext x
  have h1 := (hest x).1
  have h2 : Z x = 0 := by
    rw [hZ0]
    ext i : 1
    simp [covForm_apply, frameDeriv_fun_const, Ring.lie_def]
  rw [h2, h0, norm_zero, zero_mul, mul_zero, sub_zero] at h1
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm

end Estimates

end FurtherProofs.PropertyP
