/-
A field of complex lines on the two-torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PlaneLine
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# A field of lines on the two-torus

The square roots of the two coordinates of the torus give an imaginary quaternion and two vectors
which are orthogonal to it.  If a root changes its sign, they are conjugated by `i` or `j`.  So they
give a field of complex lines on the torus.

## Main definitions

* `FurtherProofs.Orbifold.torusUnit`, `FurtherProofs.Orbifold.torusFrame`: the quaternions.
* `FurtherProofs.Orbifold.rootLine`: the lines.

## Main result

* `FurtherProofs.Orbifold.isLineOf_rootLine`: the field of lines on the torus.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsPlaneFrame planeLine)

/-- The imaginary quaternions. -/
private def imaginary (a b c : ℝ) : ℍ[ℝ] := ⟨0, a, b, c⟩

section

variable (a b c : ℝ)

@[simp] private theorem re_imaginary : (imaginary a b c).re = 0 := rfl

@[simp] private theorem imI_imaginary : (imaginary a b c).imI = a := rfl

@[simp] private theorem imJ_imaginary : (imaginary a b c).imJ = b := rfl

@[simp] private theorem imK_imaginary : (imaginary a b c).imK = c := rfl

private theorem imaginary_eq : imaginary a b c =
    a • imaginary 1 0 0 + b • imaginary 0 1 0 + c • imaginary 0 0 1 := by
  ext <;> simp

end

/-- A field of imaginary quaternions. -/
private def field (r : ℂ × ℂ) : ℍ[ℝ] := imaginary r.2.re r.1.re (r.1.im * r.2.im)

/-- Two fields of imaginary quaternions. -/
private def vectors (r : ℂ × ℂ) : Fin 2 → ℍ[ℝ] :=
  ![imaginary r.2.im (-r.1.im) (r.1.re * r.2.im - r.1.im * r.2.re), imaginary r.2.re (-r.1.re) 0]

/-- An imaginary unit for each pair of complex numbers. -/
def torusUnit (r : ℂ × ℂ) : ℍ[ℝ] := ‖field r‖⁻¹ • field r

/-- Two vectors which are orthogonal to the imaginary unit. -/
def torusFrame (r : ℂ × ℂ) (a : Fin 2) : ℍ[ℝ] :=
  vectors r a - ⟪torusUnit r, vectors r a⟫ • torusUnit r

private theorem field_units_smul (c d : ℤˣ) (r : ℂ × ℂ) :
    field (c • r.1, d • r.2) = signTurn c d (field r) := by
  rw [signTurn_apply]
  ext <;> simp [field, Units.smul_def, mul_mul_mul_comm]

private theorem vectors_units_smul (c d : ℤˣ) (r : ℂ × ℂ) (a : Fin 2) :
    vectors (c • r.1, d • r.2) a = signTurn c d (vectors r a) := by
  rw [signTurn_apply]
  fin_cases a <;> ext <;> simp [vectors, Units.smul_def]
  ring

theorem torusUnit_units_smul (c d : ℤˣ) (r : ℂ × ℂ) :
    torusUnit (c • r.1, d • r.2) = signTurn c d (torusUnit r) := by
  rw [torusUnit, field_units_smul, LinearIsometryEquiv.norm_map, torusUnit, map_smul]

theorem torusFrame_units_smul (c d : ℤˣ) (r : ℂ × ℂ) (a : Fin 2) :
    torusFrame (c • r.1, d • r.2) a = signTurn c d (torusFrame r a) := by
  rw [torusFrame, torusUnit_units_smul, vectors_units_smul, LinearIsometryEquiv.inner_map_map,
    torusFrame, map_sub, map_smul]

/-- If a vector of the frame is zero, the given vector is a multiple of the field. -/
private theorem exists_eq_smul {r : ℂ × ℂ} {a : Fin 2} (h : torusFrame r a = 0) :
    ∃ c : ℝ, vectors r a = c • field r :=
  ⟨⟪torusUnit r, vectors r a⟫ * ‖field r‖⁻¹, (sub_eq_zero.1 h).trans (smul_smul _ _ _)⟩

variable {r : ℂ × ℂ} (h1 : r.1 ≠ 0) (h2 : r.2 ≠ 0)
include h1 h2

private theorem field_ne_zero : field r ≠ 0 := by
  intro h
  have h3 : r.2.re = 0 := congrArg QuaternionAlgebra.imI h
  have h4 : r.1.re = 0 := congrArg QuaternionAlgebra.imJ h
  have h5 : r.1.im * r.2.im = 0 := congrArg QuaternionAlgebra.imK h
  obtain h5 | h5 := mul_eq_zero.1 h5
  exacts [h1 (Complex.ext h4 h5), h2 (Complex.ext h3 h5)]

theorem isPlaneFrame_torusFrame : IsPlaneFrame (torusUnit r) (torusFrame r) := by
  have h3 : ‖torusUnit r‖ = 1 := by
    rw [torusUnit, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (field_ne_zero h1 h2))]
  have h4 : (torusUnit r).re = 0 := mul_zero _
  refine ⟨h4, h3, fun a => ?_, fun a => ?_, ?_⟩
  · have h5 : (vectors r a).re = 0 := by fin_cases a <;> rfl
    rw [torusFrame, Quaternion.re_sub, Quaternion.re_smul, h4, h5, smul_zero, sub_zero]
  · rw [torusFrame, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h3, one_pow,
      mul_one, sub_self]
  · by_contra! h5
    obtain ⟨c, hc⟩ := exists_eq_smul (h5 0)
    obtain ⟨d, hd⟩ := exists_eq_smul (h5 1)
    have h6 : r.2.im = c * r.2.re := congrArg QuaternionAlgebra.imI hc
    have h7 : -r.1.im = c * r.1.re := congrArg QuaternionAlgebra.imJ hc
    have h8 : r.2.re = d * r.2.re := congrArg QuaternionAlgebra.imI hd
    have h9 : -r.1.re = d * r.1.re := congrArg QuaternionAlgebra.imJ hd
    have h10 : r.2.re ≠ 0 := fun h => h2 (Complex.ext h (by rw [h6, h, mul_zero]; rfl))
    obtain rfl : d = 1 := mul_right_cancel₀ h10 (h8.symm.trans (one_mul _).symm)
    have h11 : r.1.re = 0 := by linarith
    exact h1 (Complex.ext h11 (neg_eq_zero.1 (by rw [h7, h11, mul_zero])))

omit h1 h2 in
private theorem contDiff_imaginary {f g h : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun r => imaginary (f r) (g r) (h r) := by
  simp only [imaginary_eq (f _)]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

omit h1 h2 in
private theorem contDiff_parts : (ContDiff ℝ ∞ field) ∧ ∀ a, ContDiff ℝ ∞ fun r => vectors r a := by
  have h1 : ContDiff ℝ ∞ fun r : ℂ × ℂ => r.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun r : ℂ × ℂ => r.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun r : ℂ × ℂ => r.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun r : ℂ × ℂ => r.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact ⟨contDiff_imaginary h3 h1 (h2.mul h4), Fin.forall_fin_two.2
    ⟨contDiff_imaginary h4 h2.neg ((h1.mul h4).sub (h2.mul h3)),
      contDiff_imaginary h3 h1.neg contDiff_const⟩⟩

theorem contDiffAt_torusUnit : ContDiffAt ℝ ∞ torusUnit r :=
  ((contDiff_parts.1.contDiffAt.norm ℝ (field_ne_zero h1 h2)).inv
    (norm_ne_zero_iff.2 (field_ne_zero h1 h2))).smul contDiff_parts.1.contDiffAt

theorem contDiffAt_torusFrame (a : Fin 2) : ContDiffAt ℝ ∞ (fun s => torusFrame s a) r :=
  (contDiff_parts.2 a).contDiffAt.sub (((contDiffAt_torusUnit h1 h2).inner ℝ
    (contDiff_parts.2 a).contDiffAt).smul (contDiffAt_torusUnit h1 h2))

omit h1 h2 in
/-- The first vector vanishes only at the square roots of `1`. -/
private theorem torusFrame_eq_zero_iff (h1 : Complex.normSq r.1 = 1) (h2 : Complex.normSq r.2 = 1) :
    torusFrame r 0 = 0 ↔ r.1 ^ 2 = 1 ∧ r.2 ^ 2 = 1 := by
  rw [Complex.normSq_apply] at h1 h2
  refine ⟨fun h => ?_, fun ⟨h3, h4⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := exists_eq_smul h
    have h3 : r.2.im = c * r.2.re := congrArg QuaternionAlgebra.imI hc
    have h4 : -r.1.im = c * r.1.re := congrArg QuaternionAlgebra.imJ hc
    have h5 : r.1.re * r.2.im - r.1.im * r.2.re = c * (r.1.im * r.2.im) :=
      congrArg QuaternionAlgebra.imK hc
    have h6 : r.1.re ^ 2 * (1 + c ^ 2) = 1 := by linear_combination h1 + (r.1.im - c * r.1.re) * h4
    have h7 : r.2.re ^ 2 * (1 + c ^ 2) = 1 := by linear_combination h2 - (c * r.2.re + r.2.im) * h3
    have h8 : c * (r.1.re * r.2.re * (2 + c ^ 2)) = 0 := by
      linear_combination h5 + (c * r.1.im - r.1.re) * h3 - (r.2.re + c ^ 2 * r.2.re) * h4
    obtain rfl : c = 0 := (mul_eq_zero.1 h8).resolve_right (mul_ne_zero (mul_ne_zero
      (fun h => by simp [h] at h6) fun h => by simp [h] at h7) (by positivity))
    have h9 : r.1.im = 0 := by linarith
    have h10 : r.2.im = 0 := by linarith
    exact ⟨Complex.ext (by simp [sq, h9]; linarith) (by simp [sq, h9]),
      Complex.ext (by simp [sq, h10]; linarith) (by simp [sq, h10])⟩
  · have h5 {u : ℂ} (h : u ^ 2 = 1) : u.im = 0 := by
      obtain rfl | rfl := sq_eq_one_iff.1 h <;> simp
    have h6 : vectors r 0 = 0 := by ext <;> simp [vectors, h5 h3, h5 h4]
    rw [torusFrame, h6, inner_zero_right, zero_smul, sub_zero]

/-- The lines which are given by the square roots. -/
def rootLine (r : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := planeLine (torusUnit r) (torusFrame r)

theorem contDiffAt_rootLine (a b : Fin 2) : ContDiffAt ℝ ∞ (fun s => rootLine s a b) r := by
  have hu := contDiffAt_torusUnit h1 h2
  have hq := contDiffAt_torusFrame h1 h2
  have h0 := (isPlaneFrame_torusFrame h1 h2).sum_pos
  simp only [rootLine, planeLine, Complex.mk_eq_add_mul_I]
  have h3 : ContDiffAt ℝ ∞ (fun s => ∑ c, ‖torusFrame s c‖ ^ 2) r := by
    simp only [← real_inner_self_eq_norm_sq]
    exact ContDiffAt.sum fun c _ => (hq c).inner ℝ (hq c)
  have h4 : ContDiffAt ℝ ∞ (fun s => ((⟪torusFrame s a, torusFrame s b⟫ : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r ((hq a).inner ℝ (hq b))
  have h5 : ContDiffAt ℝ ∞
      (fun s => ((⟪torusUnit s * torusFrame s a, torusFrame s b⟫ : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r ((hu.mul (hq a)).inner ℝ (hq b))
  exact (h3.inv h0.ne').smul (h4.add (h5.mul contDiffAt_const))

omit h1 h2 in
/-- A function of pairs of complex numbers which does not depend on their signs. -/
theorem eq_of_sq_eq {β : Type*} {Φ : ℂ × ℂ → β} {r s : ℂ × ℂ}
    (hΦ : ∀ c d : ℤˣ, Φ (c • s.1, d • s.2) = Φ s) (h1 : r.1 ^ 2 = s.1 ^ 2)
    (h2 : r.2 ^ 2 = s.2 ^ 2) : Φ r = Φ s := by
  have h3 {u v : ℂ} (h : u ^ 2 = v ^ 2) : ∃ c : ℤˣ, c • v = u := by
    obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 h
    exacts [⟨1, one_smul _ _⟩, ⟨-1, by simp [Units.smul_def]⟩]
  obtain ⟨c, hc⟩ := h3 h1
  obtain ⟨d, hd⟩ := h3 h2
  rw [← hΦ c d, hc, hd]

omit h1 h2 in
theorem rootLine_units_smul (c d : ℤˣ) (r : ℂ × ℂ) : rootLine (c • r.1, d • r.2) = rootLine r := by
  rw [rootLine, torusUnit_units_smul, funext (torusFrame_units_smul c d r)]
  exact InstantonKnot.planeLine_map (signTurn_map_mul c d) _ _

omit h1 h2 in
theorem rootLine_eq {r s : ℂ × ℂ} (h1 : r.1 ^ 2 = s.1 ^ 2) (h2 : r.2 ^ 2 = s.2 ^ 2) :
    rootLine r = rootLine s := eq_of_sq_eq (fun c d => rootLine_units_smul c d s) h1 h2

omit h1 h2 in
/-- Smooth square roots near a complex number. -/
theorem exists_squareRoot {a : ℂ} (ha : a ≠ 0) :
    ∃ ρ : ℂ → ℂ, ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ ρ z ∧ ρ z ^ 2 = z := by
  refine ⟨fun z => Complex.exp ((Complex.log a + Complex.log (z / a)) / 2), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 a, z / a ∈ Complex.slitPlane := by
    refine (continuousAt_id.div_const a).eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp [ha]
  filter_upwards [h1] with z hz
  refine ⟨ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) ?_, ?_⟩
  · exact ((contDiffAt_const.add ((Complex.contDiffAt_log hz).comp z
      (contDiffAt_id.div_const _))).div_const 2).cexp
  · rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_add,
      Complex.exp_log ha, Complex.exp_log (Complex.slitPlane_ne_zero hz), mul_div_cancel₀ _ ha]

/-- Square roots of the two coordinates. -/
def torusRoot (z : Circle × Circle) : ℂ × ℂ :=
  ((z.1 : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹), (z.2 : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹))

omit h1 h2 in
theorem torusRoot_sq (z : Circle × Circle) :
    (torusRoot z).1 ^ 2 = z.1 ∧ (torusRoot z).2 ^ 2 = z.2 :=
  ⟨Complex.cpow_nat_inv_pow _ two_ne_zero, Complex.cpow_nat_inv_pow _ two_ne_zero⟩

/-- In the second entry the first vector need not be orthogonal. -/
private theorem rootLine_apply : rootLine r 0 1 = (∑ c, ‖torusFrame r c‖ ^ 2)⁻¹ •
    (⟨⟪vectors r 0, torusFrame r 1⟫, ⟪torusUnit r * vectors r 0, torusFrame r 1⟫⟩ : ℂ) := by
  have h := isPlaneFrame_torusFrame h1 h2
  have h3 : ⟪torusUnit r * torusUnit r, torusFrame r 1⟫ = 0 := by
    simp [Quaternion.inner_def, h.re_unit, h.re_eq_zero]
    ring
  rw [rootLine, planeLine]
  refine congrArg (_ • ·) (Complex.ext ?_ ?_)
  · show ⟪torusFrame r 0, torusFrame r 1⟫ = ⟪vectors r 0, torusFrame r 1⟫
    rw [torusFrame, inner_sub_left, real_inner_smul_left, h.inner_eq_zero, mul_zero, sub_zero]
  · show ⟪torusUnit r * torusFrame r 0, torusFrame r 1⟫ =
      ⟪torusUnit r * vectors r 0, torusFrame r 1⟫
    rw [torusFrame, mul_sub, mul_smul_comm, inner_sub_left, real_inner_smul_left, h3, mul_zero,
      sub_zero]

omit h1 h2 in
/-- The derivative of a linear expression at a zero. -/
private theorem hasDerivAt_apply {A : ℝ → ℍ[ℝ] → ℂ} (hA : ∀ x (c : ℝ) p, A x (c • p) = c • A x p)
    {v : ℝ → ℍ[ℝ]} {v' : ℍ[ℝ]} (hc : ContinuousAt (fun p : ℝ × ℍ[ℝ] => A p.1 p.2) (0, v'))
    (hv : HasDerivAt v v' 0) (h0 : v 0 = 0) : HasDerivAt (fun x => A x (v x)) (A 0 v') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hv ⊢
  have h1 : A 0 0 = 0 := by simpa using hA 0 0 0
  simp only [h0, h1, zero_add, sub_zero] at hv ⊢
  simp only [← hA]
  exact hc.tendsto.comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hv)

omit h1 h2 in
/-- The derivatives at the point `1` along curves. -/
private theorem exists_hasDerivAt (w : ℂ) : ∃ a b : ℝ, HasDerivAt
    (fun x : ℝ => rootLine ((Circle.exp (x * a) : ℂ), (Circle.exp (x * b) : ℂ)) 0 1) w 0 := by
  have hf : field (1, 1) ≠ 0 := field_ne_zero one_ne_zero one_ne_zero
  have h0 : 0 < ∑ c, ‖torusFrame (1, 1) c‖ ^ 2 :=
    (isPlaneFrame_torusFrame one_ne_zero one_ne_zero).sum_pos
  set D := ∑ c, ‖torusFrame (1, 1) c‖ ^ 2
  set s := ‖field (1, 1)‖
  obtain ⟨a, b, h1, h2⟩ : ∃ a b : ℝ, a + b = D * w.re ∧ 2 * (b - a) = s * (D * w.im) :=
    ⟨(D * w.re - s * (D * w.im) / 2) / 2, (D * w.re + s * (D * w.im) / 2) / 2, by ring, by ring⟩
  let r (x : ℝ) : ℂ × ℂ := (Circle.exp (x * a), Circle.exp (x * b))
  let A (x : ℝ) (p : ℍ[ℝ]) : ℂ := (∑ c, ‖torusFrame (r x) c‖ ^ 2)⁻¹ •
    ⟨⟪p, torusFrame (r x) 1⟫, ⟪torusUnit (r x) * p, torusFrame (r x) 1⟫⟩
  have hr : r 0 = (1, 1) := by simp [r]
  have hm (c x y : ℝ) : (⟨c * x, c * y⟩ : ℂ) = c • ⟨x, y⟩ := by apply Complex.ext <;> simp
  have h3 : HasDerivAt (fun x => vectors (r x) 0) (imaginary b (-a) (b - a)) 0 := by
    have hs (c : ℝ) : HasDerivAt (fun x => (Circle.exp (x * c) : ℂ).im) c 0 := by
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).sin
    have hc (c : ℝ) : HasDerivAt (fun x => (Circle.exp (x * c) : ℂ).re) 0 0 := by
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).cos
    have h4 := (((hs b).smul_const (imaginary 1 0 0)).add ((hs a).neg.smul_const
      (imaginary 0 1 0))).add ((((hc a).mul (hs b)).sub ((hs a).mul (hc b))).smul_const
        (imaginary 0 0 1))
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => imaginary_eq _ _ _)
    rw [imaginary_eq b]
    simp
  have h4 : torusFrame (1, 1) 1 = imaginary 1 (-1) 0 := by
    have h5 : ⟪torusUnit (1, 1), vectors (1, 1) 1⟫ = 0 := by
      rw [torusUnit, real_inner_smul_left]
      simp [Quaternion.inner_def, field, vectors]
    rw [torusFrame, h5, zero_smul, sub_zero]
    simp [vectors]
  have h5 : ⟪imaginary b (-a) (b - a), imaginary 1 (-1) 0⟫ = a + b := by
    simp [Quaternion.inner_def, add_comm]
  have h6 : ⟪torusUnit (1, 1) * imaginary b (-a) (b - a), imaginary 1 (-1) 0⟫ =
      s⁻¹ * (2 * (b - a)) := by
    rw [torusUnit, smul_mul_assoc, real_inner_smul_left]
    refine congrArg (s⁻¹ * ·) ?_
    simp [Quaternion.inner_def, field]
    ring
  have h7 : A 0 (imaginary b (-a) (b - a)) = w := by
    show (∑ c, ‖torusFrame (r 0) c‖ ^ 2)⁻¹ • (⟨⟪_, torusFrame (r 0) 1⟫,
      ⟪torusUnit (r 0) * _, torusFrame (r 0) 1⟫⟩ : ℂ) = w
    rw [hr, h4, h5, h6, h1, h2, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hf), hm,
      inv_smul_smul₀ h0.ne']
  refine ⟨a, b, ?_⟩
  have h8 := hasDerivAt_apply (A := A) (fun x c p => ?_) ?_ h3 (by rw [hr]; ext <;> simp [vectors])
  · rw [h7] at h8
    refine h8.congr_of_eventuallyEq (.of_forall fun x => ?_)
    exact rootLine_apply (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
  · simp only [A, mul_smul_comm, real_inner_smul_left, hm]
    rw [smul_comm]
  · have h9 (x : ℝ) : (r x).1 ≠ 0 ∧ (r x).2 ≠ 0 := ⟨Circle.coe_ne_zero _, Circle.coe_ne_zero _⟩
    have hrc : Continuous r := by fun_prop
    have hu : Continuous fun x => torusUnit (r x) := continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_torusUnit (h9 x).1 (h9 x).2).continuousAt.comp hrc.continuousAt
    have hq (c : Fin 2) : Continuous fun x => torusFrame (r x) c :=
      continuous_iff_continuousAt.2 fun x =>
        (contDiffAt_torusFrame (h9 x).1 (h9 x).2 c).continuousAt.comp hrc.continuousAt
    have hu' := hu.comp (continuous_fst (X := ℝ) (Y := ℍ[ℝ]))
    have hq' (c : Fin 2) := (hq c).comp (continuous_fst (X := ℝ) (Y := ℍ[ℝ]))
    have hD : Continuous fun x => ∑ c, ‖torusFrame (r x) c‖ ^ 2 :=
      continuous_finsetSum _ fun c _ => (hq c).norm.pow 2
    simp only [A, Complex.mk_eq_add_mul_I]
    refine ContinuousAt.smul ((hD.comp continuous_fst).continuousAt.inv₀ ?_) ?_
    · exact (isPlaneFrame_torusFrame (h9 0).1 (h9 0).2).sum_pos.ne'
    · exact ((Complex.continuous_ofReal.comp (continuous_snd.inner (hq' 1))).add
        ((Complex.continuous_ofReal.comp ((hu'.mul continuous_snd).inner (hq' 1))).mul
          continuous_const)).continuousAt

omit h1 h2 in
/-- **The field of lines.** -/
theorem isLineOf_rootLine :
    InstantonKnot.IsLineOf ((𝓡 1).prod (𝓡 1)) {1} fun z => rootLine (torusRoot z) := by
  have h0 {u : ℂ} {c : Circle} (h : u ^ 2 = c) : u ≠ 0 ∧ Complex.normSq u = 1 := by
    have h1 : ‖u‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero, ← norm_pow, h, Circle.norm_coe]
    exact ⟨norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero), by
      rw [Complex.normSq_eq_norm_sq, h1, one_pow]⟩
  have h1 (z : Circle × Circle) :=
    isPlaneFrame_torusFrame (h0 (torusRoot_sq z).1).1 (h0 (torusRoot_sq z).2).1
  have hc (a b : Fin 2) : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun z => rootLine (torusRoot z) a b := by
    intro z
    obtain ⟨ρ, hρ⟩ := exists_squareRoot (Circle.coe_ne_zero z.1)
    obtain ⟨τ, hτ⟩ := exists_squareRoot (Circle.coe_ne_zero z.2)
    have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun w : Circle × Circle => (w.1 : ℂ) :=
      contMDiff_coe_sphere.comp contMDiff_fst
    have h3 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun w : Circle × Circle => (w.2 : ℂ) :=
      contMDiff_coe_sphere.comp contMDiff_snd
    have h4 := (hρ.self_of_nhds.1.comp_contMDiffAt (f := fun w : Circle × Circle => (w.1 : ℂ))
      h2.contMDiffAt).prodMk_space (hτ.self_of_nhds.1.comp_contMDiffAt
        (f := fun w : Circle × Circle => (w.2 : ℂ)) h3.contMDiffAt)
    refine ((contDiffAt_rootLine (h0 hρ.self_of_nhds.2).1 (h0 hτ.self_of_nhds.2).1
      a b).comp_contMDiffAt h4).congr_of_eventuallyEq ?_
    filter_upwards [h2.continuous.continuousAt.eventually hρ,
      h3.continuous.continuousAt.eventually hτ] with w h5 h6
    exact congrFun (congrFun (rootLine_eq ((torusRoot_sq w).1.trans h5.2.symm)
      ((torusRoot_sq w).2.trans h6.2.symm)) a) b
  refine ⟨⟨hc, fun z => (h1 z).exists_projectsOnto⟩, fun z => ?_, fun z hz => ?_⟩
  · have h2 : rootLine (torusRoot z) 0 0 = 0 ↔ torusFrame (torusRoot z) 0 = 0 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [rootLine, planeLine, smul_eq_zero] at h
        exact inner_self_eq_zero.1 (congrArg Complex.re (h.resolve_left (inv_ne_zero
          (h1 z).sum_pos.ne')))
      · rw [rootLine, planeLine, h, mul_zero, inner_zero_left]
        exact smul_zero _
    rw [h2, torusFrame_eq_zero_iff (h0 (torusRoot_sq z).1).2 (h0 (torusRoot_sq z).2).2,
      (torusRoot_sq z).1, (torusRoot_sq z).2, Circle.coe_eq_one, Circle.coe_eq_one]
    exact (Prod.ext_iff (x := z) (y := 1)).symm
  · obtain rfl : z = 1 := hz
    intro w
    obtain ⟨a, b, hw⟩ := exists_hasDerivAt w
    let c (x : ℝ) : Circle × Circle := (Circle.exp (x * (2 * a)), Circle.exp (x * (2 * b)))
    have hc0 : c 0 = 1 := by simp [c]
    have he (a : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun x => Circle.exp (x * a) :=
      contMDiff_circleExp.comp (contDiff_id.mul contDiff_const).contMDiff
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c 0 :=
      ((he (2 * a)).prodMk (he (2 * b))).mdifferentiable (by simp) 0
    have h3 : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
        (fun z => rootLine (torusRoot z) 0 1) (c 0) := (hc 0 1).mdifferentiable (by simp) _
    have h4 := hw.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq
      (f₁ := (fun z => rootLine (torusRoot z) 0 1) ∘ c) (.of_forall fun x => ?_)
    · have h5 := hasMFDerivAt_unique (h3.hasMFDerivAt.comp 0 h2.hasMFDerivAt) h4
      have h6 : ∀ z, c 0 = z → ∃ v, @Eq ℂ (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
          (fun z => rootLine (torusRoot z) 0 1) z v) w := by
        rintro _ rfl
        exact ⟨mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c 0 (1 : ℝ),
          (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h5).trans (one_smul ℝ w)⟩
      exact h6 1 hc0
    · have h5 (a : ℝ) : (Circle.exp (x * (2 * a)) : ℂ) = (Circle.exp (x * a) : ℂ) ^ 2 := by
        rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
        push_cast
        ring_nf
      exact congrFun (congrFun (rootLine_eq ((torusRoot_sq _).1.trans (h5 a))
        ((torusRoot_sq _).2.trans (h5 b))) 0) 1

end FurtherProofs.Orbifold
