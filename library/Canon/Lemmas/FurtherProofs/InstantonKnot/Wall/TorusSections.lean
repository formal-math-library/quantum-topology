/-
Antiholomorphic sections of the line bundle over the flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Antiholomorphic sections over the torus

Over the plane a section of the line bundle of degree one is a function, and the antiholomorphic
sections are the entire functions with the periods of the theta function of Jacobi.  The Fourier
coefficients of such a function are multiples of its mean, so it is a multiple of the theta
function.

## Main result

* `FurtherProofs.InstantonKnot.exists_squareLine_section`: all antiholomorphic sections are
  multiples of one.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Real

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- Integrals of periodic holomorphic functions over horizontal lines are equal. -/
private theorem integral_eq_of_periodic {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (h1 : ∀ z, h (z + 1) = h z) (y : ℝ) :
    ∫ x in (0 : ℝ)..1, h (x + y * Complex.I) = ∫ x in (0 : ℝ)..1, h x := by
  have h2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h 0 (1 + y * Complex.I)
    hd.differentiableOn
  have h3 (t : ℝ) : h (1 + t * Complex.I) = h (t * Complex.I) := by rw [add_comm, h1]
  simp [h3] at h2
  exact (sub_eq_zero.1 h2).symm

/-- A continuous function of period one whose Fourier coefficients vanish is zero. -/
private theorem eq_zero_of_forall_integral {f : ℝ → ℂ} (hf : Continuous f)
    (h1 : Function.Periodic f 1)
    (h0 : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * f x = 0) :
    f = 0 := by
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨h1.lift, continuous_coinduced_dom.2 hf⟩
  have hF : fourierCoeff F = 0 := by
    funext n
    refine (fourierCoeff_eq_intervalIntegral F n 0).trans ?_
    rw [zero_add, one_div_one, one_smul, Pi.zero_apply, ← h0 n]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 : F (x : AddCircle (1 : ℝ)) = f x := rfl
    simp only [h2, fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  funext x
  have h2 := has_pointwise_sum_fourier_series_of_summable (f := F) (hF ▸ summable_zero) x
  rw [hF] at h2
  exact h2.unique (by simp)

/-- **Entire functions with the periods of the theta function** are zero if their mean is zero. -/
private theorem eq_zero_of_integral_eq_zero {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (h1 : ∀ z, h (z + 1) = h z)
    (hI : ∀ z, h (z + Complex.I) = Complex.exp (-π * Complex.I * (Complex.I + 2 * z)) * h z)
    (h0 : ∫ x in (0 : ℝ)..1, h x = 0) : h = 0 := by
  set A : ℤ → ℂ := fun n => ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * h x
  have h2 (n : ℤ) (y : ℝ) : ∫ x in (0 : ℝ)..1,
      Complex.exp (-(2 * π * Complex.I * n * (x + y * Complex.I))) * h (x + y * Complex.I) =
        A n := by
    refine integral_eq_of_periodic (h := fun z => Complex.exp (-(2 * π * Complex.I * n * z)) * h z)
      (by fun_prop) (fun z => ?_) y
    have h3 : -(2 * π * Complex.I * n * (z + 1)) =
        -(2 * π * Complex.I * n * z) + (-n : ℤ) * (2 * π * Complex.I) := by
      push_cast
      ring
    simp only [h1, h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h3 (n : ℤ) : A n = Complex.exp (π + 2 * π * n) * A (n + 1) := by
    rw [← h2 n 1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.ofReal_one, one_mul, hI, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination -(π + 2 * π * n) * Complex.I_sq
  have h4 (n : ℤ) : A n = 0 := by
    have h5 : A 0 = 0 := by simpa [A] using h0
    induction n with
    | zero => exact h5
    | succ n ih => exact (mul_eq_zero.1 ((h3 n).symm.trans ih)).resolve_left (Complex.exp_ne_zero _)
    | pred n ih => rw [h3, sub_add_cancel, ih, mul_zero]
  funext z
  have h5 := eq_zero_of_forall_integral (f := fun x => h (x + z.im * Complex.I))
    (hd.continuous.comp (by fun_prop)) (fun x => ?_) fun n => ?_
  · simpa using congrFun h5 z.re
  · push_cast
    rw [add_right_comm, h1]
  · have h6 := (h2 n z.im).trans (h4 n)
    have h7 (x : ℝ) : Complex.exp (-(2 * π * Complex.I * n * (x + z.im * Complex.I))) =
        Complex.exp (2 * π * n * z.im) * Complex.exp (-(2 * π * Complex.I * n * x)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -(2 * π * n * z.im) * Complex.I_sq
    simp only [h7, mul_assoc (Complex.exp _), intervalIntegral.integral_const_mul] at h6
    exact (mul_eq_zero.1 h6).resolve_left (Complex.exp_ne_zero _)

/-- The complex plane as the plane over the torus. -/
private def plane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun z := WithLp.toLp 2 ![-z.im, z.re]
      invFun x := ⟨x 1, -x 0⟩
      map_add' z w := by ext i; fin_cases i <;> simp [add_comm]
      map_smul' r z := by ext i; fin_cases i <;> simp
      left_inv z := by apply Complex.ext <;> simp
      right_inv x := by ext i; fin_cases i <;> simp }

/-- The point of the torus below a complex number. -/
private def toTorus (z : ℂ) : FlatTorus 2 := FlatTorus.proj (plane z)

private theorem toTorus_apply_zero (z : ℂ) : toTorus z 0 = ((-z.im : ℝ) : AddCircle (1 : ℝ)) := rfl

private theorem toTorus_apply_one (z : ℂ) : toTorus z 1 = ((z.re : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Values of the coordinates over a point of the circle. -/
private theorem exists_equivIco_eq (a r : ℝ) : ∃ m : ℤ,
    (AddCircle.equivIco (1 : ℝ) a (r : AddCircle (1 : ℝ)) : ℝ) = r - m := by
  have h : ((r - AddCircle.equivIco (1 : ℝ) a (r : AddCircle (1 : ℝ)) : ℝ) :
      AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  exact ⟨m, by linarith [(zsmul_one (R := ℝ) m).symm.trans hm]⟩

/-- The factor between a section of the line bundle and a function on the plane. -/
private def factor (z : ℂ) : ℂ :=
  Complex.exp (π * z.im ^ 2 -
    2 * π * Complex.I * z.im * (AddCircle.equivIco (1 : ℝ) ((0 : Fin 3) / 3) (toTorus z 1) : ℝ))

/-- The line bundle near a point over the torus. -/
private theorem exists_eventually (z₀ : ℂ) : ∃ k : squareTorus.Index, ∃ m : ℤ,
    toTorus z₀ ∈ squareTorus.source k ∧ ∀ᶠ z in 𝓝 z₀,
      squareLine.rate k 1 (toTorus z) = 2 * √π * (z.im + m) ∧
        factor z = Complex.exp (π * z.im ^ 2 + 2 * π * Complex.I * m * z.re) *
          squareLine.phase k (toTorus z) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, toTorus z₀ ∈ squareTorus.source k :=
    squareTorus.exists_mem_source _
  obtain ⟨m, hm⟩ := exists_equivIco_eq (k / 3) (-z₀.im)
  have h1 : -z₀.im - m ∈ Ioo (k / 3 : ℝ) (k / 3 + 1) := by
    have h := (AddCircle.equivIco (1 : ℝ) (k / 3) ((-z₀.im : ℝ) : AddCircle (1 : ℝ))).2
    rw [hm] at h
    refine ⟨lt_of_le_of_ne h.1 fun h0 => hk 0 ?_, h.2⟩
    rw [toTorus_apply_zero, h0, ← hm, AddCircle.coe_equivIco]
  have h2 : ContinuousAt (fun z : ℂ => -z.im - m) z₀ := by fun_prop
  refine ⟨k, m, hk, ?_⟩
  filter_upwards [h2.preimage_mem_nhds (isOpen_Ioo.mem_nhds h1)] with z hz
  have h3 : (AddCircle.equivIco (1 : ℝ) (k / 3) (toTorus z 0) : ℝ) = -z.im - m := by
    have h4 : toTorus z 0 = ((-z.im - m : ℝ) : AddCircle (1 : ℝ)) := by
      rw [toTorus_apply_zero, AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := m)).2
        ⟨m, zsmul_one (R := ℝ) m⟩, sub_zero]
    rw [h4, AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self hz)]
  constructor
  · show -(2 * √π) * (AddCircle.equivIco (1 : ℝ) (k / 3) (toTorus z 0) : ℝ) = _
    rw [h3]
    ring
  · have h4 : squareLine.phase k (toTorus z) = Circle.exp (2 * π *
        (AddCircle.equivIco (1 : ℝ) (k / 3) (toTorus z 0) : ℝ) *
          (AddCircle.equivIco (1 : ℝ) ((0 : Fin 3) / 3) (toTorus z 1) : ℝ)) := rfl
    obtain ⟨n, hn⟩ := exists_equivIco_eq ((0 : Fin 3) / 3) z.re
    rw [h4, h3, factor, toTorus_apply_one, hn, Circle.coe_exp, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(m * n), ?_⟩
    push_cast
    ring

/-- Derivatives along the frame over the plane. -/
private theorem frameDeriv_toTorus (g : FlatTorus 2 → ℂ) (z : ℂ) :
    frameDeriv squareTorus.frame 0 g (toTorus z) =
        -((√π)⁻¹ * fderiv ℝ (g ∘ toTorus) z Complex.I) ∧
      frameDeriv squareTorus.frame 1 g (toTorus z) = (√π)⁻¹ * fderiv ℝ (g ∘ toTorus) z 1 := by
  have h1 (i : Fin 2) : frameDeriv squareTorus.frame i g (toTorus z) =
      (√π)⁻¹ • fderiv ℝ (g ∘ FlatTorus.proj) (plane z) (EuclideanSpace.single i 1) := by
    rw [← frameDeriv_torusFrame_proj]
    exact map_smul (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g (toTorus z)) (√π)⁻¹ (torusFrame i (toTorus z))
  have h2 (v : ℂ) : fderiv ℝ (g ∘ toTorus) z v =
      fderiv ℝ (g ∘ FlatTorus.proj) (plane z) (plane v) :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (plane.comp_right_fderiv (f := g ∘ FlatTorus.proj))
  have h3 : plane 1 = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [plane]
  have h4 : plane Complex.I = -EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [plane]
  rw [h1, h1, h2, h2, h3, h4, map_neg]
  simp

/-- A section of the line bundle as a function on the plane. -/
private def unfold (f : FlatTorus 2 → ℂ) (z : ℂ) : ℂ := factor z * f (toTorus z)

private theorem mdifferentiableAt_toTorus (z : ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) toTorus z :=
  ((contMDiff_proj (d := 2) 1 (plane z)).mdifferentiableAt one_ne_zero).comp z
    plane.toContinuousLinearMap.mdifferentiableAt

/-- **The equation over the plane** is that of Cauchy and Riemann. -/
private theorem differentiableAt_unfold {f : FlatTorus 2 → ℂ} {z₀ : ℂ}
    (hf : squareLine.toMetricBundle.IsDiffAt f (toTorus z₀)) :
    DifferentiableAt ℂ (unfold f) z₀ ↔ squareLine.toMetricBundle.deriv 0 f (toTorus z₀) =
      -(Complex.I * squareLine.toMetricBundle.deriv 1 f (toTorus z₀)) := by
  obtain ⟨k, m, hk, h⟩ := exists_eventually z₀
  set R : ℂ → ℂ := squareLine.toMetricBundle.read k f ∘ toTorus
  have hRd : DifferentiableAt ℝ R z₀ := mdifferentiableAt_iff_differentiableAt.1
    (((MetricBundle.isDiffAt_iff hk).1 hf).comp z₀ (mdifferentiableAt_toTorus z₀))
  set e : ℂ → ℂ := fun z => π * z.im ^ 2 + 2 * π * Complex.I * m * z.re
  have he : HasFDerivAt e ((2 * π * z₀.im : ℂ) • Complex.ofRealCLM ∘L Complex.imCLM +
      (2 * π * Complex.I * m) • Complex.ofRealCLM ∘L Complex.reCLM) z₀ := by
    have h0 := ((Complex.ofRealCLM ∘L Complex.imCLM).hasFDerivAt (x := z₀)).pow 2
    refine ((h0.const_mul (π : ℂ)).add ((Complex.ofRealCLM ∘L Complex.reCLM).hasFDerivAt.const_mul
      (2 * π * Complex.I * m))).congr_fderiv ?_
    ext
    simp
    ring
  have h1 : unfold f =ᶠ[𝓝 z₀] fun z => Complex.exp (e z) * R z := by
    filter_upwards [h] with z hz
    rw [unfold, hz.2, mul_assoc]
    rfl
  have h2 := (he.cexp.mul hRd.hasFDerivAt).congr_of_eventuallyEq h1
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right h2.differentiableAt,
    h2.fderiv]
  set u := fderiv ℝ R z₀ 1
  set v := fderiv ℝ R z₀ Complex.I
  have h3 := MetricBundle.turn_deriv hk hf 0
  have h4 := MetricBundle.turn_deriv hk hf 1
  rw [(frameDeriv_toTorus _ z₀).1] at h3
  rw [(frameDeriv_toTorus _ z₀).2] at h4
  have h5 : squareLine.phase k (toTorus z₀) * squareLine.toMetricBundle.deriv 0 f (toTorus z₀) =
      -((√π)⁻¹ * v) := h3.trans (by
    show _ + (0 : ℝ) • (Complex.I * R z₀) = _
    rw [zero_smul, add_zero])
  have h6 : squareLine.phase k (toTorus z₀) * squareLine.toMetricBundle.deriv 1 f (toTorus z₀) =
      (√π)⁻¹ * u + (2 * √π * (z₀.im + m)) * (Complex.I * R z₀) := h4.trans (by
    show _ + squareLine.rate k 1 (toTorus z₀) • (Complex.I * R z₀) = _
    rw [h.self_of_nhds.1, Complex.real_smul]
    push_cast
    rfl)
  have h7 : ((√π : ℝ) : ℂ)⁻¹ * π = (√π : ℝ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_eq_div, div_sqrt]
  set X := v - Complex.I * u + 2 * π * (z₀.im + m) * R z₀
  have h8 : squareLine.phase k (toTorus z₀) * (squareLine.toMetricBundle.deriv 0 f (toTorus z₀) -
      -(Complex.I * squareLine.toMetricBundle.deriv 1 f (toTorus z₀))) = -((√π : ℝ) : ℂ)⁻¹ * X := by
    rw [Complex.ofReal_inv] at h5 h6
    linear_combination h5 + Complex.I * h6 + 2 * (z₀.im + m) * R z₀ * h7 +
      2 * √π * (z₀.im + m) * R z₀ * Complex.I_sq
  have h9 : ((√π : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_pos.2 pi_pos).ne')
  have h10 : squareLine.toMetricBundle.deriv 0 f (toTorus z₀) =
      -(Complex.I * squareLine.toMetricBundle.deriv 1 f (toTorus z₀)) ↔ X = 0 := by
    rw [← sub_eq_zero, ← mul_right_inj' (Circle.coe_ne_zero _), h8, mul_zero, mul_eq_zero,
      or_iff_right (neg_ne_zero.2 h9)]
  rw [h10, ← sub_eq_zero]
  refine (Eq.congr_left ?_).trans (mul_eq_zero.trans (or_iff_right (Complex.exp_ne_zero (e z₀))))
  simp [X, u, v]
  linear_combination -(2 * π * m * R z₀ * Complex.exp (e z₀)) * Complex.I_sq

/-- Points over the same point of the torus. -/
private theorem toTorus_eq_iff {z w : ℂ} :
    toTorus z = toTorus w ↔ ∃ a b : ℤ, w = z + a * 1 + b * Complex.I := by
  have h (z : ℂ) : plane z 0 = -z.im ∧ plane z 1 = z.re := ⟨rfl, rfl⟩
  rw [toTorus, toTorus, proj_eq_proj_iff, Fin.forall_fin_two, (h z).1, (h z).2, (h w).1, (h w).2]
  constructor
  · rintro ⟨⟨b, hb⟩, a, ha⟩
    refine ⟨a, -b, Complex.ext ?_ ?_⟩
    · simp [← ha]
    · simp [← hb]
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨-b, by simp⟩, a, by simp⟩

/-- The functions of sections have the periods of the theta function. -/
private theorem unfold_add (f : FlatTorus 2 → ℂ) (z : ℂ) : unfold f (z + 1) = unfold f z ∧
    unfold f (z + Complex.I) =
      Complex.exp (-π * Complex.I * (Complex.I + 2 * z)) * unfold f z := by
  have h1 : toTorus (z + 1) = toTorus z := (toTorus_eq_iff.2 ⟨1, 0, by simp⟩).symm
  have h2 : toTorus (z + Complex.I) = toTorus z := (toTorus_eq_iff.2 ⟨0, 1, by simp⟩).symm
  constructor
  · rw [unfold, unfold, factor, factor, h1]
    simp
  · obtain ⟨n, hn⟩ := exists_equivIco_eq ((0 : Fin 3) / 3) z.re
    rw [unfold, unfold, factor, factor, h2, ← mul_assoc, ← Complex.exp_add, toTorus_apply_one, hn]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    have h3 : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
    simp only [Complex.add_im, Complex.I_im]
    push_cast
    linear_combination (2 * π * Complex.I) * h3 + (π + 2 * π * z.im) * Complex.I_sq

/-- **Functions with the periods of the theta function** are those of sections. -/
private theorem exists_unfold_eq {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (h1 : ∀ z, h (z + 1) = h z)
    (hI : ∀ z, h (z + Complex.I) = Complex.exp (-π * Complex.I * (Complex.I + 2 * z)) * h z) :
    ∃ f, squareLine.toMetricBundle.IsSmooth f ∧ unfold f = h := by
  have h0 (z : ℂ) : factor z ≠ 0 := Complex.exp_ne_zero _
  have h2 (z : ℂ) : unfold (fun _ => 1) z = factor z := mul_one _
  have h3 : Function.Periodic (fun z => h z / factor z) 1 := fun z => by
    simp only [h1, ← h2, (unfold_add _ z).1]
  have h4 : Function.Periodic (fun z => h z / factor z) Complex.I := fun z => by
    simp only [hI, ← h2, (unfold_add _ z).2]
    exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
  set f : FlatTorus 2 → ℂ := fun q => h (plane.symm (lift q)) / factor (plane.symm (lift q))
  have h5 : unfold f = h := funext fun z => by
    obtain ⟨a, b, hz⟩ := toTorus_eq_iff.1
      ((congrArg proj (plane.apply_symm_apply _)).trans (proj_lift (toTorus z)) :
        toTorus (plane.symm (lift (toTorus z))) = toTorus z)
    have h6 := (h4.int_mul b (plane.symm (lift (toTorus z)) + a * 1)).trans (h3.int_mul a _)
    rw [← hz] at h6
    exact (congrArg (factor z * ·) h6.symm).trans (mul_div_cancel₀ _ (h0 z))
  refine ⟨f, MetricBundle.isSmooth_of_forall fun q => ?_, h5⟩
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨z₀, rfl⟩ := plane.surjective x
  obtain ⟨k, m, hk, h6⟩ := exists_eventually z₀
  refine ⟨k, hk, ?_⟩
  have h7 : squareLine.toMetricBundle.read k f ∘ toTorus =ᶠ[𝓝 z₀] fun z =>
      Complex.exp (-(π * z.im ^ 2 + 2 * π * Complex.I * m * z.re)) * h z := by
    filter_upwards [h6] with z hz
    rw [← h5, unfold, hz.2, Complex.exp_neg, eq_inv_mul_iff_mul_eq₀ (Complex.exp_ne_zero _)]
    exact (mul_assoc _ _ _).symm
  have h8 : ContDiffAt ℝ ∞ (squareLine.toMetricBundle.read k f ∘ toTorus) z₀ := by
    have h9 : ContDiff ℝ ∞ fun z : ℂ => (z.im : ℂ) := (Complex.ofRealCLM ∘L Complex.imCLM).contDiff
    have h10 : ContDiff ℝ ∞ fun z : ℂ => (z.re : ℂ) := (Complex.ofRealCLM ∘L Complex.reCLM).contDiff
    exact (((contDiff_const.mul (h9.pow 2)).add (contDiff_const.mul h10)).neg.cexp.mul
      (hd.contDiff.restrict_scalars ℝ)).contDiffAt.congr_of_eventuallyEq h7
  obtain ⟨Φ, hz, hΦ⟩ := isLocalDiffeomorph_proj (d := 2) ∞ (plane z₀)
  have hq : proj (plane z₀) ∈ Φ.target := hΦ hz ▸ Φ.map_source hz
  have h9 : Φ.symm (proj (plane z₀)) = plane z₀ := by
    rw [hΦ hz]
    exact Φ.left_inv hz
  have h10 := (Φ.symm.contMDiffOn).contMDiffAt (Φ.open_target.mem_nhds hq)
  have h11 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (plane.symm ∘ Φ.symm) (proj (plane z₀)) :=
    (plane.symm.contDiff.contMDiff _).comp _ h10
  refine (ContMDiffAt.comp_of_eq h8.contMDiffAt h11
    ((congrArg plane.symm h9).trans (plane.symm_apply_apply z₀))).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hq] with y hy
  refine congrArg _ (((hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)).symm.trans ?_)
  exact congrArg proj (plane.apply_symm_apply _).symm

/-- **Antiholomorphic sections** of the line bundle are multiples of one section. -/
theorem exists_squareLine_section : ∃ f : FlatTorus 2 → ℂ, squareLine.toMetricBundle.IsSmooth f ∧
    f ≠ 0 ∧ (∀ q, squareLine.toMetricBundle.deriv 0 f q =
      -(Complex.I * squareLine.toMetricBundle.deriv 1 f q)) ∧
    ∀ g : FlatTorus 2 → ℂ, squareLine.toMetricBundle.IsSmooth g →
      (∀ q, squareLine.toMetricBundle.deriv 0 g q =
        -(Complex.I * squareLine.toMetricBundle.deriv 1 g q)) → ∃ c : ℂ, g = c • f := by
  have hI : 0 < Complex.I.im := by simp
  have hd : Differentiable ℂ fun z => jacobiTheta₂ z Complex.I := fun z =>
    differentiableAt_jacobiTheta₂_fst z hI
  obtain ⟨f, hf, hfθ⟩ := exists_unfold_eq hd (fun z => jacobiTheta₂_add_left z _)
    fun z => jacobiTheta₂_add_left' z _
  have h0 : (fun z => jacobiTheta₂ z Complex.I) ≠ 0 := fun h => by
    have h1 := norm_jacobiTheta_sub_one_le hI
    rw [jacobiTheta_eq_jacobiTheta₂, congrFun h 0, Pi.zero_apply, zero_sub, norm_neg, norm_one,
      Complex.I_im, mul_one] at h1
    have h2 : 4 * rexp (-π) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos π)]
      nlinarith [quadratic_le_exp_of_nonneg pi_pos.le, two_le_pi]
    have h3 := exp_pos (-π)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
    linarith
  have h1 (q : FlatTorus 2) : ∃ z, toTorus z = q :=
    ⟨plane.symm (lift q), (congrArg proj (plane.apply_symm_apply _)).trans (proj_lift q)⟩
  have h2 : ∫ x in (0 : ℝ)..1, jacobiTheta₂ x Complex.I ≠ 0 := fun h => h0
    (eq_zero_of_integral_eq_zero hd (fun z => jacobiTheta₂_add_left z _)
      (fun z => jacobiTheta₂_add_left' z _) h)
  refine ⟨f, hf, ?_, fun q => ?_, fun g hg hge => ?_⟩
  · rintro rfl
    exact h0 (hfθ.symm.trans (funext fun z => mul_zero _))
  · obtain ⟨z, rfl⟩ := h1 q
    exact (differentiableAt_unfold (hf.isDiffAt _)).1 (hfθ ▸ hd z)
  · have h3 : Differentiable ℂ (unfold g) := fun z =>
      (differentiableAt_unfold (hg.isDiffAt _)).2 (hge _)
    set c := (∫ x in (0 : ℝ)..1, unfold g x) / ∫ x in (0 : ℝ)..1, jacobiTheta₂ x Complex.I
    have h4 := eq_zero_of_integral_eq_zero (h := fun z => unfold g z - c * jacobiTheta₂ z Complex.I)
      (h3.sub (hd.const_mul c)) (fun z => by rw [(unfold_add g z).1, jacobiTheta₂_add_left])
      (fun z => by rw [(unfold_add g z).2, jacobiTheta₂_add_left']; ring) (by
        rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
          div_mul_cancel₀ _ h2, sub_self]
        · exact (h3.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _
        · exact ((hd.continuous.comp Complex.continuous_ofReal).const_mul c).intervalIntegrable _ _)
    refine ⟨c, funext fun q => ?_⟩
    obtain ⟨z, rfl⟩ := h1 q
    have h5 := sub_eq_zero.1 (congrFun h4 z)
    rw [← congrFun hfθ z, unfold, unfold, mul_left_comm] at h5
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h5

end FurtherProofs.InstantonKnot
