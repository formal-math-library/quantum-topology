/-
Moving parallels of tubes in the shell, in polar coordinates.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.TubeFun
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Moving strands in polar coordinates

A strand of a cable moving along a path `γ` in the disc sweeps out the points
`ρ • T i (± θ, γ ρ)` of the shell.  We study this map of the radius and the angle, and the polar
coordinates of the round annulus that give a parametrisation by a compact surface.

## Main definitions and results

* `Lasagna.strandSheet`, `Lasagna.strandSheetField`: the map and the field along it.
* `Lasagna.injective_fderiv_strandSheet`, `Lasagna.strandSheetField_ne`: it is immersed and the
  field is nowhere tangent.
* `Lasagna.polarAt`, `Lasagna.unpolar`: the coordinates and their inverse.
-/

open scoped Manifold ContDiff
open Filter Topology

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} (T : Knot.Tube L) (γ V : Strand k → ℝ → ℂ) (a : Strand k)

/-- A moving strand as a map of the radius and the angle. -/
def strandSheet (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  q.1 • tubeFun T a.1 (a.direction * q.2, γ a q.1)

/-- The field along a moving strand which at the radius `r` has the vector `V a r` of the disc. -/
def strandSheetField (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  q.1 • fderiv ℝ (tubeFun T a.1) (a.direction * q.2, γ a q.1) ((0 : ℝ), V a q.1)

theorem direction_mul_int (n : ℤ) :
    ∃ n' : ℤ, a.direction * (n * (2 * Real.pi)) = n' * (2 * Real.pi) := by
  rcases a.direction_eq with h | h <;> rw [h]
  · exact ⟨n, one_mul _⟩
  · exact ⟨-n, by push_cast; ring⟩

theorem strandSheet_periodic (r θ : ℝ) (n : ℤ) :
    strandSheet T γ a (r, θ + n * (2 * Real.pi)) = strandSheet T γ a (r, θ) := by
  obtain ⟨n', h⟩ := direction_mul_int a n
  simp only [strandSheet, mul_add, h, tubeFun_periodic]

theorem strandSheetField_periodic (r θ : ℝ) (n : ℤ) :
    strandSheetField T γ V a (r, θ + n * (2 * Real.pi)) = strandSheetField T γ V a (r, θ) := by
  obtain ⟨n', h⟩ := direction_mul_int a n
  have e : (fun x : ℝ × ℂ => tubeFun T a.1 (x + ((n' : ℝ) * (2 * Real.pi), (0 : ℂ)))) =
      tubeFun T a.1 := by
    funext x
    rw [show x + ((n' : ℝ) * (2 * Real.pi), (0 : ℂ)) = (x.1 + n' * (2 * Real.pi), x.2) by
      ext <;> simp]
    exact tubeFun_periodic T a.1 x.1 x.2 n'
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := tubeFun T a.1)
    (x := (a.direction * θ, γ a r)) ((n' : ℝ) * (2 * Real.pi), (0 : ℂ))
  rw [e] at h2
  simp only [strandSheetField, mul_add, h]
  rw [h2, Prod.mk_add_mk, add_zero]

theorem fderiv_strandSheet_periodic (r θ : ℝ) (n : ℤ) :
    fderiv ℝ (strandSheet T γ a) (r, θ + n * (2 * Real.pi)) =
      fderiv ℝ (strandSheet T γ a) (r, θ) := by
  have e : (fun x : ℝ × ℝ => strandSheet T γ a (x + ((0 : ℝ), (n : ℝ) * (2 * Real.pi)))) =
      strandSheet T γ a := by
    funext x
    rw [show x + ((0 : ℝ), (n : ℝ) * (2 * Real.pi)) = (x.1, x.2 + n * (2 * Real.pi)) by
      ext <;> simp]
    exact strandSheet_periodic T γ a x.1 x.2 n
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := strandSheet T γ a) (x := ((r, θ) : ℝ × ℝ))
    ((0 : ℝ), (n : ℝ) * (2 * Real.pi))
  rw [e, Prod.mk_add_mk, add_zero] at h2
  exact h2.symm

theorem norm_strandSheet {q : ℝ × ℝ} (h : 0 ≤ q.1) : ‖strandSheet T γ a q‖ = q.1 := by
  rw [strandSheet, norm_smul, norm_tubeFun, mul_one, Real.norm_of_nonneg h]

/-- Moving strands that do not meet have disjoint sheets, embedded up to the period. -/
theorem strandSheet_eq {b : Strand k} {q q' : ℝ × ℝ} (hq : 0 < q.1) (hq' : 0 < q'.1)
    (hdisj : a.1 = b.1 → γ a q.1 = γ b q.1 → a = b)
    (h : strandSheet T γ a q = strandSheet T γ b q') :
    a = b ∧ q.1 = q'.1 ∧ ∃ n : ℤ, q'.2 = q.2 + n * (2 * Real.pi) := by
  have h1 : q.1 = q'.1 := by
    rw [← norm_strandSheet T γ a hq.le, h, norm_strandSheet T γ b hq'.le]
  have h2 : tubeFun T a.1 (a.direction * q.2, γ a q.1) =
      tubeFun T b.1 (b.direction * q'.2, γ b q.1) := by
    simp only [strandSheet, ← h1] at h
    exact smul_right_injective _ hq.ne' h
  obtain ⟨hi, hw, n, hn⟩ := T.injective (Subtype.ext h2)
  obtain rfl := hdisj hi hw
  refine ⟨rfl, h1, ?_⟩
  rcases a.direction_eq with e | e <;> rw [e] at hn
  · exact ⟨-n, by push_cast; linarith⟩
  · exact ⟨n, by linarith⟩

variable {γ V}

theorem contDiff_strandSheet (hγ : ContDiff ℝ ∞ (γ a)) : ContDiff ℝ ∞ (strandSheet T γ a) :=
  contDiff_fst.smul ((contDiff_tubeFun T a.1).comp
    ((contDiff_const.mul contDiff_snd).prodMk (hγ.comp contDiff_fst)))

theorem contDiff_strandSheetField (hγ : ContDiff ℝ ∞ (γ a)) (hV : ContDiff ℝ ∞ (V a)) :
    ContDiff ℝ ∞ (strandSheetField T γ V a) :=
  contDiff_fst.smul ((((contDiff_tubeFun T a.1).fderiv_right (by simp)).comp
    ((contDiff_const.mul contDiff_snd).prodMk (hγ.comp contDiff_fst))).clm_apply
      (contDiff_const.prodMk (hV.comp contDiff_fst)))

theorem fderiv_strandSheet (hγ : ContDiff ℝ ∞ (γ a)) (q v : ℝ × ℝ) :
    fderiv ℝ (strandSheet T γ a) q v = v.1 • tubeFun T a.1 (a.direction * q.2, γ a q.1) +
      q.1 • fderiv ℝ (tubeFun T a.1) (a.direction * q.2, γ a q.1)
        (a.direction * v.2, v.1 • deriv (γ a) q.1) := by
  have hin : HasFDerivAt (fun p : ℝ × ℝ => (a.direction * p.2, γ a p.1))
      ((a.direction • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (γ a) q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) q :=
    ((hasFDerivAt_snd (p := q)).const_mul a.direction).prodMk
      (((hγ.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_fst)
  have h := (hasFDerivAt_fst (p := q) (𝕜 := ℝ)).smul
    (((contDiff_tubeFun T a.1).differentiable (by simp) _).hasFDerivAt.comp q hin)
  rw [show strandSheet T γ a = _ from rfl]
  erw [h.fderiv]
  simp [add_comm]

/-- The radial part of a vector tangent to a sheet. -/
theorem inner_fderiv_strandSheet (hγ : ContDiff ℝ ∞ (γ a)) (q v : ℝ × ℝ) :
    inner ℝ (tubeFun T a.1 (a.direction * q.2, γ a q.1)) (fderiv ℝ (strandSheet T γ a) q v) =
      v.1 := by
  rw [fderiv_strandSheet T a hγ, inner_add_right, inner_smul_right, inner_smul_right,
    inner_tubeFun_fderiv, real_inner_self_eq_norm_sq, norm_tubeFun]
  ring

theorem injective_fderiv_strandSheet (hγ : ContDiff ℝ ∞ (γ a)) {q : ℝ × ℝ} (hq : q.1 ≠ 0) :
    Function.Injective (fderiv ℝ (strandSheet T γ a) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : v.1 = 0 := by rw [← inner_fderiv_strandSheet T a hγ q v, hv, inner_zero_right]
  rw [fderiv_strandSheet T a hγ, h1, zero_smul, zero_add, zero_smul, smul_eq_zero] at hv
  have h2 := congrArg Prod.fst
    ((injective_iff_map_eq_zero _).1 (injective_fderiv_tubeFun T a.1 _) _ (hv.resolve_left hq))
  exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_left a.direction_ne_zero)

theorem strandSheetField_ne (hγ : ContDiff ℝ ∞ (γ a)) {q : ℝ × ℝ} (hV : V a q.1 ≠ 0)
    (hq : q.1 ≠ 0) (v : ℝ × ℝ) :
    strandSheetField T γ V a q ≠ fderiv ℝ (strandSheet T γ a) q v := fun h => by
  have h1 : v.1 = 0 := by
    rw [← inner_fderiv_strandSheet T a hγ q v, ← h, strandSheetField, inner_smul_right,
      inner_tubeFun_fderiv, mul_zero]
  rw [fderiv_strandSheet T a hγ, h1, zero_smul, zero_add, zero_smul] at h
  exact hV (congrArg Prod.snd (injective_fderiv_tubeFun T a.1 _ (smul_right_injective _ hq h)))

/-- The radius of a time in the round annulus. -/
def annRadius (r : ℝ) : ℝ := (3 * r - 1) / 2

/-- The point of the round annulus at a time and an angle. -/
def unpolar (q : ℝ × ℝ) : ℂ := annRadius q.1 • Complex.exp (q.2 * Complex.I)

/-- The time and a branch of the angle, smooth near `z₀`. -/
def polarAt (z₀ z : ℂ) : ℝ × ℝ :=
  ((2 * ‖z‖ + 1) / 3, z₀.arg + (Complex.log (z / z₀)).im)

theorem norm_unpolar {q : ℝ × ℝ} (h : 1 / 3 ≤ q.1) : ‖unpolar q‖ = annRadius q.1 := by
  rw [unpolar, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg]
  unfold annRadius
  linarith

theorem annRadius_polarAt (z₀ z : ℂ) : annRadius (polarAt z₀ z).1 = ‖z‖ := by
  simp only [annRadius, polarAt]
  ring

theorem exists_polarAt_eq {z₀ z : ℂ} (h₀ : z₀ ≠ 0) (hz : z ≠ 0) :
    ∃ n : ℤ, polarAt z₀ z = (((2 * ‖z‖ + 1) / 3), z.arg + n * (2 * Real.pi)) := by
  have h : ((z₀.arg + (z / z₀).arg : ℝ) : Real.Angle) = (z.arg : Real.Angle) := by
    rw [Real.Angle.coe_add, Complex.arg_div_coe_angle hz h₀, add_sub_cancel]
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  refine ⟨n, Prod.ext rfl ?_⟩
  simp only [polarAt, Complex.log_im]
  linarith

theorem unpolar_polarAt {z₀ z : ℂ} (h₀ : z₀ ≠ 0) (hz : z ≠ 0) :
    unpolar (polarAt z₀ z) = z := by
  obtain ⟨n, hn⟩ := exists_polarAt_eq h₀ hz
  rw [unpolar, annRadius_polarAt, hn, Complex.real_smul]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.norm_mul_exp_arg_mul_I]

theorem contDiff_unpolar : ContDiff ℝ ∞ unpolar :=
  (((contDiff_const.mul contDiff_fst).sub contDiff_const).div_const _).smul
    (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)

theorem contDiffAt_polarAt {z₀ z : ℂ} (hz : z ≠ 0) (hs : z / z₀ ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (polarAt z₀) z :=
  (((contDiffAt_const.mul (contDiffAt_norm ℝ hz)).add contDiffAt_const).div_const _).prodMk
    (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp z (contDiffAt_id.div_const z₀))))

theorem polarAt_self {z : ℂ} (hz : z ≠ 0) : polarAt z z = ((2 * ‖z‖ + 1) / 3, z.arg) := by
  simp [polarAt, div_self hz]

theorem contDiffAt_polarAt_self {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (polarAt z) z :=
  contDiffAt_polarAt hz (by rw [div_self hz]; exact Complex.one_mem_slitPlane)

/-- The differential of the coordinates inverts that of their inverse. -/
theorem fderiv_unpolar_polarAt {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ unpolar (polarAt z z) (fderiv ℝ (polarAt z) z v) = v := by
  have h := ((contDiff_unpolar.differentiable (by simp) _).hasFDerivAt.comp z
    ((contDiffAt_polarAt_self hz).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := id) (by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact (unpolar_polarAt hz hw).symm)
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id z)) v

theorem fderiv_polarAt_injective {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ (polarAt z) z) :=
  Function.LeftInverse.injective (g := fderiv ℝ unpolar (polarAt z z)) (fderiv_unpolar_polarAt hz)

theorem fderiv_polarAt_unpolar {z : ℂ} (hz : z ≠ 0) (w : ℝ × ℝ) :
    fderiv ℝ (polarAt z) z (fderiv ℝ unpolar (polarAt z z) w) = w := by
  let P : ℂ →ₗ[ℝ] ℝ × ℝ := (fderiv ℝ (polarAt z) z).toLinearMap
  have hP : Function.Injective P := fderiv_polarAt_injective hz
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := P) (by simp [Complex.finrank_real_complex])).1 hP w
  exact congrArg (fderiv ℝ (polarAt z) z) (fderiv_unpolar_polarAt hz v)

/-- The area scales positively along the inverse coordinates. -/
theorem det_fderiv_unpolar (q u v : ℝ × ℝ) :
    (fderiv ℝ unpolar q u).re * (fderiv ℝ unpolar q v).im -
      (fderiv ℝ unpolar q u).im * (fderiv ℝ unpolar q v).re =
      3 / 2 * annRadius q.1 * (u.1 * v.2 - u.2 * v.1) := by
  have hf : ∀ w : ℝ × ℝ, fderiv ℝ unpolar q w =
      ((3 / 2 * w.1 : ℝ) : ℂ) * Complex.exp (q.2 * Complex.I) +
        ((annRadius q.1 * w.2 : ℝ) : ℂ) * (Complex.exp (q.2 * Complex.I) * Complex.I) := fun w => by
    have hr := (((hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 3).sub_const
      1).mul_const (2⁻¹ : ℝ)
    have he := ((Complex.ofRealCLM.hasFDerivAt.comp q (hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ)
      (F := ℝ))).mul_const Complex.I).cexp
    have h := hr.smul he
    have e : unpolar = fun p : ℝ × ℝ =>
        ((3 * p.1 - 1) * 2⁻¹) • Complex.exp (((Complex.ofRealCLM ∘ Prod.snd) p) * Complex.I) := rfl
    rw [e]
    erw [h.fderiv]
    simp [annRadius, Complex.real_smul]
    ring
  simp only [hf, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (3 / 2 * annRadius q.1 * (u.1 * v.2 - u.2 * v.1)) *
    Real.cos_sq_add_sin_sq q.2

end Lasagna

end
