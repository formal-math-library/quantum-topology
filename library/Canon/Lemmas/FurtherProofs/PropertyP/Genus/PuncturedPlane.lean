/-
Coverings of the plane without finitely many points, with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SurfaceEnd
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Branched coverings of the plane

Let a function on the plane have finitely many simple zeros and a `k`-th root far out.  The surface
on which it has a `k`-th root is a covering of the plane without the zeros, with `k` sheets far out.
It has a frame which is orthonormal for a metric with cylindrical ends.

## Main definitions

* `FurtherProofs.PropertyP.PuncturedPlane k`: the functions, with coordinates near the zeros.
* `FurtherProofs.PropertyP.PuncturedPlane.frame`: the frame of the covering.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function on the plane which has a `k`-th root far out and finitely many simple zeros.  Near
the zero `zero l` it is the coordinate `z` of the point `zero l + scale l * z`, or the conjugate of
`z`. -/
structure PuncturedPlane (k : ℕ) where
  /-- The function. -/
  toFun : C(ℂ, ℂ)
  /-- The root far out. -/
  outerRoot : C(ℂ, ℂ)
  /-- The number of the zeros. -/
  card : ℕ
  /-- The zeros. -/
  zero : Fin card → ℂ
  /-- The scale and the direction of the coordinates. -/
  scale : Fin card → ℂ
  /-- The identity or the conjugation. -/
  branch : Fin card → ℂ →+* ℂ
  /-- The radius of the coordinates. -/
  radius : ℝ
  contDiff_toFun : ContDiff ℝ ∞ toFun
  outerRoot_pow (z : ℂ) : 3 ≤ ‖z‖ → outerRoot z ^ k = toFun z
  one_le_norm_outerRoot (z : ℂ) : 3 ≤ ‖z‖ → 1 ≤ ‖outerRoot z‖
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  norm_scale (l : Fin card) : ‖scale l‖ = 1 / 2
  branch_eq (l : Fin card) : branch l = RingHom.id ℂ ∨ branch l = starRingEnd ℂ
  norm_le (l : Fin card) (z : ℂ) : ‖z‖ < radius → ‖zero l + scale l * z‖ ≤ 2
  apply_eq (l : Fin card) (z : ℂ) : ‖z‖ < radius → toFun (zero l + scale l * z) = branch l z
  exists_eq (z : ℂ) : ‖toFun z‖ < radius → ∃ l w, ‖w‖ < radius ∧ zero l + scale l * w = z
  eq_of_eq (l l' : Fin card) (z z' : ℂ) : ‖z‖ < radius → ‖z'‖ < radius →
    zero l + scale l * z = zero l' + scale l' * z' → l = l'

namespace PuncturedPlane

variable {k : ℕ} (Z : PuncturedPlane k)

theorem outerRoot_ne_zero {z : ℂ} (hz : 3 ≤ ‖z‖) : Z.outerRoot z ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le (Z.one_le_norm_outerRoot z hz))

/-! ### Coordinates of the ends -/

/-- The point of the plane far out with a given time and angle. -/
def outerPoint (s : ℂ) : ℂ := 3 * Complex.exp (2 * π * (s + 2))

theorem norm_outerPoint (s : ℂ) : ‖outerPoint s‖ = 3 * exp (2 * π * (s.re + 2)) := by
  rw [outerPoint, norm_mul, Complex.norm_exp]
  simp

theorem norm_outerPoint_ge {s : ℂ} (hs : 0 ≤ s.re) : 3 ≤ ‖outerPoint s‖ := by
  rw [norm_outerPoint]
  have h1 : 1 ≤ exp (2 * π * (s.re + 2)) := one_le_exp (by positivity)
  linarith

theorem outerPoint_eq (s : ℂ) :
    outerPoint s = ‖outerPoint s‖ * Complex.exp (2 * π * s.im * Complex.I) := by
  rw [norm_outerPoint, outerPoint]
  push_cast
  rw [mul_assoc (3 : ℂ), ← Complex.exp_add]
  congr 2
  conv_lhs => rw [← Complex.re_add_im s]
  ring

theorem outerPoint_eq_iff (s s' : ℂ) :
    outerPoint s = outerPoint s' ↔ ∃ m : ℤ, s = s' + m * Complex.I := by
  rw [outerPoint, outerPoint, mul_right_inj' three_ne_zero, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
    have h2 := mul_left_cancel₀ h1 (h.trans (by ring : _ = 2 * π * (s' + 2 + m * Complex.I)))
    linear_combination h2
  · rw [h]
    ring

theorem contDiff_exp_mul_I (c : ℂ) : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (c * θ * Complex.I) :=
  Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

theorem contDiff_outerPoint : ContDiff ℝ ∞ outerPoint :=
  contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))

theorem hasDerivAt_outerPoint (s : ℂ) : HasDerivAt outerPoint (2 * π * outerPoint s) s := by
  have h1 := ((((hasDerivAt_id s).add_const (2 : ℂ)).const_mul (2 * π : ℂ)).cexp).const_mul (3 : ℂ)
  refine h1.congr_deriv ?_
  simp only [outerPoint, id]
  ring

theorem outerPoint_ne_zero (s : ℂ) : outerPoint s ≠ 0 :=
  mul_ne_zero three_ne_zero (Complex.exp_ne_zero _)

/-- The root on the ends at the zeros, up to the conjugation. -/
def innerRoot (s : ℂ) : ℂ := 3 * Z.radius * (outerPoint s)⁻¹

theorem three_mul_radius_ne_zero : (3 * Z.radius : ℂ) ≠ 0 :=
  mul_ne_zero three_ne_zero (Complex.ofReal_ne_zero.2 Z.radius_pos.ne')

theorem innerRoot_ne_zero (s : ℂ) : Z.innerRoot s ≠ 0 :=
  mul_ne_zero Z.three_mul_radius_ne_zero (inv_ne_zero (outerPoint_ne_zero s))

theorem innerRoot_eq_iff (s s' : ℂ) :
    Z.innerRoot s = Z.innerRoot s' ↔ ∃ m : ℤ, s = s' + m * Complex.I := by
  rw [innerRoot, innerRoot, mul_right_inj' Z.three_mul_radius_ne_zero, inv_inj, outerPoint_eq_iff]

theorem norm_innerRoot (s : ℂ) : ‖Z.innerRoot s‖ = Z.radius * exp (-(2 * π * (s.re + 2))) := by
  rw [innerRoot, norm_mul, norm_inv, norm_outerPoint, exp_neg, norm_mul, Complex.norm_real,
    norm_of_nonneg Z.radius_pos.le, Complex.norm_ofNat]
  field_simp

theorem innerRoot_eq (s : ℂ) :
    Z.innerRoot s = ‖Z.innerRoot s‖ * Complex.exp (-(2 * π) * s.im * Complex.I) := by
  have h1 : (‖Z.innerRoot s‖ : ℂ) = 3 * Z.radius * (‖outerPoint s‖ : ℂ)⁻¹ := by
    rw [innerRoot, norm_mul, norm_inv, norm_mul, Complex.norm_real, norm_of_nonneg Z.radius_pos.le,
      Complex.norm_ofNat]
    push_cast
    rfl
  rw [h1, innerRoot]
  conv_lhs => rw [outerPoint_eq, mul_inv, ← Complex.exp_neg]
  rw [mul_assoc (3 * (Z.radius : ℂ))]
  congr 3
  ring

theorem norm_innerRoot_lt {s : ℂ} (hs : 0 ≤ s.re) : ‖Z.innerRoot s‖ < Z.radius := by
  rw [norm_innerRoot]
  exact mul_lt_of_lt_one_right Z.radius_pos (exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))

theorem contDiff_innerRoot : ContDiff ℝ ∞ Z.innerRoot :=
  contDiff_const.mul (contDiff_outerPoint.inv outerPoint_ne_zero)

theorem norm_branch (l : Fin Z.card) (z : ℂ) : ‖Z.branch l z‖ = ‖z‖ := by
  rcases Z.branch_eq l with h | h <;> simp [h]

theorem continuous_branch (l : Fin Z.card) : Continuous (Z.branch l) := by
  rcases Z.branch_eq l with h | h
  · simpa [h] using continuous_id
  · simpa [h] using Complex.continuous_conj

/-! ### The frame -/

/-- The factor of the frame of the plane. -/
def factor (z : ℂ) : ℝ :=
  √((1 - smoothTransition (‖z‖ ^ 2 - 4)) * (π * k * ‖Z.toFun z‖) ^ 2 +
    smoothTransition (‖z‖ ^ 2 - 4) * (2 * π * ‖z‖) ^ 2)

theorem factor_of_le {z : ℂ} (hz : ‖z‖ ≤ 2) : Z.factor z = π * k * ‖Z.toFun z‖ := by
  rw [factor, smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z]), sub_zero, one_mul,
    zero_mul, add_zero, sqrt_sq (by positivity)]

theorem factor_of_ge {z : ℂ} (hz : 3 ≤ ‖z‖) : Z.factor z = 2 * π * ‖z‖ := by
  rw [factor, smoothTransition.one_of_one_le (by nlinarith), sub_self, zero_mul, zero_add, one_mul,
    sqrt_sq (by positivity)]

variable [NeZero k]

theorem factor_sq_pos {z : ℂ} (hz : Z.toFun z ≠ 0) :
    0 < (1 - smoothTransition (‖z‖ ^ 2 - 4)) * (π * k * ‖Z.toFun z‖) ^ 2 +
      smoothTransition (‖z‖ ^ 2 - 4) * (2 * π * ‖z‖) ^ 2 := by
  have h1 : 0 < (π * k * ‖Z.toFun z‖) ^ 2 := by
    have := norm_pos_iff.2 hz
    have : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
    positivity
  have h2 := smoothTransition.nonneg (‖z‖ ^ 2 - 4)
  rcases (smoothTransition.le_one (‖z‖ ^ 2 - 4)).lt_or_eq with h3 | h3
  · have := mul_pos (sub_pos.2 h3) h1
    positivity
  · have h4 : z ≠ 0 := fun h => by
      rw [h, smoothTransition.zero_of_nonpos (by norm_num)] at h3
      norm_num at h3
    have := norm_pos_iff.2 h4
    rw [h3, sub_self, zero_mul, zero_add, one_mul]
    positivity

theorem contDiffAt_factor {z : ℂ} (hz : Z.toFun z ≠ 0) : ContDiffAt ℝ ∞ (Z.factor) z := by
  refine ContDiffAt.sqrt (ContDiff.contDiffAt ?_) (Z.factor_sq_pos hz).ne'
  have h1 : ContDiff ℝ ∞ fun z : ℂ => smoothTransition (‖z‖ ^ 2 - 4) :=
    smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun z : ℂ => ‖Z.toFun z‖ ^ 2 := Z.contDiff_toFun.norm_sq ℝ
  have h3 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  simp only [mul_pow]
  fun_prop

theorem factor_pos {z : ℂ} (hz : Z.toFun z ≠ 0) : 0 < Z.factor z :=
  sqrt_pos.2 (Z.factor_sq_pos hz)

omit [NeZero k] in
theorem toFun_proj_ne_zero (p : RootSpace k Z.toFun) : Z.toFun p.proj ≠ 0 := by
  rw [← p.root_pow]
  exact pow_ne_zero _ p.root_ne_zero

/-- The frame of the covering. -/
def frame (i : Fin 2) (p : RootSpace k Z.toFun) : TangentSpace 𝓘(ℝ, ℂ) p :=
  Z.factor p.proj • VectorField.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RootSpace.proj (planeFrame i) p

theorem mfderiv_proj_frame (i : Fin 2) (p : RootSpace k Z.toFun) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RootSpace.proj p (Z.frame i p) =
      (Z.factor p.proj • (![1, Complex.I] i : ℂ) : ℂ) := by
  rw [frame, map_smul, mfderiv_mpullback (RootSpace.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞)]
  rfl

theorem isLocalFrameOn_frame : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ (Z.frame) univ := by
  have h1 := isLocalFrameOn_mpullback (RootSpace.isLocalDiffeomorph_proj (k := k) (F := Z.toFun)
    𝓘(ℝ, ℂ) ∞) isLocalFrameOn_planeFrame
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun p : RootSpace k Z.toFun => Z.factor p.proj := fun p =>
    ContMDiffAt.comp (g := Z.factor) p
      (Z.contDiffAt_factor (Z.toFun_proj_ne_zero p)).contMDiffAt (RootSpace.contMDiff_proj p)
  refine (isLocalFrameOn_sum_smul h1 (m := fun p => Matrix.diagonal fun _ => Z.factor p.proj)
    (fun i j => ?_) fun p => ?_).1.congr fun i p _ => ?_
  · by_cases h : i = j
    · simpa [h] using h2
    · simpa [h] using contMDiff_const
  · rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun _ _ => Z.factor_pos (Z.toFun_proj_ne_zero p)
  · simp [Matrix.diagonal_apply, frame]

/-! ### The ends -/

section RootEnd

variable {Z} {g r : ℂ → ℂ} (hr0 : ∀ s : ℂ, 0 ≤ s.re → r s ≠ 0)
  (h : ∀ s : ℂ, 0 ≤ s.re → Z.toFun (g s) = r s ^ k)

/-- The point over `g s` with the root `r s`, for `s` in the right half plane. -/
def rootPoint (s : ℂ) : RootSpace k Z.toFun :=
  RootSpace.mk (g ⟨max s.re 0, s.im⟩) (r ⟨max s.re 0, s.im⟩) (hr0 _ (le_max_right s.re 0))
    (h _ (le_max_right s.re 0))

omit [NeZero k] in
theorem max_re_eq {s : ℂ} (hs : 0 < s.re) : (⟨max s.re 0, s.im⟩ : ℂ) = s :=
  Complex.ext (max_eq_left hs.le) rfl

omit [NeZero k] in
theorem proj_rootPoint {s : ℂ} (hs : 0 < s.re) : (rootPoint hr0 h s).proj = g s :=
  congrArg g (max_re_eq hs)

omit [NeZero k] in
theorem root_rootPoint {s : ℂ} (hs : 0 < s.re) : (rootPoint hr0 h s).root = r s :=
  congrArg r (max_re_eq hs)

omit [NeZero k] in
theorem proj_comp_rootPoint_eventuallyEq {s : ℂ} (hs : 0 < s.re) :
    RootSpace.proj ∘ rootPoint hr0 h =ᶠ[𝓝 s] g := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact proj_rootPoint hr0 h hz

theorem contMDiffAt_rootPoint (hg : ContDiff ℝ ∞ g) (hr : Continuous r) {s : ℂ} (hs : 0 < s.re) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (rootPoint hr0 h) s := by
  have h1 : Continuous fun s : ℂ => (⟨max s.re 0, s.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.max continuous_const).prodMk Complex.continuous_im)
  have h2 : Continuous (rootPoint hr0 h) :=
    RootSpace.continuous_iff.2 ⟨hg.continuous.comp h1, hr.comp h1⟩
  exact (RootSpace.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞ _).contMDiffAt_lift h2.continuousAt
    (hg.contMDiff.contMDiffAt.congr_of_eventuallyEq (proj_comp_rootPoint_eventuallyEq hr0 h hs))

/-- An end of the covering: its holomorphic coordinate `g` and the root `r`. -/
def rootEnd {d : ℝ → ℂ} (hd : ContDiff ℝ ∞ d) (hd1 : ∀ θ, ‖d θ‖ = 1) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ s : ℂ, 0 < s.re → HasDerivAt g (Z.factor (g s) * d s.im) s) (hr : Continuous r)
    (hinj : ∀ s s' : ℂ, 0 < s.re → 0 < s'.re →
      (g s = g s' ∧ r s = r s' ↔ ∃ m : ℤ, s = s' + m * Complex.I)) : SurfaceEnd (Z.frame) where
  toFun := rootPoint hr0 h
  direction := d
  contDiff_direction := hd
  norm_direction := hd1
  contMDiffOn_toFun s hs := (contMDiffAt_rootPoint hr0 h hg hr hs).contMDiffWithinAt
  mfderiv_toFun s w hs := by
    have h1 := RootSpace.isLocalDiffeomorph_proj (k := k) (F := Z.toFun) 𝓘(ℝ, ℂ) ∞
    refine ((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (mfderiv_comp_apply s ((h1 _).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiffAt_rootPoint hr0 h hg hr hs).mdifferentiableAt (by simp)) w).symm.trans ?_
    rw [(proj_comp_rootPoint_eventuallyEq hr0 h hs).mfderiv_eq]
    have h2 : ∀ a b : ℝ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RootSpace.proj (rootPoint hr0 h s)
        (a • Z.frame 0 (rootPoint hr0 h s) + b • Z.frame 1 (rootPoint hr0 h s)) =
          (Z.factor (g s) * (a + b * Complex.I) : ℂ) := fun a b => by
      rw [map_add, map_smul, map_smul, mfderiv_proj_frame, mfderiv_proj_frame,
        proj_rootPoint hr0 h hs]
      show a • (Z.factor (g s) • (1 : ℂ)) + b • (Z.factor (g s) • Complex.I) = _
      simp only [Complex.real_smul]
      ring
    refine Eq.trans ?_ (h2 _ _).symm
    refine (DFunLike.congr_fun (hg' s hs).complexToReal_fderiv.hasMFDerivAt.mfderiv w).trans ?_
    rw [Complex.re_add_im, ← mul_assoc]
    rfl
  toFun_eq_iff s s' hs hs' := by
    rw [← hinj s s' hs hs', ← proj_rootPoint hr0 h hs, ← proj_rootPoint hr0 h hs',
      ← root_rootPoint hr0 h hs, ← root_rootPoint hr0 h hs']
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => RootSpace.ext h.1 h.2⟩

end RootEnd

/-- **The ends far out.** -/
def outerEnd (ζ : rootsOfUnity k ℂ) : SurfaceEnd Z.frame :=
  rootEnd (g := outerPoint) (r := fun s => (ζ : ℂˣ) * Z.outerRoot (outerPoint s))
    (d := fun θ => Complex.exp (2 * π * θ * Complex.I))
    (fun s hs => mul_ne_zero (Units.ne_zero _) (Z.outerRoot_ne_zero (norm_outerPoint_ge hs)))
    (fun s hs => by
      rw [mul_pow, (mem_rootsOfUnity' k _).1 ζ.2, one_mul,
        Z.outerRoot_pow _ (norm_outerPoint_ge hs)])
    (contDiff_exp_mul_I _) (fun θ => by exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * π * θ))
    contDiff_outerPoint (fun s hs => by
      refine (hasDerivAt_outerPoint s).congr_deriv ?_
      rw [Z.factor_of_ge (norm_outerPoint_ge hs.le)]
      conv_lhs => rw [outerPoint_eq]
      push_cast
      ring)
    (continuous_const.mul (Z.outerRoot.continuous.comp contDiff_outerPoint.continuous))
    fun s s' _ _ => by
      rw [← outerPoint_eq_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩

/-- The point of the plane near the zero `l` with a given root. -/
def innerPoint (l : Fin Z.card) (s : ℂ) : ℂ := Z.zero l + Z.scale l * Z.innerRoot s ^ k

theorem norm_innerRoot_pow_lt {s : ℂ} (hs : 0 ≤ s.re) : ‖Z.innerRoot s ^ k‖ < Z.radius := by
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) ((Z.norm_innerRoot_lt hs).trans Z.radius_lt_one).le
    (NeZero.ne k)).trans_lt (Z.norm_innerRoot_lt hs)

theorem hasDerivAt_innerPoint (l : Fin Z.card) (s : ℂ) :
    HasDerivAt (Z.innerPoint l) (-(2 * π * k) * Z.scale l * Z.innerRoot s ^ k) s := by
  have h1 : HasDerivAt Z.innerRoot (-(2 * π) * Z.innerRoot s) s := by
    refine (((hasDerivAt_outerPoint s).inv (outerPoint_ne_zero s)).const_mul
      (3 * Z.radius : ℂ)).congr_deriv ?_
    have := outerPoint_ne_zero s
    rw [innerRoot]
    field_simp
  refine (((h1.pow k).const_mul (Z.scale l)).const_add (Z.zero l)).congr_deriv ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [Nat.succ_sub_one, pow_succ]
  push_cast
  ring

/-- **The ends at the zeros.** -/
def innerEnd (l : Fin Z.card) : SurfaceEnd (Z.frame) :=
  rootEnd (g := Z.innerPoint l) (r := fun s => Z.branch l (Z.innerRoot s))
    (d := fun θ => -2 * Z.scale l * Complex.exp (-(2 * π * k) * θ * Complex.I))
    (fun s _ => by simp [innerRoot_ne_zero])
    (fun s hs => by
      rw [innerPoint, Z.apply_eq l _ (Z.norm_innerRoot_pow_lt hs), map_pow])
    (contDiff_const.mul (contDiff_exp_mul_I _)) (fun θ => by
      have h1 : ‖Complex.exp (-(2 * π * k) * θ * Complex.I)‖ = 1 := by
        exact_mod_cast Complex.norm_exp_ofReal_mul_I (-(2 * π * k) * θ)
      rw [norm_mul, norm_mul, Z.norm_scale, h1]
      norm_num)
    (contDiff_const.add (contDiff_const.mul (Z.contDiff_innerRoot.pow k))) (fun s hs => by
      refine (Z.hasDerivAt_innerPoint l s).congr_deriv ?_
      have h1 := Z.norm_innerRoot_pow_lt hs.le
      rw [innerPoint, Z.factor_of_le (Z.norm_le l _ h1), Z.apply_eq l _ h1, norm_branch, norm_pow]
      conv_lhs => rw [innerRoot_eq, mul_pow, ← Complex.exp_nat_mul]
      rw [show (k : ℂ) * (-(2 * π) * s.im * Complex.I) = -(2 * π * k) * s.im * Complex.I by ring]
      push_cast
      ring)
    ((Z.continuous_branch l).comp Z.contDiff_innerRoot.continuous)
    fun s s' _ _ => by
      rw [← Z.innerRoot_eq_iff, (Z.branch l).injective.eq_iff]
      exact ⟨fun h => h.2, fun h => ⟨by rw [innerPoint, h, innerPoint], h⟩⟩

variable {s : ℂ} (hs : 0 < s.re)
include hs

theorem root_outerEnd (ζ : rootsOfUnity k ℂ) :
    ((Z.outerEnd ζ).toFun s).root = (ζ : ℂˣ) * Z.outerRoot (outerPoint s) :=
  root_rootPoint _ _ hs

theorem proj_outerEnd (ζ : rootsOfUnity k ℂ) : ((Z.outerEnd ζ).toFun s).proj = outerPoint s :=
  proj_rootPoint _ _ hs

theorem proj_innerEnd (l : Fin Z.card) :
    ((Z.innerEnd l).toFun s).proj = Z.innerPoint l s :=
  proj_rootPoint _ _ hs

theorem root_innerEnd (l : Fin Z.card) :
    ((Z.innerEnd l).toFun s).root = Z.branch l (Z.innerRoot s) :=
  root_rootPoint _ _ hs

end PuncturedPlane

end FurtherProofs.PropertyP
