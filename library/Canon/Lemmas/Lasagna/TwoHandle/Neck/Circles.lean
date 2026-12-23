/-
Round circles of the 3-sphere around the axis of a model, as framed oriented links.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Knot.SphereTubeMap
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Circles around an axis

For a height `h`, a radius `ρ` with `h² + ρ² = 1`, a sense `ε` and a number `c` there is in the
3-sphere the circle `x₀ = h`, `x₃ = 0` run in that sense, framed by the constant vector `c e₃`.
Finitely many such circles at different heights form a link.

## Main definitions

* `Lasagna.AxisCircles`: the data of such circles; `Lasagna.AxisCircles.link`: the link.
-/

open scoped Manifold ContDiff
open Metric Set Module

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

private local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The data of `n` circles of the 3-sphere around the axis `x₁ = x₂ = 0`, in `x₃ = 0`. -/
structure AxisCircles (n : ℕ) where
  /-- The heights. -/
  height : Fin n → ℝ
  /-- The radii. -/
  radius : Fin n → ℝ
  /-- The senses. -/
  sense : Fin n → ℝ
  /-- The lengths of the framing vectors. -/
  field : Fin n → ℝ
  radius_pos' : ∀ i, 0 < radius i
  sense_eq' : ∀ i, sense i = 1 ∨ sense i = -1
  field_ne' : ∀ i, field i ≠ 0
  sq_add_sq' : ∀ i, height i ^ 2 + radius i ^ 2 = 1
  height_injective' : Function.Injective height

namespace AxisCircles

variable {n : ℕ} (C : AxisCircles n)

/-- The point of the parameter `t` of the `i`-th circle, in `ℝ⁴`. -/
def point (i : Fin n) (t : ℝ) : E4 :=
  !₂[C.height i, C.radius i * Real.cos (C.sense i * t), C.radius i * Real.sin (C.sense i * t), 0]

/-- The velocity of the `i`-th circle. -/
def velocity (i : Fin n) (t : ℝ) : E4 :=
  !₂[0, -(C.sense i * C.radius i * Real.sin (C.sense i * t)),
    C.sense i * C.radius i * Real.cos (C.sense i * t), 0]

theorem sense_ne (i : Fin n) : C.sense i ≠ 0 := by
  rcases C.sense_eq' i with h | h <;> rw [h] <;> norm_num

theorem norm_sq_point (i : Fin n) (t : ℝ) : ‖C.point i t‖ ^ 2 = 1 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, point]
  nlinarith [C.sq_add_sq' i, Real.cos_sq_add_sin_sq (C.sense i * t)]

/-- The two-parameter map that moves the `i`-th circle in the direction of its framing. -/
def sweepFun (i : Fin n) (q : ℝ × ℝ) : E4 :=
  (Real.sqrt (1 + (q.2 * C.field i) ^ 2))⁻¹ •
    (C.point i q.1 + (q.2 * C.field i) • EuclideanSpace.single 3 1)

theorem norm_sweepFun (i : Fin n) (q : ℝ × ℝ) : ‖C.sweepFun i q‖ = 1 := by
  set s := q.2 * C.field i
  have h : ‖C.point i q.1 + s • EuclideanSpace.single 3 (1 : ℝ)‖ ^ 2 = 1 + s ^ 2 := by
    have := C.norm_sq_point i q.1
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, point] at this ⊢
    exact this
  have hp : 0 < Real.sqrt (1 + s ^ 2) := by positivity
  rw [sweepFun, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
    show ‖C.point i q.1 + s • EuclideanSpace.single 3 (1 : ℝ)‖ = Real.sqrt (1 + s ^ 2) from by
      rw [← h, Real.sqrt_sq (norm_nonneg _)],
    inv_mul_cancel₀ hp.ne']

theorem contDiff_point (i : Fin n) : ContDiff ℝ ∞ (C.point i) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [point] <;> fun_prop

theorem contDiff_sweepFun (i : Fin n) : ContDiff ℝ ∞ (C.sweepFun i) := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 * C.field i := contDiff_snd.mul contDiff_const
  refine ContDiff.smul (((contDiff_const.add (hs.pow 2)).sqrt fun q => by positivity).inv
    fun q => by positivity) ?_
  exact ((C.contDiff_point i).comp contDiff_fst).add (hs.smul contDiff_const)

/-- The same map, into the sphere. -/
def sweep (i : Fin n) (q : ℝ × ℝ) : sphere (0 : E4) 1 :=
  ⟨C.sweepFun i q, mem_sphere_zero_iff_norm.2 (C.norm_sweepFun i q)⟩

theorem contMDiff_sweep (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (C.sweep i) :=
  ContMDiff.codRestrict_sphere (C.contDiff_sweepFun i).contMDiff _

theorem coe_sweep_zero (i : Fin n) (t : ℝ) : (C.sweep i (t, 0) : E4) = C.point i t := by
  simp [sweep, sweepFun]

theorem hasFDerivAt_point (i : Fin n) (t : ℝ) :
    HasDerivAt (C.point i) (C.velocity i t) t := by
  have ha : HasDerivAt (fun s => C.sense i * s) (C.sense i) t := by
    simpa using (hasDerivAt_id t).const_mul (C.sense i)
  have h := ((hasDerivAt_const t (C.height i • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).fun_add
    ((ha.cos.const_mul (C.radius i)).smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)))).fun_add
    ((ha.sin.const_mul (C.radius i)).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · ext j
    fin_cases j <;> simp [velocity] <;> ring
  · ext j
    fin_cases j <;> simp [point]

/-- The `i`-th circle in the sphere. -/
def curve (i : Fin n) (t : ℝ) : sphere (0 : E4) 1 := C.sweep i (t, 0)

theorem contMDiff_curve (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (C.curve i) :=
  (C.contMDiff_sweep i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))

/-- The velocity of a circle, in `ℝ⁴`. -/
theorem mfderiv_coe_curve (i : Fin n) (t : ℝ) :
    mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (C.curve i t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C.curve i) t (1 : ℝ)) = C.velocity i t := by
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (C.curve i t) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  have h := mfderiv_comp t hc ((C.contMDiff_curve i).mdifferentiable (by simp) t)
  have e : ((↑) : sphere (0 : E4) 1 → E4) ∘ C.curve i = C.point i :=
    funext fun s => C.coe_sweep_zero i s
  rw [e, mfderiv_eq_fderiv, (C.hasFDerivAt_point i t).hasFDerivAt.fderiv] at h
  refine ((congrArg (fun φ => φ (1 : ℝ)) h).symm).trans ?_
  exact one_smul ℝ (C.velocity i t)

/-- The framing vector of a circle. -/
def fieldVector (i : Fin n) (t : ℝ) : TangentBundle (𝓡 3) (sphere (0 : E4) 1) :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (C.sweep i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩

theorem proj_fieldVector (i : Fin n) (t : ℝ) : (C.fieldVector i t).proj = C.curve i t := rfl

theorem contMDiff_fieldVector (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (C.fieldVector i) := by
  refine ((C.contMDiff_sweep i).contMDiff_tangentMap (m := ∞) (by simp)).comp fun t => ?_
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)).contMDiffAt, ?_⟩
  exact contMDiffAt_const (c := ((0 : ℝ), (1 : ℝ))) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp)

/-- The framing vectors are `c e₃`. -/
theorem tangentMap_coe_fieldVector (i : Fin n) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (C.fieldVector i t) =
      ⟨C.point i t, C.field i • EuclideanSpace.single 3 1⟩ := by
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (C.sweep i (t, 0)) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  rw [fieldVector, ← tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ))
    (⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc
    ((C.contMDiff_sweep i).mdifferentiable (by simp) _)]
  refine Bundle.TotalSpace.ext (C.coe_sweep_zero i t) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) (C.sweepFun i) (t, 0) ((0 : ℝ), (1 : ℝ)) = _
  rw [mfderiv_eq_fderiv]
  have hline : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    hasDerivAt_iff_hasFDerivAt.2 ((((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))).congr_fderiv (by ext <;> simp))
  refine ((((C.contDiff_sweepFun i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    hline).unique ?_)
  have h1 : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + (s * C.field i) ^ 2))⁻¹) 0 0 := by
    have h : HasDerivAt (fun s : ℝ => 1 + (s * C.field i) ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (C.field i)).pow 2).const_add (1 : ℝ)
    refine ((h.sqrt (by norm_num)).fun_inv (by norm_num)).congr_deriv ?_
    simp
  have h2 : HasDerivAt
      (fun s : ℝ => C.point i t + (s * C.field i) • EuclideanSpace.single 3 (1 : ℝ))
      (C.field i • EuclideanSpace.single 3 (1 : ℝ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (C.field i)).smul_const
      (EuclideanSpace.single 3 (1 : ℝ))).const_add (C.point i t)
  refine ((h1.fun_smul h2).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · simp
    rfl
  · intro s
    simp [sweepFun]

theorem point_periodic (i : Fin n) : Function.Periodic (C.point i) (2 * Real.pi) := fun t => by
  rcases C.sense_eq' i with h | h
  · simp [point, h, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [point, h, neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_add_two_pi,
      Real.sin_add_two_pi]

theorem point_eq_point {i j : Fin n} {s t : ℝ} (h : C.point i s = C.point j t) :
    i = j ∧ ∃ m : ℤ, s = t + (m : ℝ) * (2 * Real.pi) := by
  have h0 := congrArg (fun p : E4 => p 0) h
  have h1 := congrArg (fun p : E4 => p 1) h
  have h2 := congrArg (fun p : E4 => p 2) h
  simp [point] at h0 h1 h2
  obtain rfl := C.height_injective' h0
  have hc := (mul_left_cancel₀ (C.radius_pos' i).ne' h1)
  have hs := (mul_left_cancel₀ (C.radius_pos' i).ne' h2)
  have hang : ((C.sense i * s : ℝ) : Real.Angle) = (C.sense i * t : ℝ) :=
    Real.Angle.cos_sin_inj hc hs
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  refine ⟨rfl, ?_⟩
  rcases C.sense_eq' i with e | e <;> rw [e] at hm
  · exact ⟨m, by linarith⟩
  · exact ⟨-m, by push_cast; linarith⟩

/-- The circles as a parametrised link. -/
def curves : Knot.Link (𝓡 3) (sphere (0 : E4) 1) n where
  isManifold := inferInstance
  t2Space := inferInstance
  toFun := C.curve
  contMDiff' := C.contMDiff_curve
  periodic' i t := Subtype.ext ((C.coe_sweep_zero i _).trans
    ((C.point_periodic i t).trans (C.coe_sweep_zero i t).symm))
  mfderiv_ne_zero' i t h := by
    have h' := C.mfderiv_coe_curve i t
    erw [h, map_zero] at h'
    have h'' : (0 : E4) = C.velocity i t := h'
    have h1 := congrArg (fun p : E4 => p 1) h''
    have h2 := congrArg (fun p : E4 => p 2) h''
    simp [velocity, C.sense_ne i, (C.radius_pos' i).ne'] at h1 h2
    nlinarith [Real.cos_sq_add_sin_sq (C.sense i * t)]
  injective' i j s t h := by
    obtain ⟨hij, m, hm⟩ := C.point_eq_point (s := s) (t := t)
      ((C.coe_sweep_zero i s).symm.trans ((congrArg Subtype.val h).trans (C.coe_sweep_zero j t)))
    exact ⟨hij, m, by linarith⟩

/-- **The link of the circles**, each run in its sense and framed by `c e₃`. -/
def link : SphereLink where
  tangents := {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
    v = ⟨C.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C.curve i) t (1 : ℝ)⟩}
  framing := {v | ∃ i t, v = C.fieldVector i t}
  exists_parametrization' := by
    have hinj : Function.Injective (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4)) := by
      rintro ⟨p, v⟩ ⟨q, w⟩ e
      obtain rfl : p = q := Subtype.ext (congrArg Bundle.TotalSpace.proj e)
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (injective_mvfderiv_subtypeVal_sphere p
        (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp e).2)))
    refine ⟨n, C.curves, C.fieldVector, C.contMDiff_fieldVector, fun i t => hinj ?_,
      fun _ _ => rfl, fun i t c e => ?_, rfl, rfl⟩
    · rw [C.tangentMap_coe_fieldVector, C.tangentMap_coe_fieldVector, C.point_periodic i t]
    · have h : C.field i • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) = c • C.velocity i t := by
        have h' := congrArg (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4)) e
        rw [C.tangentMap_coe_fieldVector] at h'
        refine (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp h').2).trans ?_
        show mfderiv (𝓡 3) (𝓡 4) _ (C.curve i t) (c • _) = _
        exact (map_smul _ c _).trans (congrArg (c • ·) (C.mfderiv_coe_curve i t))
      have h3 := congrArg (fun p : E4 => p 3) h
      simp [velocity, C.field_ne' i] at h3

/-- The points of the link: those of the sphere at one of the heights in `x₃ = 0`. -/
theorem carrier_link : ((↑) : sphere (0 : E4) 1 → E4) '' C.link.carrier =
    {x | ∃ i t, x = C.point i t} := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, t, C.coe_sweep_zero i t⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨C.curve i t, ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩, C.coe_sweep_zero i t⟩

/-- A point of `ℝ⁴` at a height of a circle, in `x₃ = 0` and at its radius from the axis, is on
that circle. -/
theorem exists_point_eq (i : Fin n) {x : E4} (h0 : x 0 = C.height i) (h3 : x 3 = 0)
    (hr : x 1 ^ 2 + x 2 ^ 2 = C.radius i ^ 2) : ∃ t, x = C.point i t := by
  set z : ℂ := ⟨x 1, x 2⟩ with hz
  have hn : ‖z‖ = C.radius i := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hr, Real.sqrt_sq (C.radius_pos' i).le]
  have hz0 : z ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact (C.radius_pos' i).ne hn
  refine ⟨C.sense i * z.arg, ?_⟩
  have hs : C.sense i * (C.sense i * z.arg) = z.arg := by
    rcases C.sense_eq' i with h | h <;> simp [h]
  have hc1 := Complex.cos_arg hz0
  have hs1 := Complex.sin_arg z
  rw [hn] at hc1 hs1
  ext j
  fin_cases j <;> simp only [point, hs, hc1, hs1] <;>
    simp [h0, h3, hz, mul_div_cancel₀ _ (C.radius_pos' i).ne']

end AxisCircles

end Lasagna

end
