/-
The circle triangulated by the boundary of a triangle: angles and primitives over arcs.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Lemmas.Triangulation.TriangulatedCircle
import Canon.Lemmas.Gauge.CovariantZeroForm
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Angles on the triangulated circle

The circle `ℝ / ℤ` (`Manifold.FlatTorus 1`) is triangulated by the boundary of a triangle, with
the vertices `0`, `1`, `2` at the angles `0`, `1 / 3`, `2 / 3`.  Over the open star of each face
the angle is a smooth function, once the circle is cut open at a point outside the open star;
the angles chosen for a face and for a larger face agree, except over the edge `{0, 2}`, where
the angle of the vertex `0` is one full turn behind.  The functions whose covariant derivative
for the trivial connection is the form `X dt` are, on an arc, the angle times `X` up to a
constant.

* `Gauge.circleLift c q`: the angle in `[c, c + 1)` of the point `q`.
* `Gauge.circleForm X`: the one-form `X dt`.
* `Gauge.circleTriangulation`: the triangulation of the circle by the boundary of a triangle.
* `Gauge.circleStar s`: the open star of a set of vertices of this triangulation.
* `Gauge.circleCut s`: the angle at which the circle is cut open over the open star of `s`.

This file does not use the definition of the Reidemeister torsion.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Manifold

/-- A function on the flat torus whose pull-back to `ℝᵈ` is differentiable at `z` is
differentiable at the image of `z`, with the same derivative. -/
theorem mdifferentiableAt_flatTorus_of_comp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : FlatTorus d → F} {z : EuclideanSpace ℝ (Fin d)}
    (h : DifferentiableAt ℝ (f ∘ FlatTorus.proj) z) :
    MDifferentiableAt (𝓡 d) 𝓘(ℝ, F) f (FlatTorus.proj z) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        mfderiv (𝓡 d) 𝓘(ℝ, F) f (FlatTorus.proj z) v = fderiv ℝ (f ∘ FlatTorus.proj) z v := by
  have hf := FlatTorus.isLocalDiffeomorph_proj (d := d) ∞ z
  have h0 : hf.localInverse (FlatTorus.proj z) = z :=
    hf.localInverse_left_inv hf.localInverse_mem_target
  have h1 : MDifferentiableAt (𝓡 d) 𝓘(ℝ, F) ((f ∘ FlatTorus.proj) ∘ hf.localInverse)
      (FlatTorus.proj z) := by
    refine MDifferentiableAt.comp _ ?_ (hf.localInverse_mdifferentiableAt (by simp))
    rw [h0]
    exact h.mdifferentiableAt
  have h2 : MDifferentiableAt (𝓡 d) 𝓘(ℝ, F) f (FlatTorus.proj z) := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hf.localInverse_eventuallyEq_right] with y hy
    have hy' : FlatTorus.proj (hf.localInverse y) = y := hy
    show f y = f (FlatTorus.proj (hf.localInverse y))
    rw [hy']
  refine ⟨h2, fun v => ?_⟩
  have h3 : mfderiv (𝓡 d) 𝓘(ℝ, F) (f ∘ FlatTorus.proj) z =
      (mfderiv (𝓡 d) 𝓘(ℝ, F) f (FlatTorus.proj z)).comp
        (mfderiv (𝓡 d) (𝓡 d) FlatTorus.proj z) :=
    mfderiv_comp z h2 ((FlatTorus.contMDiff_proj ∞ z).mdifferentiableAt (by simp))
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h3
  exact (congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] F => T v) h3).symm

/-- The angle in `[c, c + 1)` of a point of the circle `ℝ / ℤ`. -/
noncomputable def circleLift (c : ℝ) (q : FlatTorus 1) : ℝ :=
  c + Int.fract (FlatTorus.lift q 0 - c)

/-- A point of the circle is the point whose angle is its angle in `[c, c + 1)`. -/
theorem angle_circleLift (c : ℝ) (q : FlatTorus 1) : FlatTorus.angle (circleLift c q) = q := by
  have h : circleLift c q = FlatTorus.lift q 0 + ((-⌊FlatTorus.lift q 0 - c⌋ : ℤ) : ℝ) := by
    unfold circleLift Int.fract
    push_cast
    ring
  rw [h, FlatTorus.angle_add_intCast, FlatTorus.angle_eq_proj_lift]

/-- The angle in `[c, c + 1)` of the point of angle `t` is `c` plus the fractional part of
`t - c`. -/
theorem circleLift_angle (c t : ℝ) : circleLift c (FlatTorus.angle t) = c + Int.fract (t - c) := by
  obtain ⟨n, hn⟩ := FlatTorus.angle_eq_angle_iff.1
    (FlatTorus.angle_eq_proj_lift (FlatTorus.angle t))
  unfold circleLift
  have h : FlatTorus.lift (FlatTorus.angle t) 0 - c = t - c - n := by
    rw [← hn]
    ring
  rw [h, Int.fract_sub_intCast]

/-- Off the point of angle `c`, the angle in `[c, c + 1)` lies in the open interval. -/
theorem circleLift_mem_Ioo {c : ℝ} {q : FlatTorus 1} (hq : q ≠ FlatTorus.angle c) :
    circleLift c q ∈ Set.Ioo c (c + 1) := by
  have h0 := Int.fract_nonneg (FlatTorus.lift q 0 - c)
  have h1 := Int.fract_lt_one (FlatTorus.lift q 0 - c)
  refine ⟨lt_of_le_of_ne (by unfold circleLift; linarith) fun h => hq ?_,
    by unfold circleLift; linarith⟩
  rw [← angle_circleLift c q, ← h]

/-- Near a vector `z` of the line whose coordinate lies in `(c, c + 1)`, the angle in
`[c, c + 1)` of the image of a vector `x` is the coordinate of `x`: the angle is a smooth local
inverse of the covering projection. -/
theorem eventually_circleLift_proj {c : ℝ} {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z 0 ∈ Set.Ioo c (c + 1)) :
    ∀ᶠ x in nhds z, circleLift c (FlatTorus.proj x) = x 0 := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)] with x hx
  have hx' : x 0 ∈ Set.Ioo c (c + 1) := hx
  rw [← FlatTorus.angle_apply_zero, circleLift_angle,
    Int.fract_eq_self.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩]
  ring

/-- The angle in `[c, c + 1)` of the point of angle `θ` is the number of `[c, c + 1)` that
differs from `θ` by an integer. -/
theorem circleLift_angle_eq {c θ τ : ℝ} (h1 : c ≤ τ) (h2 : τ < c + 1) (n : ℤ)
    (hn : θ - τ = n) : circleLift c (FlatTorus.angle θ) = τ := by
  rw [circleLift_angle]
  have h : Int.fract (θ - c) = τ - c := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, n, by linarith⟩
  rw [h]
  ring


variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Near a vector `z₀` of the line whose image is not the point of angle `c`, the angle in
`[c, c + 1)` of the image of a vector `x` is the coordinate of `x`, up to an integer. -/
theorem eventually_circleLift_proj_sub {c : ℝ} {z₀ : EuclideanSpace ℝ (Fin 1)}
    (h : FlatTorus.proj z₀ ≠ FlatTorus.angle c) :
    ∀ᶠ x in 𝓝 z₀, circleLift c (FlatTorus.proj x) = x 0 - ⌊z₀ 0 - c⌋ := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hfr : Int.fract (z₀ 0 - c) ≠ 0 := by
    intro h0
    apply h
    rw [← FlatTorus.angle_apply_zero, FlatTorus.angle_eq_angle_iff]
    refine ⟨-⌊z₀ 0 - c⌋, ?_⟩
    have := Int.self_sub_floor (z₀ 0 - c)
    rw [h0] at this
    push_cast
    linarith
  have h0 := lt_of_le_of_ne (Int.fract_nonneg (z₀ 0 - c)) (Ne.symm hfr)
  have h1 := Int.fract_lt_one (z₀ 0 - c)
  have hmem : z₀ 0 ∈ Set.Ioo (c + ⌊z₀ 0 - c⌋) (c + ⌊z₀ 0 - c⌋ + 1) := by
    have := Int.self_sub_floor (z₀ 0 - c)
    constructor <;> linarith
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem)] with x hx
  have hx' : x 0 ∈ Set.Ioo (c + ⌊z₀ 0 - c⌋) (c + ⌊z₀ 0 - c⌋ + 1) := hx
  rw [← FlatTorus.angle_apply_zero, circleLift_angle]
  have hfl : Int.fract (x 0 - c) = x 0 - c - ⌊z₀ 0 - c⌋ := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2], ⌊z₀ 0 - c⌋, by ring⟩
  rw [hfl]
  ring

/-- The function `q ↦ t • X + C` on the circle, where `t` is the angle of `q` in `[c, c + 1)`:
off the point of angle `c` it is differentiable with derivative `X dt`. -/
theorem mdifferentiableAt_circleLift_smul (c : ℝ) (X C : 𝔸) {q : FlatTorus 1}
    (hq : q ≠ FlatTorus.angle c) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, 𝔸) (fun p => circleLift c p • X + C) q ∧
      ∀ v : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡 1) 𝓘(ℝ, 𝔸) (fun p => circleLift c p • X + C) q v = v 0 • X := by
  have hzq : FlatTorus.proj (FlatTorus.lift q) = q := FlatTorus.proj_lift q
  set z := FlatTorus.lift q with hz
  have hev : ((fun p => circleLift c p • X + C) ∘ FlatTorus.proj) =ᶠ[𝓝 z]
      fun x => (x 0 - ⌊z 0 - c⌋) • X + C := by
    filter_upwards [eventually_circleLift_proj_sub (hzq ▸ hq)] with x hx
    show circleLift c (FlatTorus.proj x) • X + C = _
    rw [hx]
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => (x 0 - ⌊z 0 - c⌋) • X + C)
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight X) z := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => x 0 - (⌊z 0 - c⌋ : ℝ))
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) z :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).sub_const _
    exact (h1.smul_const X).add_const C
  have hd := hlin.congr_of_eventuallyEq hev
  obtain ⟨hmd, hmf⟩ := mdifferentiableAt_flatTorus_of_comp hd.differentiableAt
  rw [hzq] at hmd hmf
  refine ⟨hmd, fun v => ?_⟩
  rw [hmf v, hd.fderiv]
  rfl

/-- The form of degree zero given by the function `q ↦ t • X + C` on the circle, where `t` is
the angle of `q` in `[c, c + 1)`, is smooth off the point of angle `c`, read in the charts. -/
theorem contDiffWithinAt_formInChart_circleLift_smul (c : ℝ) (X C : 𝔸) {q : FlatTorus 1}
    (hq : q ≠ FlatTorus.angle c) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 1) q (fun p : FlatTorus 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) p) (Fin 0)
        (circleLift c p • X + C))) (Set.range (𝓡 1)) (extChartAt (𝓡 1) q q) := by
  rw [Manifold.formInChart_constOfIsEmpty]
  set z := extChartAt (𝓡 1) q q with hz
  have hzq : FlatTorus.proj z = q := FlatTorus.proj_extChartAt q (mem_extChartAt_source q)
  have hev : (fun w : EuclideanSpace ℝ (Fin 1) =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0)
        (circleLift c ((extChartAt (𝓡 1) q).symm w) • X + C)) =ᶠ[𝓝 z]
      fun x => ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 1)) 𝔸 (Fin 0)
        ((x 0 - ⌊z 0 - c⌋) • X + C) := by
    filter_upwards [eventually_circleLift_proj_sub (hzq ▸ hq)] with x hx
    rw [FlatTorus.extChartAt_symm_apply, hx]
    rfl
  have hsm : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) =>
      ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 1)) 𝔸 (Fin 0)
        ((x 0 - ⌊z 0 - c⌋) • X + C) := by
    refine (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 1)) 𝔸
      (Fin 0)).contDiff.comp ?_
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) => x 0 - (⌊z 0 - c⌋ : ℝ) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).sub
        contDiff_const
    exact (h1.smul contDiff_const).add contDiff_const
  exact (hsm.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The one-form `X dt` on the circle `ℝ / ℤ`, for an element `X` of the algebra: its value on a
tangent vector `v` is `v • X`. -/
noncomputable def circleForm (X : 𝔸) :
    (q : FlatTorus 1) → TangentSpace (𝓡 1) q [⋀^Fin 1]→L[ℝ] 𝔸 := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 1)) 𝔸 (0 : Fin 1)
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight X)

/-- The value of the form `X dt` on a tangent vector `v` is `v • X`. -/
theorem circleForm_apply (X : 𝔸) (q : FlatTorus 1) (v : EuclideanSpace ℝ (Fin 1)) :
    circleForm X q ![v] = v 0 • X := by
  change ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 1)) 𝔸 (0 : Fin 1)
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight X) ![v] = _
  simp

/-- The form `X dt` is smooth. -/
theorem isSmoothForm_circleForm (X : 𝔸) : IsSmoothForm (𝓡 1) (circleForm X) :=
  (FlatTorus.isSmoothForm_iff _).mpr contDiff_const

/-- The form `X dt` is closed for every connection: the circle has no forms of degree two. -/
theorem covariantExtDeriv_circleForm (A : Connection (𝓡 1) (FlatTorus 1) G) (X : 𝔸) :
    A.covariantExtDeriv (circleForm X) = 0 :=
  Manifold.eq_zero_of_finrank_lt (by simp) _

/-- For the trivial connection, the covariant derivative of the function `q ↦ t • X + C`, where
`t` is the angle of `q` in `[c, c + 1)`, is the form `X dt`, off the point of angle `c`. -/
theorem covariantExtDeriv_circleLift_smul (c : ℝ) (X C : 𝔸) {q : FlatTorus 1}
    (hq : q ≠ FlatTorus.angle c) :
    (Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDeriv (fun p : FlatTorus 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) p) (Fin 0)
        (circleLift c p • X + C)) q = circleForm X q := by
  ext v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  obtain ⟨hmd, hmf⟩ := mdifferentiableAt_circleLift_smul c X C hq
  rw [hv, Connection.covariantExtDeriv_constOfIsEmpty_apply _ _ q hmd]
  refine Eq.trans ?_ (circleForm_apply X q (v 0)).symm
  have h0 : (Connection.trivial (𝓡 1) (FlatTorus 1) G).toFun q ![v 0] = 0 := rfl
  rw [h0, zero_mul, mul_zero, sub_zero, add_zero]
  exact hmf (v 0)

/-- **Primitives of `X dt` on an arc.**  Let `f` be a function on the circle, smooth on an open
connected set `U` that does not contain the point of angle `c`, with values in the Lie algebra,
whose covariant derivative for the trivial connection is the form `X dt` on `U`.  Then on `U`
it is the function `t • X + C`, where `t` is the angle in `[c, c + 1)`, for a constant `C` of
the Lie algebra. -/
theorem exists_eq_circleLift_smul_add_of_function {f : FlatTorus 1 → 𝔸} {U : Set (FlatTorus 1)}
    (hU : IsOpen U) (hc : IsPreconnected U) {c : ℝ} (hcut : ∀ x ∈ U, x ≠ FlatTorus.angle c)
    {X : 𝔸} (hX : X ∈ Submodule.span ℝ (lieAlgebra G))
    (hf : ∀ x ∈ U,
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 1) x (fun p : FlatTorus 1 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) p) (Fin 0) (f p)))
        (Set.range (𝓡 1)) (extChartAt (𝓡 1) x x) ∧
      f x ∈ Submodule.span ℝ (lieAlgebra G) ∧
      (Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDeriv (fun p : FlatTorus 1 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) p) (Fin 0) (f p)) x =
          circleForm X x) :
    ∃ C ∈ Submodule.span ℝ (lieAlgebra G), ∀ x ∈ U, f x = circleLift c x • X + C := by
  -- `f` is differentiable on `U`, with derivative `X dt`
  have hmd : ∀ x ∈ U, MDifferentiableAt (𝓡 1) 𝓘(ℝ, 𝔸) f x ∧
      ∀ v : EuclideanSpace ℝ (Fin 1), mfderiv (𝓡 1) 𝓘(ℝ, 𝔸) f x v = v 0 • X := by
    intro x hx
    obtain ⟨h1, -, h3⟩ := hf x hx
    have hz : FlatTorus.proj (extChartAt (𝓡 1) x x) = x :=
      FlatTorus.proj_extChartAt x (mem_extChartAt_source x)
    rw [Manifold.formInChart_constOfIsEmpty] at h1
    have h1' : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) =>
        ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 1)) 𝔸 (Fin 0)
          (f (FlatTorus.proj z))) (extChartAt (𝓡 1) x x) := by
      have h := h1.contDiffAt (by simp)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      show _ = ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0)
        (f ((extChartAt (𝓡 1) x).symm z))
      rw [FlatTorus.extChartAt_symm_apply]
      rfl
    have h2 : ContDiffAt ℝ ∞ (f ∘ FlatTorus.proj) (extChartAt (𝓡 1) x x) := by
      have h := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 1)) 𝔸
        (Fin 0)).symm.contDiff.contDiffAt.comp (extChartAt (𝓡 1) x x) h1'
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp
    obtain ⟨hmd, hmf⟩ := mdifferentiableAt_flatTorus_of_comp (h2.differentiableAt (by simp))
    rw [hz] at hmd hmf
    refine ⟨hmd, fun v => ?_⟩
    have h4 := (Connection.trivial (𝓡 1) (FlatTorus 1) G).covariantExtDeriv_constOfIsEmpty_apply
      f x hmd v
    rw [h3] at h4
    have h0 : (Connection.trivial (𝓡 1) (FlatTorus 1) G).toFun x ![v] = 0 := rfl
    rw [h0, zero_mul, mul_zero, sub_zero, add_zero] at h4
    exact h4.symm.trans (circleForm_apply X x v)
  -- the difference with `t • X` has vanishing derivative on `U`
  have hl : ∀ x ∈ U, MDifferentiableAt (𝓡 1) 𝓘(ℝ, 𝔸) (fun p => circleLift c p • X) x ∧
      ∀ v : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡 1) 𝓘(ℝ, 𝔸) (fun p => circleLift c p • X) x v = v 0 • X := by
    intro x hx
    have hl := mdifferentiableAt_circleLift_smul c X 0 (hcut x hx)
    have hfun0 : (fun p : FlatTorus 1 => circleLift c p • X + 0) = fun p => circleLift c p • X := by
      funext p
      rw [add_zero]
    rw [hfun0] at hl
    exact hl
  have hfun : (fun x => f x - circleLift c x • X) = f - fun p => circleLift c p • X := rfl
  have hd : ∀ x ∈ U, MDifferentiableAt (𝓡 1) 𝓘(ℝ, 𝔸) (fun x => f x - circleLift c x • X) x :=
    fun x hx => (hmd x hx).1.sub (hl x hx).1
  have hzero : ∀ x ∈ U, mfderiv (𝓡 1) 𝓘(ℝ, 𝔸) (fun x => f x - circleLift c x • X) x = 0 := by
    intro x hx
    ext v
    have hsub := congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] 𝔸 => L v)
      (mfderiv_sub (hmd x hx).1 (hl x hx).1)
    rw [hfun]
    refine hsub.trans ?_
    exact (congrArg₂ (fun a b : 𝔸 => a - b) ((hmd x hx).2 v) ((hl x hx).2 v)).trans (sub_self _)
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, Submodule.zero_mem _, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · refine ⟨f x₀ - circleLift c x₀ • X,
      Submodule.sub_mem _ (hf x₀ hx₀).2.1 (Submodule.smul_mem _ _ hX), fun x hx => ?_⟩
    have h := Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected hU hc hd hzero hx hx₀
    rw [← h]
    abel

/-- The alternating sum over the faces of an edge `{a, b}`, `a < b`, of the triangle: the value
at `{b}` minus the value at `{a}`. -/
theorem sum_erase_pair {α : Type*} [AddCommGroup α] [Module ℝ α] (θ : Finset (Fin 3) → α)
    {a b : Fin 3} (hab : a < b) :
    ∑ v ∈ ({a, b} : Finset (Fin 3)),
      (-1 : ℝ) ^ (({a, b} : Finset (Fin 3)).filter (· < v)).card •
        θ (({a, b} : Finset (Fin 3)).erase v) = θ {b} - θ {a} := by
  have key : ∀ a b : Fin 3, a < b →
      (({a, b} : Finset (Fin 3)).filter (· < a)).card = 0 ∧
      (({a, b} : Finset (Fin 3)).filter (· < b)).card = 1 ∧
      ({a, b} : Finset (Fin 3)).erase a = {b} ∧ ({a, b} : Finset (Fin 3)).erase b = {a} := by
    decide
  obtain ⟨h1, h2, h3, h4⟩ := key a b hab
  rw [Finset.sum_pair hab.ne, h1, h2, h3, h4, pow_zero, pow_one, one_smul, neg_one_smul]
  abel

open AbstractSimplicialComplex

/-- The angle of a point of the boundary of a triangle, from its barycentric coordinates. -/
theorem hollowTriangleAngle_bounds {x : Fin 3 → ℝ} (hx : x ∈ hollowTriangle.stdRealization) :
    (x 0 ≠ 0 → x 1 ≠ 0 → hollowTriangleAngle x < 1 / 3) ∧
      (x 0 ≠ 0 → x 1 = 0 → 2 / 3 < hollowTriangleAngle x) ∧
      (x 1 ≠ 0 ∨ x 2 ≠ 0 → hollowTriangleAngle x < 1) ∧
      (x 0 ≠ 0 → x 2 ≠ 0 → x 1 = 0) := by
  have h0 := nonneg_of_mem_hollowTriangle hx 0
  have h1 := nonneg_of_mem_hollowTriangle hx 1
  have h2 := nonneg_of_mem_hollowTriangle hx 2
  have hsum := sum_eq_one_of_mem_hollowTriangle hx
  obtain ⟨j, hj⟩ := exists_eq_zero_of_mem_hollowTriangle hx
  unfold hollowTriangleAngle
  refine ⟨fun k0 k1 => ?_, fun k0 k1 => ?_, fun k => ?_, fun k0 k2 => ?_⟩
  · rw [if_neg k1]
    have hx2 : x 2 = 0 := by
      fin_cases j
      · exact absurd hj k0
      · exact absurd hj k1
      · exact hj
    have : 0 < x 0 := lt_of_le_of_ne h0 (Ne.symm k0)
    linarith
  · rw [if_pos k1]
    have : 0 < x 0 := lt_of_le_of_ne h0 (Ne.symm k0)
    linarith
  · split_ifs with h
    · have k2 : x 2 ≠ 0 := k.resolve_left (not_not.2 h)
      have : 0 < x 2 := lt_of_le_of_ne h2 (Ne.symm k2)
      linarith
    · linarith
  · fin_cases j
    · exact absurd hj k0
    · exact hj
    · exact absurd hj k2

/-- The circle `ℝ / ℤ` triangulated by the boundary of a triangle: the vertices `0`, `1`, `2`
have the angles `0`, `1 / 3`, `2 / 3`. -/
noncomputable abbrev circleTriangulation : TriangulationB (FlatTorus 1) :=
  TriangulationB.ofHomeomorph hollowTriangle hollowTriangleHomeomorph


/-- The open star of a set `s` of vertices of the triangulated circle: the points whose
barycentric coordinates at the vertices of `s` are all non-zero. -/
def circleStar (s : Finset (Fin 3)) : Set (FlatTorus 1) :=
  circleTriangulation.toHomeomorph '' {x | ∀ v ∈ s, x.1 v ≠ 0}

/-- The angle at which the circle is cut open over the open star of a face: `-1 / 2` for the
vertex `0`, and `0` for the other faces. -/
noncomputable def circleCut (s : Finset (Fin 3)) : ℝ :=
  if s = {0} then -1 / 2 else 0

/-- The open star of a face does not contain the point at which the circle is cut. -/
theorem ne_angle_circleCut_of_mem_circleStar {s : Finset (Fin 3)}
    (hsf : s.Nonempty ∧ s ≠ Finset.univ) {q : FlatTorus 1} (hq : q ∈ circleStar s) :
    q ≠ FlatTorus.angle (circleCut s) := by
  obtain ⟨x, hx, rfl⟩ := hq
  intro hq'
  have hq'' : FlatTorus.angle (hollowTriangleAngle x.1) = FlatTorus.angle (circleCut s) := hq'
  obtain ⟨n, hn⟩ := FlatTorus.angle_eq_angle_iff.1 hq''
  have hθ := hollowTriangleAngle_mem_Ioc x.2
  obtain ⟨b1, b2, b3, -⟩ := hollowTriangleAngle_bounds x.2
  unfold circleCut at hn
  split_ifs at hn with h0
  · subst h0
    have hx0 : x.1 0 ≠ 0 := hx 0 (Finset.mem_singleton_self 0)
    have hn1 : n = -1 := by
      have e1 : (n : ℝ) < 0 := by linarith [hθ.1]
      have e2 : (-2 : ℝ) < n := by linarith [hθ.2]
      have e1' : n < 0 := by exact_mod_cast e1
      have e2' : -2 < n := by exact_mod_cast e2
      omega
    rw [hn1] at hn
    push_cast at hn
    by_cases k1 : x.1 1 = 0
    · linarith [b2 hx0 k1]
    · linarith [b1 hx0 k1]
  · have hn1 : n = -1 := by
      have e1 : (n : ℝ) < 0 := by linarith [hθ.1]
      have e2 : (-2 : ℝ) < n := by linarith [hθ.2]
      have e1' : n < 0 := by exact_mod_cast e1
      have e2' : -2 < n := by exact_mod_cast e2
      omega
    rw [hn1] at hn
    push_cast at hn
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ s, v ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨w, hw⟩ := hsf.1
      exact h0 (Finset.eq_singleton_iff_unique_mem.2 ⟨hall w hw ▸ hw, hall⟩)
    have hv' : x.1 1 ≠ 0 ∨ x.1 2 ≠ 0 := by
      fin_cases v
      · exact absurd rfl hv0
      · exact Or.inl (hx 1 hv)
      · exact Or.inr (hx 2 hv)
    linarith [b3 hv']

/-- Over the open star of a face `s'` containing the face `s`, the angles used for `s` and for
`s'` agree, except for the vertex `0` and the edge `{0, 2}`, where they differ by a full turn. -/
theorem circleLift_circleCut_of_mem_circleStar {s s' : Finset (Fin 3)}
    (hsf : s.Nonempty ∧ s ≠ Finset.univ) (hsf' : s'.Nonempty ∧ s' ≠ Finset.univ) (hss' : s ⊆ s')
    {q : FlatTorus 1} (hq : q ∈ circleStar s') :
    circleLift (circleCut s) q =
      circleLift (circleCut s') q - if s = {0} ∧ s' = {0, 2} then 1 else 0 := by
  by_cases h0 : s = {0}
  · subst h0
    obtain ⟨x, hx, rfl⟩ := hq
    have hθ := hollowTriangleAngle_mem_Ioc x.2
    obtain ⟨b1, b2, b3, b4⟩ := hollowTriangleAngle_bounds x.2
    have hT : circleTriangulation.toHomeomorph x = FlatTorus.angle (hollowTriangleAngle x.1) :=
      rfl
    rcases (by decide : ∀ s' : Finset (Fin 3), s'.Nonempty ∧ s' ≠ Finset.univ → {0} ⊆ s' →
        s' = {0} ∨ s' = {0, 1} ∨ s' = {0, 2}) s' hsf' hss' with h | h | h
    · subst h
      rw [if_neg (by decide), sub_zero]
    · subst h
      have hx0 : x.1 0 ≠ 0 := hx 0 (by decide)
      have hx1 : x.1 1 ≠ 0 := hx 1 (by decide)
      have hc1 : circleCut {0} = -1 / 2 := if_pos rfl
      have hc2 : circleCut {0, 1} = 0 := if_neg (by decide)
      rw [if_neg (by decide), hT, hc1, hc2, sub_zero,
        circleLift_angle_eq (τ := hollowTriangleAngle x.1) (by linarith [hθ.1])
          (by linarith [b1 hx0 hx1]) 0 (by simp),
        circleLift_angle_eq (τ := hollowTriangleAngle x.1) (by linarith [hθ.1])
          (by linarith [b1 hx0 hx1]) 0 (by simp)]
    · subst h
      have hx0 : x.1 0 ≠ 0 := hx 0 (by decide)
      have hx2 : x.1 2 ≠ 0 := hx 2 (by decide)
      have hc1 : circleCut {0} = -1 / 2 := if_pos rfl
      have hc2 : circleCut {0, 2} = 0 := if_neg (by decide)
      have k1 := b4 hx0 hx2
      rw [if_pos ⟨rfl, rfl⟩, hT, hc1, hc2,
        circleLift_angle_eq (τ := hollowTriangleAngle x.1 - 1) (by linarith [b2 hx0 k1])
          (by linarith [hθ.2]) 1 (by simp),
        circleLift_angle_eq (τ := hollowTriangleAngle x.1) (by linarith [hθ.1])
          (by linarith [b3 (Or.inr hx2)]) 0 (by simp)]
  · have h0' : s' ≠ {0} := fun h => h0 ((hsf.1.subset_singleton_iff).1 (h ▸ hss'))
    have hc1 : circleCut s = 0 := if_neg h0
    have hc2 : circleCut s' = 0 := if_neg h0'
    rw [hc1, hc2, if_neg fun h => h0 h.1, sub_zero]


end Gauge
