/-
The closed chain of two rings in the 3-sphere, and a wedge along a disk spanned by one ring.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The chain of two rings and a wedge along a spanning disk

In the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `(z, w)`, the closed chain of two rings
is the great circle `w = 0` together with the curve `s ↦ (4/5 e^{is}, 3/5 e^{2is})`, which goes
twice around it: the two rings are clasped twice (the torus link of type `(2, 4)`).

The great circle bounds the disk `x ↦ (2x, 1 - |x|²) / (1 + |x|²)`, `|x| ≤ 1`, which the second
ring crosses at `x = ± 1/2`.  The map

  `c (x, t) = (e^{iπt(1 - |x|²)/3} · 2x, e^{iπt/2} · (1 - |x|²)) / (1 + |x|²)`

sweeps this disk through the quarter turn `0 ≤ arg w ≤ π/2` about the great circle, following the
second ring: `c (± 1/2, t)` runs along the second ring.  This file proves the properties of `c`
that make it a wedge along the disk; it contains lemmas only and uses no notion of twisting.
-/

open scoped Manifold ContDiff Topology
open Metric Set Real

noncomputable section

namespace Knot.ChainTwo

open Knot.OpenBook

/-- The two rings of the chain: the great circle `s ↦ (e^{is}, 0)` and the curve
`s ↦ (4/5 e^{is}, 3/5 e^{2is})`, which goes twice around it. -/
def curve (j : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if j = 0 then torusPoint 1 0 s 0 else torusPoint (4 / 5) (3 / 5) s (2 * s)

/-- The first ring in coordinates. -/
theorem curve_zero (s : ℝ) : curve 0 s = torusPoint 1 0 s 0 := rfl

/-- The second ring in coordinates. -/
theorem curve_one (s : ℝ) : curve 1 s = torusPoint (4 / 5) (3 / 5) s (2 * s) := rfl

/-- The rings are smooth curves. -/
theorem contDiff_curve (j : Fin 2) : ContDiff ℝ ∞ (curve j) := by
  fin_cases j
  · exact torusPoint.contDiff contDiff_const contDiff_const contDiff_id contDiff_const
  · exact torusPoint.contDiff contDiff_const contDiff_const contDiff_id (by fun_prop)

/-- The rings lie on the unit sphere. -/
theorem curve_mem_sphere (j : Fin 2) (s : ℝ) :
    curve j s ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  fin_cases j
  · exact torusPoint.mem_sphere _ _ (by norm_num)
  · exact torusPoint.mem_sphere _ _ (by norm_num)

/-- The rings have period `2π`. -/
theorem curve_periodic (j : Fin 2) : Function.Periodic (curve j) (2 * π) := by
  intro s
  fin_cases j
  · have h := torusPoint.add_int_mul_two_pi 1 0 s 0 1 0
    show torusPoint 1 0 (s + 2 * π) 0 = torusPoint 1 0 s 0
    simpa using h
  · have h := torusPoint.add_int_mul_two_pi (4 / 5) (3 / 5) s (2 * s) 1 2
    show torusPoint (4 / 5) (3 / 5) (s + 2 * π) (2 * (s + 2 * π)) =
      torusPoint (4 / 5) (3 / 5) s (2 * s)
    rw [← h]
    congr 1 <;> push_cast <;> ring

/-- The velocity of a ring vanishes nowhere. -/
theorem deriv_curve_ne_zero (j : Fin 2) (s : ℝ) : deriv (curve j) s ≠ 0 := by
  fin_cases j
  · exact torusPoint.deriv_ne_zero (hasDerivAt_id s) (hasDerivAt_const s 0)
      (Or.inl (by norm_num))
  · exact torusPoint.deriv_ne_zero (hasDerivAt_id s) ((hasDerivAt_id s).const_mul 2)
      (Or.inl (by norm_num))

/-- The velocity of the second ring: its last coordinate is `6/5 cos 2s`. -/
theorem deriv_curve_one_apply_three (s : ℝ) : deriv (curve 1) s 3 = 6 / 5 * cos (2 * s) := by
  have h : HasDerivAt (curve 1) (torusPoint (4 / 5 * 1) (3 / 5 * (2 * 1)) (s + π / 2)
      (2 * s + π / 2)) s :=
    torusPoint.hasDerivAt (hasDerivAt_id s) ((hasDerivAt_id s).const_mul 2)
  rw [h.deriv, torusPoint.apply_three, sin_add_pi_div_two]
  ring

/-- Two parameters on the rings have the same image only if the rings coincide and the parameters
differ by a multiple of `2π`. -/
theorem curve_injective {j j' : Fin 2} {s t : ℝ} (h : curve j s = curve j' t) :
    j = j' ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
  fin_cases j <;> fin_cases j'
  · refine ⟨rfl, ?_⟩
    have h' := (torusPoint.eq_iff (r₁ := 1) (r₂ := 0)).1 h
    exact h'.1.resolve_left one_ne_zero
  · exfalso
    have h2 := congrFun (congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y : Fin 4 → ℝ)) h) 2
    have h3 := congrFun (congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y : Fin 4 → ℝ)) h) 3
    simp only [curve, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true, one_ne_zero, if_false,
      torusPoint.apply_two, torusPoint.apply_three] at h2 h3
    nlinarith [sin_sq_add_cos_sq (2 * t)]
  · exfalso
    have h2 := congrFun (congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y : Fin 4 → ℝ)) h) 2
    have h3 := congrFun (congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y : Fin 4 → ℝ)) h) 3
    simp only [curve, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true, one_ne_zero, if_false,
      torusPoint.apply_two, torusPoint.apply_three] at h2 h3
    nlinarith [sin_sq_add_cos_sq (2 * s)]
  · refine ⟨rfl, ?_⟩
    have h' := (torusPoint.eq_iff (r₁ := 4 / 5) (r₂ := 3 / 5)).1 h
    exact h'.1.resolve_left (by norm_num)

/-- The closed chain of two rings, a link with two components in the 3-sphere: the great circle
`w = 0` and the curve `s ↦ (4/5 e^{is}, 3/5 e^{2is})`, which goes twice around it. -/
def chainTwo : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Link.ofSphereCurve curve contDiff_curve curve_mem_sphere curve_periodic deriv_curve_ne_zero
    fun _ _ _ _ h => curve_injective h

/-- The components of the chain, as curves in `ℝ⁴`. -/
theorem coe_chainTwo (j : Fin 2) (s : ℝ) :
    (chainTwo j s : EuclideanSpace ℝ (Fin 4)) = curve j s := rfl

/-- The wedge map. -/
def wedge (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  pt (Complex.exp (((π * p.2 * (1 - ‖p.1‖ ^ 2) / 3 : ℝ) : ℂ) * Complex.I) *
      (((2 / (1 + ‖p.1‖ ^ 2) : ℝ) : ℂ) * p.1))
    (Complex.exp (((π * p.2 / 2 : ℝ) : ℂ) * Complex.I) *
      (((1 - ‖p.1‖ ^ 2) / (1 + ‖p.1‖ ^ 2) : ℝ) : ℂ))

/-- The denominator `1 + |x|²` of the wedge map is positive. -/
theorem one_add_norm_sq_pos (x : ℂ) : 0 < 1 + ‖x‖ ^ 2 := by positivity

/-- The first complex coordinate of the wedge map at `(x, t)`:
`e^{iπt(1 - |x|²)/3} · 2x / (1 + |x|²)`. -/
theorem z₁_wedge (p : ℂ × ℝ) : z₁ (wedge p) =
    Complex.exp (((π * p.2 * (1 - ‖p.1‖ ^ 2) / 3 : ℝ) : ℂ) * Complex.I) *
      (((2 / (1 + ‖p.1‖ ^ 2) : ℝ) : ℂ) * p.1) := z₁_pt _ _

/-- The second complex coordinate of the wedge map at `(x, t)`:
`e^{iπt/2} · (1 - |x|²) / (1 + |x|²)`. -/
theorem z₂_wedge (p : ℂ × ℝ) : z₂ (wedge p) =
    Complex.exp (((π * p.2 / 2 : ℝ) : ℂ) * Complex.I) *
      (((1 - ‖p.1‖ ^ 2) / (1 + ‖p.1‖ ^ 2) : ℝ) : ℂ) := z₂_pt _ _

/-- The wedge map takes its values in the unit sphere of `ℝ⁴`. -/
theorem wedge_mem_sphere (p : ℂ × ℝ) : wedge p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hN := one_add_norm_sq_pos p.1
  refine pt_mem_sphere ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, one_mul,
    mul_pow, sq_abs, sq_abs]
  field_simp
  ring

/-- The wedge map is smooth on all of `ℂ × ℝ`. -/
theorem contDiff_wedge : ContDiff ℝ ∞ wedge := by
  have hN : ∀ p : ℂ × ℝ, 1 + ‖p.1‖ ^ 2 ≠ 0 := fun p => (one_add_norm_sq_pos p.1).ne'
  have hn : ContDiff ℝ ∞ fun p : ℂ × ℝ => ‖p.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
      Complex.exp (((π * p.2 * (1 - ‖p.1‖ ^ 2) / 3 : ℝ) : ℂ) * Complex.I) *
        (((2 / (1 + ‖p.1‖ ^ 2) : ℝ) : ℂ) * p.1) := by
    refine ContDiff.mul ?_ ?_
    · refine (Complex.contDiff_exp (𝕜 := ℝ)).comp ?_
      refine ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) contDiff_const
      exact ((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub hn)).div_const _
    · refine ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) contDiff_fst
      exact contDiff_const.div (contDiff_const.add hn) hN
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
      Complex.exp (((π * p.2 / 2 : ℝ) : ℂ) * Complex.I) *
        (((1 - ‖p.1‖ ^ 2) / (1 + ‖p.1‖ ^ 2) : ℝ) : ℂ) := by
    refine ContDiff.mul ?_ ?_
    · refine (Complex.contDiff_exp (𝕜 := ℝ)).comp ?_
      refine ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) contDiff_const
      exact (contDiff_const.mul contDiff_snd).div_const _
    · refine Complex.ofRealCLM.contDiff.comp ?_
      exact (contDiff_const.sub hn).div (contDiff_const.add hn) hN
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp h1
  · exact Complex.imCLM.contDiff.comp h1
  · exact Complex.reCLM.contDiff.comp h2
  · exact Complex.imCLM.contDiff.comp h2

/-- The argument of `e^{iα} r` for `r > 0` and `-π < α ≤ π` is `α`. -/
theorem arg_exp_mul_ofReal {α r : ℝ} (hα : α ∈ Ioc (-π) π) (hr : 0 < r) :
    Complex.arg (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) = α := by
  rw [Complex.arg_mul_real hr, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hα]

/-- The modulus of `e^{iα} r` for `r ≥ 0` is `r`. -/
theorem norm_exp_mul_ofReal (α : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]

/-- A left inverse of the wedge map on the part `-2 < t < 2` over the open disk: from a point
`(z, w)` it recovers `t` as `2 arg w / π` and `x` from `z` and `|w|`. -/
def unwedge (y : EuclideanSpace ℝ (Fin 4)) : ℂ × ℝ :=
  (Complex.exp (((-(4 * ‖z₂ y‖ * Complex.arg (z₂ y) / (3 * (1 + ‖z₂ y‖))) : ℝ) : ℂ) *
      Complex.I) * (((1 / (1 + ‖z₂ y‖) : ℝ) : ℂ) * z₁ y),
    2 / π * Complex.arg (z₂ y))

/-- The map `unwedge` inverts the wedge map over the open disk, for `-2 < t < 2`. -/
theorem unwedge_wedge {x : ℂ} {t : ℝ} (hx : ‖x‖ < 1) (ht : t ∈ Ioo (-2 : ℝ) 2) :
    unwedge (wedge (x, t)) = (x, t) := by
  have hN := one_add_norm_sq_pos x
  have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hq : 0 < (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := div_pos (by linarith) hN
  have hα : π * t / 2 ∈ Ioc (-π) π := by
    constructor <;> nlinarith [pi_pos, ht.1, ht.2]
  have hnorm : ‖z₂ (wedge (x, t))‖ = (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
    rw [z₂_wedge]; exact norm_exp_mul_ofReal _ hq.le
  have harg : Complex.arg (z₂ (wedge (x, t))) = π * t / 2 := by
    rw [z₂_wedge]; exact arg_exp_mul_ofReal hα hq
  unfold unwedge
  rw [hnorm, harg, z₁_wedge]
  refine Prod.ext ?_ ?_
  · have h1 : -(4 * ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) * (π * t / 2) /
        (3 * (1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)))) = -(π * t * (1 - ‖x‖ ^ 2) / 3) := by
      field_simp
      ring
    have h2 : 1 / (1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) * (2 / (1 + ‖x‖ ^ 2)) = 1 := by
      field_simp
      ring
    show Complex.exp (((-(4 * ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) * (π * t / 2) /
        (3 * (1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)))) : ℝ) : ℂ) * Complex.I) *
      (((1 / (1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) : ℝ) : ℂ) *
        (Complex.exp (((π * t * (1 - ‖x‖ ^ 2) / 3 : ℝ) : ℂ) * Complex.I) *
          (((2 / (1 + ‖x‖ ^ 2) : ℝ) : ℂ) * x))) = x
    rw [h1]
    calc Complex.exp (((-(π * t * (1 - ‖x‖ ^ 2) / 3) : ℝ) : ℂ) * Complex.I) *
        (((1 / (1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) : ℝ) : ℂ) *
          (Complex.exp (((π * t * (1 - ‖x‖ ^ 2) / 3 : ℝ) : ℂ) * Complex.I) *
            (((2 / (1 + ‖x‖ ^ 2) : ℝ) : ℂ) * x)))
        = (Complex.exp (((-(π * t * (1 - ‖x‖ ^ 2) / 3) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((π * t * (1 - ‖x‖ ^ 2) / 3 : ℝ) : ℂ) * Complex.I)) *
          (((1 / (1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) * (2 / (1 + ‖x‖ ^ 2)) : ℝ) : ℂ) * x) := by
          push_cast; ring
      _ = x := by
          rw [h2, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero,
            Complex.ofReal_one, one_mul, one_mul]
  · show 2 / π * (π * t / 2) = t
    field_simp

/-- The first complex coordinate is a smooth map. -/
theorem contDiff_z₁ : ContDiff ℝ ∞ z₁ := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => ((y i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id i)
  exact (h 0).add ((h 1).mul contDiff_const)

/-- The second complex coordinate is a smooth map. -/
theorem contDiff_z₂ : ContDiff ℝ ∞ z₂ := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => ((y i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id i)
  exact (h 2).add ((h 3).mul contDiff_const)

/-- Over the open disk and for `-2 < t < 2` the second coordinate of the wedge map avoids the
closed negative real axis. -/
theorem z₂_wedge_mem_slitPlane {x : ℂ} {t : ℝ} (hx : ‖x‖ < 1) (ht : t ∈ Ioo (-2 : ℝ) 2) :
    z₂ (wedge (x, t)) ∈ Complex.slitPlane := by
  have hN := one_add_norm_sq_pos x
  have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hq : 0 < (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := div_pos (by linarith) hN
  have hα : π * t / 2 ∈ Ioc (-π) π := by
    constructor <;> nlinarith [pi_pos, ht.1, ht.2]
  rw [Complex.mem_slitPlane_iff_arg, z₂_wedge]
  refine ⟨?_, ?_⟩
  · rw [arg_exp_mul_ofReal hα hq]
    intro h
    nlinarith [pi_pos, ht.2]
  · rw [← norm_ne_zero_iff, norm_exp_mul_ofReal _ hq.le]
    exact hq.ne'

/-- The map `unwedge` is smooth where the second coordinate avoids the closed negative real
axis. -/
theorem contDiffAt_unwedge {y : EuclideanSpace ℝ (Fin 4)} (hy : z₂ y ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ unwedge y := by
  have hne : z₂ y ≠ 0 := Complex.slitPlane_ne_zero hy
  have hnorm : ContDiffAt ℝ ∞ (fun y => ‖z₂ y‖) y :=
    (contDiffAt_norm ℝ hne).comp y contDiff_z₂.contDiffAt
  have harg : ContDiffAt ℝ ∞ (fun y => Complex.arg (z₂ y)) y :=
    (Manifold.contDiffAt_arg hy).comp y contDiff_z₂.contDiffAt
  have hden : 1 + ‖z₂ y‖ ≠ 0 := by positivity
  refine ContDiffAt.prodMk ?_ ?_
  · refine ContDiffAt.mul ?_ ?_
    · refine (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp y ?_
      refine ContDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y ?_) contDiffAt_const
      refine ContDiffAt.neg ?_
      refine ContDiffAt.div ((contDiffAt_const.mul hnorm).mul harg)
        (contDiffAt_const.mul (contDiffAt_const.add hnorm)) ?_
      positivity
    · refine ContDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y ?_)
        contDiff_z₁.contDiffAt
      exact contDiffAt_const.div (contDiffAt_const.add hnorm) hden
  · exact contDiffAt_const.mul harg

/-- The wedge map is injective on `(int D) × [0, 1]`. -/
theorem injOn_wedge : InjOn wedge (ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ h
  have h1 := unwedge_wedge (mem_ball_zero_iff.1 hx) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := unwedge_wedge (mem_ball_zero_iff.1 hx') ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  rw [← h1, ← h2, h]

/-- The wedge map is an immersion on `(int D) × [0, 1]`. -/
theorem injective_fderivWithin_wedge {p : ℂ × ℝ} (hp : p ∈ ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :
    Function.Injective (fderivWithin ℝ wedge (ball 0 1 ×ˢ Icc 0 1) p) := by
  obtain ⟨x, t⟩ := p
  obtain ⟨hx, ht⟩ := hp
  have hx' := mem_ball_zero_iff.1 hx
  have ht' : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hwd : DifferentiableAt ℝ wedge (x, t) := contDiff_wedge.differentiable (by simp) _
  have hud : DifferentiableAt ℝ unwedge (wedge (x, t)) :=
    (contDiffAt_unwedge (z₂_wedge_mem_slitPlane hx' ht')).differentiableAt (by simp)
  have hev : unwedge ∘ wedge =ᶠ[𝓝 (x, t)] id := by
    filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show (x, t) ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2 from ⟨hx, ht'⟩)] with q hq
    exact unwedge_wedge (mem_ball_zero_iff.1 hq.1) hq.2
  have hcomp : (fderiv ℝ unwedge (wedge (x, t))).comp (fderiv ℝ wedge (x, t)) =
      ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
    rw [← fderiv_comp (x, t) hud hwd, hev.fderiv_eq, fderiv_id]
  have huniq : UniqueDiffWithinAt ℝ (ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) (x, t) :=
    (isOpen_ball.uniqueDiffWithinAt hx).prod (uniqueDiffOn_Icc_zero_one t ht)
  rw [hwd.fderivWithin huniq]
  intro v w hvw
  have := congrArg (fderiv ℝ unwedge (wedge (x, t))) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp] at this
  exact this

/-- The wedge map, with values in the 3-sphere. -/
def wedgeS (p : ℂ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨wedge p, wedge_mem_sphere p⟩

/-- The wedge map is a homeomorphism of `(int D) × [0, 1]` onto its image. -/
theorem isEmbedding_wedgeS :
    Topology.IsEmbedding fun p : ↥(ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) => wedgeS p := by
  have hcont : Continuous fun p : ↥(ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) => wedgeS p :=
    (contDiff_wedge.continuous.comp continuous_subtype_val).subtype_mk _
  have hleft : ∀ p : ↥(ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1), unwedge (wedgeS p).1 = p := fun p =>
    unwedge_wedge (x := p.1.1) (t := p.1.2) (mem_ball_zero_iff.1 p.2.1)
      ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  refine ⟨Topology.isInducing_iff_nhds.2 fun p => le_antisymm hcont.continuousAt.le_comap ?_,
    fun p q h => Subtype.ext ?_⟩
  · have hslit : z₂ (wedgeS p : EuclideanSpace ℝ (Fin 4)) ∈ Complex.slitPlane :=
      z₂_wedge_mem_slitPlane (x := p.1.1) (t := p.1.2) (mem_ball_zero_iff.1 p.2.1)
        ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
    have hg : Filter.Tendsto (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => unwedge y.1)
        (𝓝 (wedgeS p)) (𝓝 (p : ℂ × ℝ)) := by
      have h := ((contDiffAt_unwedge hslit).continuousAt.comp
        (continuous_subtype_val.continuousAt (x := wedgeS p)))
      have h' := h.tendsto
      rwa [Function.comp_apply, hleft p] at h'
    calc Filter.comap (fun p : ↥(ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) => wedgeS p) (𝓝 (wedgeS p))
        ≤ Filter.comap (fun p : ↥(ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) => wedgeS p)
            (Filter.comap (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => unwedge y.1)
              (𝓝 (p : ℂ × ℝ))) :=
          Filter.comap_mono hg.le_comap
      _ = Filter.comap Subtype.val (𝓝 (p : ℂ × ℝ)) := by
          rw [Filter.comap_comap]
          congr 1
          funext q
          exact hleft q
      _ = 𝓝 p := nhds_subtype_eq_comap.symm
  · have := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => unwedge y.1) h
    simpa only [hleft] using this

/-- The disk `x ↦ c (x, 0)`: the inverse stereographic image `(2x, 1 - |x|²) / (1 + |x|²)`. -/
theorem wedge_zero (x : ℂ) : wedge (x, 0) =
    pt (((2 / (1 + ‖x‖ ^ 2) : ℝ) : ℂ) * x) (((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) : ℝ) : ℂ) := by
  simp [wedge]

/-- The last coordinate vanishes on the disk. -/
theorem wedge_zero_apply_three (x : ℂ) : wedge (x, 0) 3 = 0 := by
  rw [wedge_zero, ← z₂_im, z₂_pt, Complex.ofReal_im]

/-- The third coordinate of a point of the disk. -/
theorem wedge_zero_apply_two (x : ℂ) : wedge (x, 0) 2 = (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
  rw [wedge_zero, ← z₂_re, z₂_pt, Complex.ofReal_re]

/-- The disk is a smooth map. -/
theorem contDiff_disk : ContDiff ℝ ∞ fun x : ℂ => wedge (x, 0) :=
  contDiff_wedge.comp (contDiff_id.prodMk contDiff_const)

/-- A left inverse of the disk: the stereographic projection `(z, w) ↦ z / (1 + Re w)`. -/
def undisk (y : EuclideanSpace ℝ (Fin 4)) : ℂ := ((1 / (1 + y 2) : ℝ) : ℂ) * z₁ y

/-- The stereographic projection inverts the disk. -/
theorem undisk_wedge_zero (x : ℂ) : undisk (wedge (x, 0)) = x := by
  have hN := one_add_norm_sq_pos x
  unfold undisk
  rw [wedge_zero_apply_two, wedge_zero, z₁_pt, ← mul_assoc, ← Complex.ofReal_mul]
  have h : 1 / (1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) * (2 / (1 + ‖x‖ ^ 2)) = 1 := by
    field_simp
    ring
  rw [h, Complex.ofReal_one, one_mul]

/-- The disk is injective. -/
theorem injective_disk : Function.Injective fun x : ℂ => wedge (x, 0) := fun x x' h => by
  rw [← undisk_wedge_zero x, ← undisk_wedge_zero x']
  exact congrArg undisk h

/-- The stereographic projection is differentiable off the hyperplane `Re w = -1`. -/
theorem differentiableAt_undisk {y : EuclideanSpace ℝ (Fin 4)} (hy : 1 + y 2 ≠ 0) :
    DifferentiableAt ℝ undisk y := by
  have h2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y 2) y :=
    (contDiff_euclidean.1 contDiff_id (2 : Fin 4)).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => 1 / (1 + y 2)) y :=
    contDiffAt_const.div (contDiffAt_const.add h2) hy
  have h4 : ContDiffAt ℝ ∞ undisk y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y h3).mul contDiff_z₁.contDiffAt
  exact h4.differentiableAt (by simp)

/-- The disk is an immersion on the closed unit disk. -/
theorem injective_fderivWithin_disk {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (fderivWithin ℝ (fun x : ℂ => wedge (x, 0)) (closedBall 0 1) x) := by
  have hN := one_add_norm_sq_pos x
  have hwd : DifferentiableAt ℝ (fun x : ℂ => wedge (x, 0)) x :=
    contDiff_disk.differentiable (by simp) _
  have hud : DifferentiableAt ℝ undisk (wedge (x, 0)) := by
    refine differentiableAt_undisk ?_
    rw [wedge_zero_apply_two]
    have : 1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) = 2 / (1 + ‖x‖ ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  have hcomp : (fderiv ℝ undisk (wedge (x, 0))).comp (fderiv ℝ (fun x : ℂ => wedge (x, 0)) x) =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp x hud hwd]
    have : undisk ∘ (fun x : ℂ => wedge (x, 0)) = id := funext undisk_wedge_zero
    rw [this, fderiv_id]
  have huniq : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) x :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) x hx
  rw [hwd.fderivWithin huniq]
  intro v w hvw
  have := congrArg (fderiv ℝ undisk (wedge (x, 0))) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp] at this
  exact this

/-- Vectors tangent to the disk have vanishing last coordinate. -/
theorem fderivWithin_disk_apply_three {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) (v : ℂ) :
    fderivWithin ℝ (fun x : ℂ => wedge (x, 0)) (closedBall 0 1) x v 3 = 0 := by
  have hwd : DifferentiableAt ℝ (fun x : ℂ => wedge (x, 0)) x :=
    contDiff_disk.differentiable (by simp) _
  have huniq : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) x :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) x hx
  rw [hwd.fderivWithin huniq]
  have h1 : HasFDerivAt (fun x : ℂ => wedge (x, 0) 3)
      ((EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
        (fderiv ℝ (fun x : ℂ => wedge (x, 0)) x)) x :=
    (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
      hwd.hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℂ => wedge (x, 0) 3) (0 : ℂ →L[ℝ] ℝ) x := by
    have : (fun x : ℂ => wedge (x, 0) 3) = fun _ => (0 : ℝ) := funext wedge_zero_apply_three
    rw [this]
    exact hasFDerivAt_const 0 x
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- On the boundary circle the wedge map does not depend on `t`: `c (x, t) = (x, 0)`. -/
theorem wedge_of_norm_eq_one {x : ℂ} (hx : ‖x‖ = 1) (t : ℝ) : wedge (x, t) = pt x 0 := by
  simp [wedge, hx]
  norm_num

/-- The third coordinate of the wedge map. -/
theorem wedge_apply_two (x : ℂ) (t : ℝ) :
    wedge (x, t) 2 = (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) * cos (π * t / 2) := by
  rw [← z₂_re, z₂_wedge, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, mul_comm]

/-- The last coordinate of the wedge map. -/
theorem wedge_apply_three (x : ℂ) (t : ℝ) :
    wedge (x, t) 3 = (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) * sin (π * t / 2) := by
  rw [← z₂_im, z₂_wedge, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, mul_comm]

/-- The first component of `unwedge` lies in the open unit disk, for a point of the sphere off the
great circle `w = 0`. -/
theorem norm_unwedge_fst_sq {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) :
    ‖(unwedge y).1‖ ^ 2 = (1 - ‖z₂ y‖) / (1 + ‖z₂ y‖) := by
  have hq1 : (0 : ℝ) < 1 + ‖z₂ y‖ := by positivity
  have hsum : ‖z₁ y‖ ^ 2 + ‖z₂ y‖ ^ 2 = 1 := by rw [← norm_sq_eq, hy]; norm_num
  show ‖Complex.exp (((-(4 * ‖z₂ y‖ * Complex.arg (z₂ y) / (3 * (1 + ‖z₂ y‖))) : ℝ) : ℂ) *
      Complex.I) * (((1 / (1 + ‖z₂ y‖) : ℝ) : ℂ) * z₁ y)‖ ^ 2 = (1 - ‖z₂ y‖) / (1 + ‖z₂ y‖)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
  have : ‖z₁ y‖ ^ 2 = (1 - ‖z₂ y‖) * (1 + ‖z₂ y‖) := by linarith [hsum]
  rw [this]
  field_simp

/-- The first component of `unwedge` lies in the open unit disk, for a point of the sphere off
the great circle `w = 0`. -/
theorem unwedge_fst_mem_ball {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h0 : z₂ y ≠ 0) :
    (unwedge y).1 ∈ ball (0 : ℂ) 1 := by
  have hq : 0 < ‖z₂ y‖ := norm_pos_iff.2 h0
  rw [mem_ball_zero_iff]
  have : ‖(unwedge y).1‖ ^ 2 < 1 := by
    rw [norm_unwedge_fst_sq hy, div_lt_one (by positivity)]
    linarith
  nlinarith [norm_nonneg (unwedge y).1]

/-- The map `unwedge` inverts the wedge map on the points of the sphere off the great circle
`w = 0`. -/
theorem wedge_unwedge {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h0 : z₂ y ≠ 0) :
    wedge (unwedge y) = y := by
  have hq : 0 < ‖z₂ y‖ := norm_pos_iff.2 h0
  have hxnorm := norm_unwedge_fst_sq hy
  set q := ‖z₂ y‖ with hqdef
  set a := Complex.arg (z₂ y) with hadef
  have hq1 : (0 : ℝ) < 1 + q := by linarith
  have hx1 : 1 - (1 - q) / (1 + q) = 2 * q / (1 + q) := by field_simp; ring
  have hx2 : 1 + (1 - q) / (1 + q) = 2 / (1 + q) := by field_simp; ring
  have e1 : π * (2 / π * a) * (2 * q / (1 + q)) / 3 = 4 * q * a / (3 * (1 + q)) := by
    field_simp
    ring
  have e2 : 2 / (2 / (1 + q)) * (1 / (1 + q)) = 1 := by field_simp
  have e3 : π * (2 / π * a) / 2 = a := by field_simp
  have e4 : 2 * q / (1 + q) / (2 / (1 + q)) = q := by field_simp
  have hfst : Complex.exp (((π * (unwedge y).2 * (1 - ‖(unwedge y).1‖ ^ 2) / 3 : ℝ) : ℂ) *
        Complex.I) * (((2 / (1 + ‖(unwedge y).1‖ ^ 2) : ℝ) : ℂ) * (unwedge y).1) = z₁ y := by
    rw [hxnorm, hx1, hx2]
    show Complex.exp (((π * (2 / π * a) * (2 * q / (1 + q)) / 3 : ℝ) : ℂ) * Complex.I) *
      (((2 / (2 / (1 + q)) : ℝ) : ℂ) *
        (Complex.exp (((-(4 * q * a / (3 * (1 + q))) : ℝ) : ℂ) * Complex.I) *
          (((1 / (1 + q) : ℝ) : ℂ) * z₁ y))) = z₁ y
    rw [e1]
    calc Complex.exp (((4 * q * a / (3 * (1 + q)) : ℝ) : ℂ) * Complex.I) *
        (((2 / (2 / (1 + q)) : ℝ) : ℂ) *
          (Complex.exp (((-(4 * q * a / (3 * (1 + q))) : ℝ) : ℂ) * Complex.I) *
            (((1 / (1 + q) : ℝ) : ℂ) * z₁ y)))
        = (Complex.exp (((4 * q * a / (3 * (1 + q)) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(4 * q * a / (3 * (1 + q))) : ℝ) : ℂ) * Complex.I)) *
          (((2 / (2 / (1 + q)) * (1 / (1 + q)) : ℝ) : ℂ) * z₁ y) := by
          push_cast; ring
      _ = z₁ y := by
          rw [e2, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel,
            Complex.exp_zero, Complex.ofReal_one, one_mul, one_mul]
  have hsnd : Complex.exp (((π * (unwedge y).2 / 2 : ℝ) : ℂ) * Complex.I) *
        (((1 - ‖(unwedge y).1‖ ^ 2) / (1 + ‖(unwedge y).1‖ ^ 2) : ℝ) : ℂ) = z₂ y := by
    rw [hxnorm, hx1, hx2, e4]
    show Complex.exp (((π * (2 / π * a) / 2 : ℝ) : ℂ) * Complex.I) * ((q : ℝ) : ℂ) = z₂ y
    rw [e3, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (z₂ y)
  unfold wedge
  rw [hfst, hsnd, pt_z₁_z₂]

/-- The second component of `unwedge` is `2 arg w / π`. -/
theorem unwedge_snd (y : EuclideanSpace ℝ (Fin 4)) :
    (unwedge y).2 = 2 / π * Complex.arg (z₂ y) := rfl

/-- For a point whose last two coordinates are nonnegative and not both zero, the second
component of `unwedge` lies in `[0, 1]`. -/
theorem unwedge_snd_mem_Icc {y : EuclideanSpace ℝ (Fin 4)} (h2 : 0 ≤ y 2) (h3 : 0 ≤ y 3) :
    (unwedge y).2 ∈ Icc (0 : ℝ) 1 := by
  have ha0 : 0 ≤ Complex.arg (z₂ y) := Complex.arg_nonneg_iff.2 (by rw [z₂_im]; exact h3)
  have ha1 : Complex.arg (z₂ y) ≤ π / 2 :=
    Complex.arg_le_pi_div_two_iff.2 (Or.inl (by rw [z₂_re]; exact h2))
  rw [unwedge_snd]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_one pi_pos]
  linarith

/-- For a point whose last two coordinates are positive, the second component of `unwedge` lies
in `(0, 1)`. -/
theorem unwedge_snd_mem_Ioo {y : EuclideanSpace ℝ (Fin 4)} (h2 : 0 < y 2) (h3 : 0 < y 3) :
    (unwedge y).2 ∈ Ioo (0 : ℝ) 1 := by
  have hre : (z₂ y).re = y 2 := z₂_re y
  have him : (z₂ y).im = y 3 := z₂_im y
  have ha0 : 0 < Complex.arg (z₂ y) := by
    have h1 : 0 ≤ Complex.arg (z₂ y) := Complex.arg_nonneg_iff.2 (by rw [him]; exact h3.le)
    have h2' : Complex.arg (z₂ y) ≠ 0 := fun h => by
      have := (Complex.arg_eq_zero_iff.1 h).2
      rw [him] at this
      linarith
    exact lt_of_le_of_ne h1 (Ne.symm h2')
  have ha1 : Complex.arg (z₂ y) < π / 2 :=
    (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact h2)))).2
  rw [unwedge_snd]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith

/-- The wedge map carries `(int D) × (0, 1)` onto the open set of the points of the sphere whose
last two coordinates are positive: the open quarter `0 < arg w < π/2`. -/
theorem image_wedgeS :
    wedgeS '' (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 < y.1 2 ∧ 0 < y.1 3} := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hx' := mem_ball_zero_iff.1 hx
    have hN := one_add_norm_sq_pos x
    have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have hq : 0 < (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := div_pos (by linarith) hN
    have hα0 : 0 < π * t / 2 := by have := ht.1; positivity
    have hα1 : π * t / 2 < π / 2 := by nlinarith [pi_pos, ht.2]
    refine ⟨?_, ?_⟩
    · show 0 < wedge (x, t) 2
      rw [wedge_apply_two]
      exact mul_pos hq (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα1⟩)
    · show 0 < wedge (x, t) 3
      rw [wedge_apply_three]
      exact mul_pos hq (sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos]))
  · rintro ⟨h2, h3⟩
    have hy := mem_sphere_zero_iff_norm.1 y.2
    have h0 : z₂ (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
      have := z₂_re (y : EuclideanSpace ℝ (Fin 4))
      rw [h, Complex.zero_re] at this
      linarith
    exact ⟨unwedge y, ⟨unwedge_fst_mem_ball hy h0, unwedge_snd_mem_Ioo h2 h3⟩,
      Subtype.ext (wedge_unwedge hy h0)⟩

/-- The image of `(int D) × (0, 1)` under the wedge map is open in the sphere. -/
theorem isOpen_image_wedgeS : IsOpen (wedgeS '' (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  rw [image_wedgeS]
  have h : ∀ i : Fin 4, Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => y.1 i :=
    fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  exact (isOpen_lt continuous_const (h 2)).inter (isOpen_lt continuous_const (h 3))

/-- The wedge map carries `(int D) × [0, 1]` onto the set of the points of the sphere, off the
great circle `w = 0`, whose last two coordinates are nonnegative: the closed quarter
`0 ≤ arg w ≤ π/2`. -/
theorem image_wedgeS_Icc :
    wedgeS '' (ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ y.1 2 ∧ 0 ≤ y.1 3 ∧ ¬(y.1 2 = 0 ∧ y.1 3 = 0)} := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hx' := mem_ball_zero_iff.1 hx
    have hN := one_add_norm_sq_pos x
    have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have hq : 0 < (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := div_pos (by linarith) hN
    have hα0 : 0 ≤ π * t / 2 := by have := ht.1; positivity
    have hα1 : π * t / 2 ≤ π / 2 := by nlinarith [pi_pos, ht.2]
    have hc : 0 ≤ cos (π * t / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hα1⟩
    have hs : 0 ≤ sin (π * t / 2) := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ wedge (x, t) 2
      rw [wedge_apply_two]
      exact mul_nonneg hq.le hc
    · show 0 ≤ wedge (x, t) 3
      rw [wedge_apply_three]
      exact mul_nonneg hq.le hs
    · show ¬(wedge (x, t) 2 = 0 ∧ wedge (x, t) 3 = 0)
      rw [wedge_apply_two, wedge_apply_three]
      rintro ⟨h1, h2⟩
      have h1' := (mul_eq_zero.1 h1).resolve_left hq.ne'
      have h2' := (mul_eq_zero.1 h2).resolve_left hq.ne'
      nlinarith [sin_sq_add_cos_sq (π * t / 2)]
  · rintro ⟨h2, h3, h0⟩
    have hy := mem_sphere_zero_iff_norm.1 y.2
    have h0' : z₂ (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => h0
      ⟨by rw [← z₂_re, h, Complex.zero_re], by rw [← z₂_im, h, Complex.zero_im]⟩
    exact ⟨unwedge y, ⟨unwedge_fst_mem_ball hy h0', unwedge_snd_mem_Icc h2 h3⟩,
      Subtype.ext (wedge_unwedge hy h0')⟩

/-- A polar point in complex coordinates. -/
theorem torusPoint_eq_pt (r₁ r₂ θ ψ : ℝ) :
    torusPoint r₁ r₂ θ ψ = pt ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      ((r₂ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
  rw [euclidean_four_ext_iff]
  simp [pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The wedge map along the fibre over `x = 1/2` runs along the second ring. -/
theorem wedge_half (t : ℝ) : wedge (1 / 2, t) = curve 1 (π * t / 4) := by
  rw [curve_one, torusPoint_eq_pt]
  unfold wedge
  have h1 : π * t * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) / 3 = π * t / 4 := by norm_num; ring
  have h2 : (2 : ℝ) / (1 + ‖(1 / 2 : ℂ)‖ ^ 2) = 8 / 5 := by norm_num
  have h3 : (1 - ‖(1 / 2 : ℂ)‖ ^ 2) / (1 + ‖(1 / 2 : ℂ)‖ ^ 2) = 3 / 5 := by norm_num
  have h4 : π * t / 2 = 2 * (π * t / 4) := by ring
  simp only [h1, h2, h3, h4]
  congr 1
  · push_cast; ring
  · push_cast; ring

/-- The wedge map along the fibre over `x = -1/2` runs along the second ring. -/
theorem wedge_neg_half (t : ℝ) : wedge (-1 / 2, t) = curve 1 (π * t / 4 + π) := by
  rw [curve_one, torusPoint_eq_pt]
  unfold wedge
  have h1 : π * t * (1 - ‖(-1 / 2 : ℂ)‖ ^ 2) / 3 = π * t / 4 := by norm_num; ring
  have h2 : (2 : ℝ) / (1 + ‖(-1 / 2 : ℂ)‖ ^ 2) = 8 / 5 := by norm_num
  have h3 : (1 - ‖(-1 / 2 : ℂ)‖ ^ 2) / (1 + ‖(-1 / 2 : ℂ)‖ ^ 2) = 3 / 5 := by norm_num
  have e1 : Complex.exp (((π * t / 4 + π : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((π * t / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have e2 : Complex.exp (((2 * (π * t / 4 + π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((π * t / 2 : ℝ) : ℂ) * Complex.I) := by
    have : ((2 * (π * t / 4 + π) : ℝ) : ℂ) * Complex.I =
        ((π * t / 2 : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [h1, h2, h3]
  rw [e1, e2]
  congr 1
  · push_cast; ring
  · push_cast; ring

/-- Over the closed disk the wedge map meets the second ring exactly in the two fibres over
`x = 1/2` and `x = -1/2`. -/
theorem wedge_mem_range_curve_one_iff {x : ℂ} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    wedge (x, t) ∈ range (curve 1) ↔ x = 1 / 2 ∨ x = -1 / 2 := by
  constructor
  · rintro ⟨s, hs⟩
    have hN := one_add_norm_sq_pos x
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hq : 0 ≤ (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := div_nonneg (by linarith) hN.le
    rw [curve_one, torusPoint_eq_pt] at hs
    have hz₁ := congrArg z₁ hs
    have hz₂ := congrArg z₂ hs
    rw [z₁_pt, z₁_wedge] at hz₁
    rw [z₂_pt, z₂_wedge] at hz₂
    -- the moduli of the second coordinates give `|x|² = 1/4`
    have hnorm := congrArg norm hz₂
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_exp_mul_ofReal _ hq, Complex.norm_real,
      Real.norm_eq_abs] at hnorm
    have hqv : (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) = 3 / 5 := by rw [← hnorm]; norm_num
    have hxsq : ‖x‖ ^ 2 = 1 / 4 := by
      rw [div_eq_iff hN.ne'] at hqv
      linarith
    simp only [hxsq] at hz₁ hz₂
    have h1 : π * t * (1 - 1 / 4) / 3 = π * t / 4 := by ring
    have h2 : (2 : ℝ) / (1 + 1 / 4) = 8 / 5 := by norm_num
    have h3 : ((1 : ℝ) - 1 / 4) / (1 + 1 / 4) = 3 / 5 := by norm_num
    rw [h1, h2] at hz₁
    rw [h3] at hz₂
    set E := Complex.exp (((π * t / 4 : ℝ) : ℂ) * Complex.I) with hE
    set F := Complex.exp ((s : ℂ) * Complex.I) with hF
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have hEE : Complex.exp (((π * t / 2 : ℝ) : ℂ) * Complex.I) = E * E := by
      rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring
    have hFF : Complex.exp (((2 * s : ℝ) : ℂ) * Complex.I) = F * F := by
      rw [hF, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hEE, hFF] at hz₂
    have hsq : (F - E) * (F + E) = 0 := by
      have h35 : ((3 / 5 : ℝ) : ℂ) ≠ 0 := by norm_num
      have : E * E = F * F := by
        apply mul_right_cancel₀ h35
        rw [← hz₂]; ring
      linear_combination -this
    rcases mul_eq_zero.1 hsq with h | h
    · left
      have hF' : F = E := by linear_combination h
      rw [hF'] at hz₁
      have : E * (((8 / 5 : ℝ) : ℂ) * x - ((4 / 5 : ℝ) : ℂ)) = 0 := by linear_combination -hz₁
      have h' := (mul_eq_zero.1 this).resolve_left hE0
      push_cast at h'
      linear_combination (5 / 8 : ℂ) * h'
    · right
      have hF' : F = -E := by linear_combination h
      rw [hF'] at hz₁
      have : E * (((8 / 5 : ℝ) : ℂ) * x + ((4 / 5 : ℝ) : ℂ)) = 0 := by linear_combination -hz₁
      have h' := (mul_eq_zero.1 this).resolve_left hE0
      push_cast at h'
      linear_combination (5 / 8 : ℂ) * h'
  · rintro (rfl | rfl)
    · exact ⟨_, (wedge_half t).symm⟩
    · exact ⟨_, (wedge_neg_half t).symm⟩

/-- The wedge map into the sphere is continuous. -/
theorem continuous_wedgeS : Continuous wedgeS :=
  contDiff_wedge.continuous.subtype_mk _

/-- The wedge map into the sphere is injective on `(int D) × [0, 1]`. -/
theorem injOn_wedgeS : InjOn wedgeS (ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := fun _ hp _ hq h =>
  injOn_wedge hp hq (congrArg Subtype.val h)

/-- The disk, with values in the sphere, is injective. -/
theorem injective_diskS : Function.Injective fun x : ℂ => wedgeS (x, 0) := fun _ _ h =>
  injective_disk (congrArg Subtype.val h)

/-- The disk is a homeomorphism of the closed unit disk onto its image. -/
theorem isEmbedding_diskS :
    Topology.IsEmbedding fun x : ↥(closedBall (0 : ℂ) 1) => wedgeS (x, 0) := by
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hc : Continuous fun x : ↥(closedBall (0 : ℂ) 1) => wedgeS (x, 0) :=
    continuous_wedgeS.comp (continuous_subtype_val.prodMk continuous_const)
  exact (hc.isClosedEmbedding fun x y h => Subtype.ext (injective_diskS h)).isEmbedding

/-- On the boundary circle the wedge map into the sphere does not depend on `t`. -/
theorem wedgeS_of_mem_sphere {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) (t : ℝ) :
    wedgeS (x, t) = wedgeS (x, 0) := by
  have h := mem_sphere_zero_iff_norm.1 hx
  exact Subtype.ext ((wedge_of_norm_eq_one h t).trans (wedge_of_norm_eq_one h 0).symm)

/-- The boundary circle of the disk is the first ring. -/
theorem image_diskS_sphere :
    (fun x : ℂ => wedgeS (x, 0)) '' sphere (0 : ℂ) 1 = range (chainTwo 0) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := mem_sphere_zero_iff_norm.1 hx
    refine ⟨Complex.arg x, Subtype.ext ?_⟩
    show curve 0 (Complex.arg x) = wedge (x, 0)
    rw [wedge_of_norm_eq_one h, curve_zero, torusPoint_eq_pt]
    have h1 : ((1 : ℝ) : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I) = x := by
      have := Complex.norm_mul_exp_arg_mul_I x
      rwa [h] at this
    rw [h1]
    simp
  · rintro ⟨s, rfl⟩
    refine ⟨Complex.exp ((s : ℂ) * Complex.I), ?_, Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
    · show wedge (Complex.exp ((s : ℂ) * Complex.I), 0) = curve 0 s
      rw [wedge_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I s), curve_zero, torusPoint_eq_pt]
      simp

/-- A point of the sphere lies on the chain off the first ring exactly when it lies on the
second ring. -/
theorem mem_carrier_diff_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y ∈ chainTwo.carrier \ range (chainTwo 0) ↔ y.1 ∈ range (curve 1) := by
  constructor
  · rintro ⟨hy, hy0⟩
    simp only [Link.carrier, mem_iUnion] at hy
    obtain ⟨j, s, rfl⟩ := hy
    fin_cases j
    · exact absurd ⟨s, rfl⟩ hy0
    · exact ⟨s, rfl⟩
  · rintro ⟨s, hs⟩
    refine ⟨?_, ?_⟩
    · simp only [Link.carrier, mem_iUnion]
      exact ⟨1, s, Subtype.ext hs⟩
    · rintro ⟨s', hs'⟩
      have h : curve 0 s' = curve 1 s := (congrArg Subtype.val hs').trans hs.symm
      exact absurd (curve_injective h).1 (by decide)

/-- The second ring meets the image of the wedge map exactly in the arcs over the two points
where it crosses the disk. -/
theorem wedgeS_mem_carrier_diff_iff {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) (t : ℝ) :
    wedgeS (x, t) ∈ chainTwo.carrier \ range (chainTwo 0) ↔
      wedgeS (x, 0) ∈ chainTwo.carrier \ range (chainTwo 0) := by
  have h := mem_closedBall_zero_iff.1 hx
  rw [mem_carrier_diff_iff, mem_carrier_diff_iff]
  exact (wedge_mem_range_curve_one_iff h t).trans (wedge_mem_range_curve_one_iff h 0).symm

/-- The second ring crosses the disk at the two points `x = 1/2` and `x = -1/2`. -/
theorem punctures_wedgeS :
    {x ∈ closedBall (0 : ℂ) 1 | wedgeS (x, 0) ∈ chainTwo.carrier \ range (chainTwo 0)} =
      {1 / 2, -1 / 2} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    rw [mem_carrier_diff_iff] at h
    exact (wedge_mem_range_curve_one_iff (mem_closedBall_zero_iff.1 hx) 0).1 h
  · intro h
    have hx : ‖x‖ ≤ 1 := by
      rcases h with rfl | rfl <;> norm_num
    exact ⟨mem_closedBall_zero_iff.2 hx,
      (mem_carrier_diff_iff _).2 ((wedge_mem_range_curve_one_iff hx 0).2 h)⟩

/-- The second ring crosses the disk at finitely many points. -/
theorem finite_punctures_wedgeS :
    {x ∈ closedBall (0 : ℂ) 1 |
      wedgeS (x, 0) ∈ chainTwo.carrier \ range (chainTwo 0)}.Finite := by
  rw [punctures_wedgeS]
  exact (finite_singleton _).insert _

/-- Where the second ring meets the disk, its velocity is not tangent to the disk. -/
theorem transversal_wedgeS (j : Fin 2) (hj : j ≠ 0) (s : ℝ) {x : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) 1) (h : wedgeS (x, 0) = chainTwo j s) :
    deriv (fun s => (chainTwo j s : EuclideanSpace ℝ (Fin 4))) s ∉
      range (fderivWithin ℝ (fun x : ℂ => (wedgeS (x, 0)).1) (closedBall 0 1) x) := by
  have hj1 : j = 1 := by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  subst hj1
  rintro ⟨v, hv⟩
  have h3 := congrFun (congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y : Fin 4 → ℝ)) hv) 3
  have hl : fderivWithin ℝ (fun x : ℂ => (wedgeS (x, 0)).1) (closedBall 0 1) x v 3 = 0 :=
    fderivWithin_disk_apply_three hx v
  have hr : deriv (fun s => (chainTwo 1 s : EuclideanSpace ℝ (Fin 4))) s 3 = 6 / 5 * cos (2 * s) :=
    deriv_curve_one_apply_three s
  have h3' : (0 : ℝ) = 6 / 5 * cos (2 * s) := by rw [← hl, ← hr]; exact h3
  -- at the crossing the last coordinate of the ring vanishes, so `sin 2s = 0`
  have hpt : wedge (x, 0) 3 = curve 1 s 3 :=
    congrFun (congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (y.1 : Fin 4 → ℝ)) h) 3
  rw [wedge_zero_apply_three, curve_one, torusPoint.apply_three] at hpt
  nlinarith [sin_sq_add_cos_sq (2 * s)]

/-- Rotating the parameter `x` rotates the first complex coordinate of the wedge map. -/
theorem wedge_rotate (α : ℝ) (x : ℂ) (t : ℝ) :
    wedge (Complex.exp ((α : ℂ) * Complex.I) * x, t) =
      pt (Complex.exp ((α : ℂ) * Complex.I) * z₁ (wedge (x, t))) (z₂ (wedge (x, t))) := by
  have hn : ‖Complex.exp ((α : ℂ) * Complex.I) * x‖ = ‖x‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [z₁_wedge, z₂_wedge]
  unfold wedge
  simp only [hn]
  congr 1
  ring

/-- The fibre of the wedge map over the point `e^{iα} / 2`: a polar point on the torus of the
second ring, with first angle advanced by `α`. -/
theorem wedge_rotate_half (α t : ℝ) :
    wedge (Complex.exp ((α : ℂ) * Complex.I) * (1 / 2), t) =
      torusPoint (4 / 5) (3 / 5) (π * t / 4 + α) (2 * (π * t / 4)) := by
  rw [wedge_rotate, wedge_half, curve_one, torusPoint_eq_pt, z₁_pt, z₂_pt, torusPoint_eq_pt]
  congr 1
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- The fibre of the wedge map over the point `-e^{iα} / 2`. -/
theorem wedge_rotate_neg_half (α t : ℝ) :
    wedge (Complex.exp ((α : ℂ) * Complex.I) * (-1 / 2), t) =
      torusPoint (4 / 5) (3 / 5) (π * t / 4 + π + α) (2 * (π * t / 4 + π)) := by
  rw [wedge_rotate, wedge_neg_half, curve_one, torusPoint_eq_pt, z₁_pt, z₂_pt, torusPoint_eq_pt]
  congr 1
  rw [Complex.ofReal_add (π * t / 4 + π) α, add_mul, Complex.exp_add]
  ring

/-- The point with complex coordinates `(e^{iβ} z, w)`, in real coordinates: the plane of the
first two coordinates is turned by the angle `β`. -/
theorem pt_exp_mul (β : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    pt (Complex.exp ((β : ℂ) * Complex.I) * z₁ y) (z₂ y) =
      !₂[cos β * y 0 - sin β * y 1, sin β * y 0 + cos β * y 1, y 2, y 3] := by
  rw [euclidean_four_ext_iff]
  simp [pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- Rotating by the angle `β` the disk parameter of a point `y` of the sphere off the great
circle `w = 0` turns the plane of its first two coordinates by `β`. -/
theorem wedge_rotate_unwedge {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h0 : z₂ y ≠ 0) (β : ℝ) :
    wedge (Complex.exp ((β : ℂ) * Complex.I) * (unwedge y).1, (unwedge y).2) =
      !₂[cos β * y 0 - sin β * y 1, sin β * y 0 + cos β * y 1, y 2, y 3] := by
  rw [wedge_rotate, Prod.mk.eta, wedge_unwedge hy h0, pt_exp_mul]

/-- The first coordinate of the wedge map. -/
theorem wedge_apply_zero (x : ℂ) (t : ℝ) :
    wedge (x, t) 0 = 2 / (1 + ‖x‖ ^ 2) *
      (cos (π * t * (1 - ‖x‖ ^ 2) / 3) * x.re - sin (π * t * (1 - ‖x‖ ^ 2) / 3) * x.im) := by
  rw [← z₁_re, z₁_wedge, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
    Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The second coordinate of the wedge map. -/
theorem wedge_apply_one (x : ℂ) (t : ℝ) :
    wedge (x, t) 1 = 2 / (1 + ‖x‖ ^ 2) *
      (sin (π * t * (1 - ‖x‖ ^ 2) / 3) * x.re + cos (π * t * (1 - ‖x‖ ^ 2) / 3) * x.im) := by
  rw [← z₁_im, z₁_wedge, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
    Complex.im_ofReal_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- The wedge map in real coordinates. -/
theorem wedge_eq (x : ℂ) (t : ℝ) :
    wedge (x, t) =
      !₂[2 / (1 + ‖x‖ ^ 2) *
          (cos (π * t * (1 - ‖x‖ ^ 2) / 3) * x.re - sin (π * t * (1 - ‖x‖ ^ 2) / 3) * x.im),
        2 / (1 + ‖x‖ ^ 2) *
          (sin (π * t * (1 - ‖x‖ ^ 2) / 3) * x.re + cos (π * t * (1 - ‖x‖ ^ 2) / 3) * x.im),
        (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) * cos (π * t / 2),
        (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) * sin (π * t / 2)] :=
  euclidean_four_ext_iff.2
    ⟨wedge_apply_zero x t, wedge_apply_one x t, wedge_apply_two x t, wedge_apply_three x t⟩

/-- A smooth step: `0` on `[0, 1/3]`, `1` on `[2/3, 1]`, nondecreasing in between. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

/-- The step is nondecreasing. -/
theorem monotone_step : Monotone step := fun s t hst =>
  Real.smoothTransition.monotone (by linarith)

/-- The step vanishes on `[0, 1/3]`. -/
theorem step_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` on `[2/3, 1]`. -/
theorem step_eq_one {t : ℝ} (ht : 2 / 3 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Half-way the step has the value `1/2`. -/
theorem step_half : step (1 / 2) = 1 / 2 := by
  have h : (3 : ℝ) * (1 / 2) - 1 = 1 / 2 := by norm_num
  have h' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  unfold step
  rw [h, Real.smoothTransition, h']
  field_simp
  ring

/-- The step takes every value between `0` and `1` on `[0, 1]`. -/
theorem exists_step_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1, step t = c := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) contDiff_step.continuous.continuousOn
  rw [step_eq_zero (by norm_num), step_eq_one (by norm_num)] at h
  exact h hc

end Knot.ChainTwo
