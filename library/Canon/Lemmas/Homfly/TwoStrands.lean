/-
Tangles with two strands over the square and pairs of circles in the annulus, for the tests of
braids and closures.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Skein.Planar.Tangle
import Canon.Lemmas.Homfly.Rectangle
import Canon.Lemmas.Knot.BallTangleCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two strands over the square

The two straight strands and the crossing `σ₁` as tangles of the square with two marked points on
its upper and lower side, and pairs of concentric circles run clockwise in the annulus.
-/

noncomputable section

namespace Homfly.TwoStrands

open Set Metric Knot.BallCurve
open scoped ContDiff

/-- The top ends of two strands. -/
def tops : Set ℂ := range fun j : Fin 2 => (⟨(j : ℝ) + 1, 1⟩ : ℂ)

/-- The bottom ends of two strands. -/
def bottoms : Set ℂ := range fun j : Fin 2 => (⟨(j : ℝ) + 1, 0⟩ : ℂ)

/-- The strand number `i` of `σ₁` for `a = 1`, of the identity for `a = 0`. -/
def strand (a : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec ((i : ℝ) + 1 + a * (1 - 2 * (i : ℝ)) * t) (1 - t) (a * (1 - 2 * (i : ℝ)) * (t * (1 - t)))

lemma contDiff_strand (a : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (strand a i) :=
  contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

lemma deriv_strand_one (a : ℝ) (i : Fin 2) (t : ℝ) : deriv (strand a i) t 1 = -1 := by
  have h := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (((contDiff_strand a i).differentiable (by simp)).differentiableAt.hasDerivAt (x := t))
  refine h.unique ?_
  simpa [Function.comp_def, strand] using (hasDerivAt_id' t).const_sub 1

/-- The two strands with vertical parallel. -/
def curves (a : ℝ) : FramedCurves :=
  ⟨2, 0, fun i => (strand a i, fun _ => vertical), Fin.elim0⟩

lemma mem {a : ℝ} (ha : a = 0 ∨ a = 1) :
    IsSurfaceTangle (PlanarAlgebra.standardBox 2) tops bottoms (curves a) := by
  refine ⟨fun i => ⟨contDiff_strand a i, contDiff_const, fun t _ => ⟨fun h => ?_, fun b h => ?_⟩⟩,
    fun j => j.elim0, fun i i' t ht t' ht' h => ?_, fun j => j.elim0, fun _ j => j.elim0,
    fun i t ht => ?_, fun j => j.elim0, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · have h1 := deriv_strand_one a i t
    change deriv (strand a i) t = 0 at h
    simp [h] at h1
  · have h1 := deriv_strand_one a i t
    have e1 := congrArg (fun p => p 1) h
    have e2 := congrArg (fun p => p 2) h
    simp [curves, vertical, h1] at e1 e2
    simp [e1] at e2
  · obtain ⟨hx, hy, hz⟩ := vec_eq_iff.1 h
    obtain rfl : t = t' := by linarith
    refine ⟨?_, rfl⟩
    rcases ha with rfl | rfl <;> fin_cases i <;> fin_cases i' <;> simp at hx hz ⊢
    · have h2 : t = 1 / 2 := by linarith
      subst h2; norm_num at hz
    · have h2 : t = 1 / 2 := by linarith
      subst h2; norm_num at hz
  · rw [thickening, mem_preimage, PlanarAlgebra.standardBox_eq, Complex.interior_reProdIm,
      interior_Icc, interior_Icc]
    refine ⟨?_, ?_⟩ <;> rcases ha with rfl | rfl <;> fin_cases i <;>
      simp [shadow, curves, strand] <;> constructor <;> linarith [ht.1, ht.2]
  · rw [tops, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    show strand a i 0 = onPlane (⟨((i : Fin 2) : ℝ) + 1, 1⟩ : ℂ)
    ext k; fin_cases k <;> simp [curves, strand, onPlane]
  · rw [bottoms, ← range_comp]
    ext p
    simp only [mem_range, Fin.exists_fin_two, Function.comp_apply]
    rcases ha with rfl | rfl
    · simp [curves, strand, PiLp.ext_iff, Fin.forall_fin_succ, onPlane, eq_comm]
      tauto
    · simp [curves, strand, PiLp.ext_iff, Fin.forall_fin_succ, onPlane, eq_comm]
      norm_num
      tauto

/-- The circle of radius `ρ` run clockwise in the angle. -/
def circleAt (ρ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (ρ * Real.cos θ) (-(ρ * Real.sin θ)) 0

lemma contDiff_circleAt (ρ : ℝ) : ContDiff ℝ ∞ (circleAt ρ) :=
  contDiff_vec (contDiff_const.mul Real.contDiff_cos) (contDiff_const.mul Real.contDiff_sin).neg
    contDiff_const

lemma deriv_circleAt (ρ θ : ℝ) :
    deriv (circleAt ρ) θ = vec (-(ρ * Real.sin θ)) (-(ρ * Real.cos θ)) 0 :=
  (hasDerivAt_vec (((Real.hasDerivAt_cos θ).const_mul ρ).congr_deriv (by ring))
    ((Real.hasDerivAt_sin θ).const_mul ρ).neg (hasDerivAt_const θ 0)).deriv

/-- The radii `5/3` and `7/3`. -/
def radius (i : Fin 2) : ℝ := (5 + 2 * (i : ℝ)) / 3

/-- The circles of radii `5/3` and `7/3`, both clockwise, with vertical parallel. -/
def rings : FramedCurves :=
  ⟨0, 2, Fin.elim0,
    fun i => (fun s => circleAt (radius i) (2 * Real.pi * s + 0), fun _ => vertical)⟩

lemma rings_mem : IsSurfaceTangle (closedBall 0 3 \ ball 0 1) ∅ ∅ rings := by
  have hρ : ∀ i : Fin 2, 1 < radius i ∧ radius i < 3 := fun i => by
    fin_cases i <;> norm_num [radius]
  have hd : ∀ i s, HasDerivAt (fun u => circleAt (radius i) (2 * Real.pi * u + 0))
      ((2 * Real.pi) • deriv (circleAt (radius i)) (2 * Real.pi * s + 0)) s := fun i s =>
    ((contDiff_circleAt (radius i)).differentiable (by simp) _).hasDerivAt.scomp s
      (by simpa using ((hasDerivAt_id' s).const_mul (2 * Real.pi)).add_const 0)
  refine ⟨fun i => i.elim0, fun i => ⟨(contDiff_circleAt _).comp (by fun_prop), contDiff_const,
    fun s => ?_, fun _ => rfl, fun s => ?_⟩, fun i => i.elim0, fun i j s hs t ht h => ?_,
    fun i => i.elim0, fun i => i.elim0, fun i s => ?_, ?_, ?_, fun i => i.elim0⟩
  · simp [rings, circleAt, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · show deriv (fun u => circleAt (radius i) (2 * Real.pi * u + 0)) s ≠ 0 ∧
      ∀ a : ℝ, vertical ≠ a • deriv (fun u => circleAt (radius i) (2 * Real.pi * u + 0)) s
    rw [(hd i s).deriv, deriv_circleAt]
    refine ⟨fun h => ?_, fun a h => ?_⟩
    · have h0 := congrArg (fun p => p 0) h
      have h1 := congrArg (fun p => p 1) h
      have hne : radius i ≠ 0 := by linarith [(hρ i).1]
      simp [Real.pi_ne_zero, hne] at h0 h1
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      simp [h0, h1] at this
    · have := congrArg (fun p => p 2) h
      simp [vertical] at this
  · obtain ⟨hx, hy, -⟩ := vec_eq_iff.1 h
    have hsq : radius i ^ 2 = radius j ^ 2 := by
      linear_combination (radius i * Real.cos (2 * Real.pi * s + 0) +
          radius j * Real.cos (2 * Real.pi * t + 0)) * hx +
        (-(radius i * Real.sin (2 * Real.pi * s + 0)) -
          radius j * Real.sin (2 * Real.pi * t + 0)) * hy +
        (-radius i ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * s + 0) +
        radius j ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t + 0)
    obtain rfl : i = j := by
      fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [radius] at hsq)
    have hne : radius i ≠ 0 := by linarith [(hρ i).1]
    refine ⟨rfl, Knot.PlaneCurve.roundCircle_injOn 0 one_ne_zero hs ht (Complex.ext ?_ ?_)⟩
    · simpa [Knot.PlaneCurve.roundCircle_re] using mul_left_cancel₀ hne hx
    · simpa [Knot.PlaneCurve.roundCircle_im] using mul_left_cancel₀ hne (neg_injective hy)
  · refine mem_interior.2 ⟨ball 0 3 \ closedBall 0 1, fun w hw => ⟨ball_subset_closedBall hw.1,
      fun h => hw.2 (ball_subset_closedBall h)⟩, isOpen_ball.sdiff isClosed_closedBall, ?_⟩
    have hn : ‖shadow (circleAt (radius i) (2 * Real.pi * s + 0))‖ = radius i := by
      rw [Complex.norm_def, Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _)
        (by linarith [(hρ i).1])]
      simp [Complex.normSq_apply, shadow, circleAt]
      linear_combination (radius i ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    simp only [add_zero] at hn
    exact ⟨by simpa [rings, hn] using (hρ i).2, by simpa [rings, hn] using (hρ i).1⟩
  · rw [image_empty]; exact range_eq_empty (ι := Fin 0) _
  · rw [image_empty]; exact range_eq_empty (ι := Fin 0) _

end Homfly.TwoStrands
