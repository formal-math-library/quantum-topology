/-
Radial shrinking of the plane.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Radial shrinking of the plane

The maps that shrink the plane radially into a disc, and their inverses.
-/

open scoped ContDiff Topology
open Real

noncomputable section

namespace Knot

/-! ### The radial shrinking maps -/

/-- The radial map `w ↦ w / √(1 + s |w|²)` of the plane; for `s > 0` it maps the plane onto the
open disc of radius `1 / √s`, and for `s = 0` it is the identity. -/
def radialShrink (s : ℝ) (w : ℂ) : ℂ := (√(1 + s * Complex.normSq w))⁻¹ • w

/-- The inverse of the radial shrinking map on its image: `v ↦ v / √(1 - s |v|²)`. -/
def radialGrow (s : ℝ) (v : ℂ) : ℂ := (√(1 - s * Complex.normSq v))⁻¹ • v

@[simp] theorem radialShrink_zero_left (w : ℂ) : radialShrink 0 w = w := by
  simp [radialShrink]

@[simp] theorem radialShrink_zero (s : ℝ) : radialShrink s 0 = 0 := by
  simp [radialShrink]

/-- The squared norm of a shrunk point. -/
theorem normSq_radialShrink {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    Complex.normSq (radialShrink s w) = Complex.normSq w / (1 + s * Complex.normSq w) := by
  have h1 : 0 < 1 + s * Complex.normSq w := by
    have := mul_nonneg hs (Complex.normSq_nonneg w)
    linarith
  rw [radialShrink, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
    inv_pow, Real.sq_sqrt h1.le]
  field_simp

/-- A shrunk point lies in the open disc of radius `1 / √s`. -/
theorem mul_normSq_radialShrink_lt {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    s * Complex.normSq (radialShrink s w) < 1 := by
  have h0 := mul_nonneg hs (Complex.normSq_nonneg w)
  have h1 : 0 < 1 + s * Complex.normSq w := by linarith
  rw [normSq_radialShrink hs, ← mul_div_assoc, div_lt_one h1]
  linarith

/-- Growing a shrunk point gives the point back. -/
theorem radialGrow_radialShrink {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    radialGrow s (radialShrink s w) = w := by
  have h0 := mul_nonneg hs (Complex.normSq_nonneg w)
  have h1 : 0 < 1 + s * Complex.normSq w := by linarith
  have h2 : 1 - s * Complex.normSq (radialShrink s w) = (1 + s * Complex.normSq w)⁻¹ := by
    rw [normSq_radialShrink hs]
    field_simp
    ring
  rw [radialGrow, h2, Real.sqrt_inv, inv_inv]
  rw [radialShrink, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

/-- The radial shrinking maps are injective. -/
theorem radialShrink_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (radialShrink s) :=
  Function.LeftInverse.injective (radialGrow_radialShrink hs)

/-- The squared norm is a smooth function on the plane. -/
theorem contDiff_normSq : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
  have h : (fun w : ℂ => Complex.normSq w) = fun w : ℂ => w.re * w.re + w.im * w.im :=
    funext Complex.normSq_apply
  rw [h]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- The radial shrinking maps depend smoothly on the point and on a nonnegative parameter. -/
theorem contDiff_radialShrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {h : E → ℂ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (h0 : ∀ x, 0 ≤ g x) :
    ContDiff ℝ ∞ fun x => radialShrink (g x) (h x) := by
  have h1 : ContDiff ℝ ∞ fun x => 1 + g x * Complex.normSq (h x) :=
    contDiff_const.add (hg.mul (contDiff_normSq.comp hh))
  have h2 : ∀ x, 1 + g x * Complex.normSq (h x) ≠ 0 := fun x => by
    have := mul_nonneg (h0 x) (Complex.normSq_nonneg (h x))
    linarith
  have h3 : ∀ x, √(1 + g x * Complex.normSq (h x)) ≠ 0 := fun x => by
    have := mul_nonneg (h0 x) (Complex.normSq_nonneg (h x))
    exact (Real.sqrt_pos.2 (by linarith)).ne'
  exact ((h1.sqrt h2).inv h3).smul hh

/-- The inverse of a radial shrinking map is differentiable on the open disc of radius
`1 / √s`. -/
theorem differentiableAt_radialGrow {s : ℝ} {v : ℂ} (hv : s * Complex.normSq v < 1) :
    DifferentiableAt ℝ (radialGrow s) v := by
  have h1 : DifferentiableAt ℝ (fun v : ℂ => 1 - s * Complex.normSq v) v :=
    (differentiableAt_const _).sub
      ((differentiableAt_const _).mul ((contDiff_normSq.differentiable (by simp)) v))
  have h2 : 1 - s * Complex.normSq v ≠ 0 := by linarith
  have h3 : √(1 - s * Complex.normSq v) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  exact ((h1.sqrt h2).inv h3).smul differentiableAt_id

/-- The differential of a radial shrinking map is injective. -/
theorem fderiv_radialShrink_injective {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    Function.Injective (fderiv ℝ (radialShrink s) w) := by
  have hd : DifferentiableAt ℝ (radialShrink s) w :=
    ((contDiff_radialShrink (g := fun _ : ℂ => s) contDiff_const contDiff_id
      (fun _ => hs)).differentiable (by simp)) w
  have hg : DifferentiableAt ℝ (radialGrow s) (radialShrink s w) :=
    differentiableAt_radialGrow (mul_normSq_radialShrink_lt hs w)
  have h1 : HasFDerivAt (radialGrow s ∘ radialShrink s)
      ((fderiv ℝ (radialGrow s) (radialShrink s w)).comp (fderiv ℝ (radialShrink s) w)) w :=
    hg.hasFDerivAt.comp w hd.hasFDerivAt
  have h2 : radialGrow s ∘ radialShrink s = id := funext (radialGrow_radialShrink hs)
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_id w)
  intro x y hxy
  have hx := congrArg (fun A : ℂ →L[ℝ] ℂ => A x) h3
  have hy := congrArg (fun A : ℂ →L[ℝ] ℂ => A y) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- The differential of the map `(t, w) ↦ (t, radialShrink s w)` is injective. -/
theorem fderiv_prod_radialShrink_injective {s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, radialShrink s p.2)) p) := by
  have hd : DifferentiableAt ℝ (radialShrink s) p.2 :=
    ((contDiff_radialShrink (g := fun _ : ℂ => s) contDiff_const contDiff_id
      (fun _ => hs)).differentiable (by simp)) p.2
  have h1 : HasFDerivAt (Prod.map (id : ℝ → ℝ) (radialShrink s))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (radialShrink s) p.2)) p :=
    (hasFDerivAt_id p.1).prodMap p hd.hasFDerivAt
  have h2 : (fun p : ℝ × ℂ => (p.1, radialShrink s p.2)) =
      Prod.map (id : ℝ → ℝ) (radialShrink s) := rfl
  rw [h2, h1.fderiv]
  intro x y hxy
  have hx1 := congrArg Prod.fst hxy
  have hx2 := congrArg Prod.snd hxy
  simp only [ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.id_apply] at hx1 hx2
  exact Prod.ext hx1 (fderiv_radialShrink_injective hs p.2 hx2)

end Knot
