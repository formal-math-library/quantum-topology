/-
Flat round discs in Euclidean 3-space, as maps of the complex plane, and a singular disc bounded
by the trefoil.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Flat discs and a singular disc

The flat unit disc with centre `(c, 0, 0)` in the plane `z = 0` of Euclidean `3`-space is
parametrized by the complex plane, `w ↦ (c + re w, im w, 0)`.  Its boundary circle is the round
circle `Knot.xyCircle c`, the curve of which the components of the standard trivial links are made.
The file records that this map is a smooth embedding, and that such a disc stays away from a round
circle of the same plane whose centre is far enough.

## Main definitions and results

* `Kirby.flatDisc c`: the map `w ↦ (c + re w, im w, 0)`.
* `Kirby.contMDiff_flatDisc`, `Kirby.flatDisc_injective`, `Kirby.mfderiv_flatDisc_injective`:
  it is a smooth injective immersion.
* `Kirby.flatDisc_exp`: its boundary values are `Knot.xyCircle c`.
* `Kirby.flatDisc_ne_xyCircle`: the closed disc misses `Knot.xyCircle c'` when `2 < |c - c'|`.
* `Kirby.exists_disc_unlinkCurve`: each circle of the standard trivial link bounds an embedded
  disc that misses the other circles.
* `Kirby.trefoilDisc`: the polynomial map `w ↦ ((2 + Re w³) Re w², (2 + Re w³) Im w², Im w³)`, a
  smooth singular disc whose boundary values are the trefoil `Knot.trefoilCurve`.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Kirby

/-- The real-linear map `w ↦ (re w, im w, 0)` of the complex plane onto the plane `z = 0` of
Euclidean `3`-space. -/
def flatPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM, 0])

/-- The coordinates of `flatPlane w`. -/
theorem flatPlane_apply (w : ℂ) : flatPlane w = !₂[w.re, w.im, 0] := by
  ext i
  fin_cases i <;> simp [flatPlane]

/-- The map `flatPlane` is injective. -/
theorem flatPlane_injective : Function.Injective flatPlane := by
  intro w w' h
  rw [flatPlane_apply, flatPlane_apply] at h
  have h0 := congrFun (congrArg (⇑) h) 0
  have h1 := congrFun (congrArg (⇑) h) 1
  simp at h0 h1
  exact Complex.ext h0 h1

/-- The flat unit disc with centre `(c, 0, 0)` in the plane `z = 0`, as a map of the complex
plane: `w ↦ (c + re w, im w, 0)`. -/
def flatDisc (c : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[c, 0, 0] + flatPlane w

/-- The coordinates of `flatDisc c w`. -/
theorem flatDisc_apply (c : ℝ) (w : ℂ) : flatDisc c w = !₂[c + w.re, w.im, 0] := by
  rw [flatDisc, flatPlane_apply]
  ext i
  fin_cases i <;> simp

/-- The flat disc is a smooth map. -/
theorem contDiff_flatDisc (c : ℝ) : ContDiff ℝ ∞ (flatDisc c) :=
  contDiff_const.add flatPlane.contDiff

/-- The flat disc is an injective map. -/
theorem flatDisc_injective (c : ℝ) : Function.Injective (flatDisc c) := by
  intro w w' h
  exact flatPlane_injective (add_left_cancel h)

/-- The differential of the flat disc at any point is `flatPlane`. -/
theorem fderiv_flatDisc (c : ℝ) (w : ℂ) : fderiv ℝ (flatDisc c) w = flatPlane := by
  have h : HasFDerivAt (flatDisc c) flatPlane w :=
    flatPlane.hasFDerivAt.const_add _
  exact h.fderiv

/-- The differential of the flat disc is injective at every point. -/
theorem fderiv_flatDisc_injective (c : ℝ) (w : ℂ) :
    Function.Injective (fderiv ℝ (flatDisc c) w) := by
  rw [fderiv_flatDisc]
  exact flatPlane_injective

/-- The boundary of the flat disc with centre `(c, 0, 0)` is the round circle `Knot.xyCircle c`. -/
theorem flatDisc_exp (c t : ℝ) :
    flatDisc c (Complex.exp (t * Complex.I)) = Knot.xyCircle c t := by
  rw [flatDisc_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The flat disc is a smooth map into `ℝ³` as a manifold. -/
theorem contMDiff_flatDisc (c : ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (flatDisc c) :=
  (contDiff_flatDisc c).contMDiff

/-- The differential of the flat disc is injective. -/
theorem mfderiv_flatDisc_injective (c : ℝ) (w : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (flatDisc c) w) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_flatDisc_injective c w

/-- A point of the closed flat unit disc with centre `(c, 0, 0)` does not lie on the round circle
with centre `(c', 0, 0)` when the centres are at distance more than `2`. -/
theorem flatDisc_ne_xyCircle {c c' : ℝ} (h : 2 < |c - c'|) {w : ℂ} (hw : ‖w‖ ≤ 1) (t : ℝ) :
    flatDisc c w ≠ Knot.xyCircle c' t := by
  intro heq
  rw [flatDisc_apply] at heq
  have h0 := congrFun (congrArg (⇑) heq) 0
  simp [Knot.xyCircle] at h0
  have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have : c - c' = Real.cos t - w.re := by linarith
  rw [this] at h
  have := abs_sub (Real.cos t) w.re
  linarith

/-- Each circle of the standard trivial link with `n` components is the boundary of a flat disc,
smoothly embedded, that the other circles do not meet. -/
theorem exists_disc_unlinkCurve (n : ℕ) (k : Fin n) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
      Set.InjOn d (Metric.closedBall 0 1) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w)) ∧
      (∀ t : ℝ, d (Complex.exp (t * Complex.I)) = Knot.unlinkCurve k t) ∧
      ∀ j : Fin n, j ≠ k → ∀ t, Knot.unlinkCurve j t ∉ d '' Metric.closedBall 0 1 := by
  refine ⟨flatDisc (3 * ((k : ℕ) : ℝ)), contMDiff_flatDisc _, (flatDisc_injective _).injOn,
    fun w _ => mfderiv_flatDisc_injective _ w, fun t => flatDisc_exp _ t, ?_⟩
  rintro j hjk t ⟨w, hw, hwt⟩
  have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
  have h3 : (2 : ℝ) < |3 * ((k : ℕ) : ℝ) - 3 * ((j : ℕ) : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h' : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
  exact flatDisc_ne_xyCircle h3 (by simpa using hw) t hwt

/-! ### A singular disc bounded by the trefoil

Every knot bounds a singular disc.  For the trefoil `Knot.trefoilCurve` on a torus of revolution
there is a polynomial one: it is smooth and restricts to the trefoil on the unit circle, but it
is not an embedding of the closed unit disc, the trefoil being knotted. -/

/-- A singular disc bounded by the trefoil: the polynomial map
`w ↦ ((2 + Re w³) Re w², (2 + Re w³) Im w², Im w³)` of the plane `ℂ` to `ℝ³`.  On the unit circle
it is the trefoil curve; it is not an embedding of the unit disc. -/
noncomputable def trefoilDisc (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + (w ^ 3).re) * (w ^ 2).re, (2 + (w ^ 3).re) * (w ^ 2).im, (w ^ 3).im]

/-- The singular disc bounded by the trefoil is smooth. -/
theorem contDiff_trefoilDisc : ContDiff ℝ ∞ trefoilDisc := by
  have h2 : ContDiff ℝ ∞ fun w : ℂ => w ^ 2 := contDiff_id.pow 2
  have h3 : ContDiff ℝ ∞ fun w : ℂ => w ^ 3 := contDiff_id.pow 3
  have hre3 : ContDiff ℝ ∞ fun w : ℂ => (w ^ 3).re := Complex.reCLM.contDiff.comp h3
  have him3 : ContDiff ℝ ∞ fun w : ℂ => (w ^ 3).im := Complex.imCLM.contDiff.comp h3
  have hre2 : ContDiff ℝ ∞ fun w : ℂ => (w ^ 2).re := Complex.reCLM.contDiff.comp h2
  have him2 : ContDiff ℝ ∞ fun w : ℂ => (w ^ 2).im := Complex.imCLM.contDiff.comp h2
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add hre3).mul hre2
  · exact (contDiff_const.add hre3).mul him2
  · exact him3

/-- On the unit circle the singular disc is the trefoil curve. -/
theorem trefoilDisc_exp (t : ℝ) :
    trefoilDisc (Complex.exp (t * Complex.I)) = Knot.trefoilCurve t := by
  have h2 : Complex.exp (t * Complex.I) ^ 2 = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (t * Complex.I) ^ 3 = Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold trefoilDisc Knot.trefoilCurve
  rw [h2, h3, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end Kirby
