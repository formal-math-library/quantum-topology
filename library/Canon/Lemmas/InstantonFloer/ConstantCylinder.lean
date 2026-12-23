/-
Families of cylinder functions that are constant.
-/
import Canon.InstantonFloer.Closed.Perturbation

/-!
# Constant cylinder functions

* `InstantonFloer.Closed.PerturbationFamily.ofConstant`: cylinder data whose functions are
  constants `c i`, with gradient zero and weights at least `|c i|`, form a family of perturbations.
* `InstantonFloer.Closed.sobolevNorm_zero`: the zero form has all `L^p_m` norms zero.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

omit [MeasurableSpace M] [BorelSpace M] in
/-- All derivatives along the frame of the zero function are zero. -/
theorem OrientedFrame.iteratedDeriv_zero_fun (w : List (Fin 3)) :
    e.iteratedDeriv w (0 : M → ℍ[ℝ]) = 0 := by
  induction w with
  | nil => rfl
  | cons c v ih =>
    change e.deriv c (e.iteratedDeriv v 0) = 0
    rw [ih]
    funext y
    simp [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def]
    rfl

/-- The zero form has every `L^p_m` norm zero, for `p ≠ 0`. -/
theorem sobolevNorm_zero (m : ℕ) {p : ℝ} (hp : p ≠ 0) :
    sobolevNorm e m p (0 : Form M) = 0 := by
  simp [sobolevNorm, e.iteratedDeriv_zero_fun, Real.zero_rpow hp,
    Real.zero_rpow (inv_ne_zero hp)]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of a constant map with value zero vanish. -/
theorem derivAlong_const_zero (j : ℕ) (A b : Form M) :
    derivAlong (fun _ => (0 : Form M)) j A b = 0 := by
  funext a x
  simp [derivAlong]

/-- Cylinder data with constant functions `c i`, gradient zero and weights at least `|c i|`. -/
def PerturbationFamily.ofConstant [CompactSpace M] (data : ℕ → CylinderData M) (c w : ℕ → ℝ)
    (hc : ∀ i A, (data i).eval e A = c i) (hw : ∀ i, 0 < w i) (hcw : ∀ i, |c i| ≤ w i) :
    PerturbationFamily e where
  data := data
  weight := w
  grad _ _ := 0
  compactSpace := inferInstance
  weight_pos := hw
  isGradient i A _ := ⟨fun _ => ⟨contMDiff_const, fun _ => by simp⟩, fun b _ _ => by
    simp only [hc]
    simpa [l2Inner] using hasDerivAt_const (0 : ℝ) (c i)⟩
  smooth i n A b _ _ := ⟨by simp only [hc]; exact contDiff_const, fun _ => contMDiff_const⟩
  bound_eval j := ⟨1, fun i A b _ _ _ => by
    simp only [hc, iteratedDeriv_const, one_mul]
    split_ifs with h
    · exact hcw i
    · simpa using (hw i).le⟩
  bound_grad_smooth j m := ⟨0, fun i A b R _ _ _ _ _ => by
    rw [derivAlong_const_zero]
    intro v _ a x
    simp [e.iteratedDeriv_zero_fun]⟩
  bound_grad_sobolev j m p hp _ := ⟨0, fun i A b _ _ _ => by
    rw [derivAlong_const_zero, sobolevNorm_zero e m (by positivity)]
    simp⟩
  lipschitz_grad := ⟨0, fun i p A A' hp _ _ => by
    rw [sub_self, sobolevNorm_zero e 0 (by linarith)]
    simp⟩

end InstantonFloer.Closed
