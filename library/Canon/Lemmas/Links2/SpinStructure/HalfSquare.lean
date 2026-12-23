/-
An immersion of the punctured plane that turns the frames.
-/
import Canon.Lemmas.Links2.SpinStructure.PuncturedPlane
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.RingTheory.Complex

/-!
# The square map of the punctured plane

The map `z ↦ z² / 2` is an immersion of the punctured plane in the plane.  Its derivative at `z` is
the multiplication by `z`, so that it turns the frames once around along the unit circle.

## Main definitions and results

* `Published2.SpinStructure.halfSquare`: the map `z ↦ z² / 2`.
* `Published2.SpinStructure.preserves_halfSquare`: it preserves the orientation.
* `Published2.SpinStructure.differential_halfSquare`: it turns a frame once around.
-/

open scoped Manifold
open Module Manifold Published2.OrientedFrames

noncomputable section

namespace Published2.SpinStructure

/-- The map `z ↦ z² / 2` of the punctured plane to the plane. -/
def halfSquare (x : puncturedPlane) : ℂ := (x : ℂ) ^ 2 / 2

/-- The derivative of `z ↦ z² / 2` at `z` is the multiplication by `z`. -/
theorem hasFDerivAt_sq_div_two (x : ℂ) :
    HasFDerivAt (fun z : ℂ => z ^ 2 / 2) (ContinuousLinearMap.mul ℝ ℂ x) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2 / 2) x x := by
    have h2 := (hasDerivAt_pow 2 x).div_const 2
    simpa using h2
  have h3 := h1.complexToReal_fderiv
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- The map `z ↦ z² / 2` preserves every orientation of the plane at points that are not zero. -/
theorem preservesAt_sq_div_two (w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) {x : ℂ}
    (hx : x ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (fun z : ℂ => z ^ 2 / 2) x := by
  let A : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (LinearMap.mulLeft ℝ x)
    ⟨mul_right_injective₀ hx, fun v => ⟨x⁻¹ * v, mul_inv_cancel_left₀ hx v⟩⟩
  have hA : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) := by
    have h1 : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = Algebra.norm ℝ x := rfl
    rw [h1, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 hx
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_sq_div_two x).fderiv]
    rfl
  · refine (Orientation.reindex_finCongr_self _ _).trans ?_
    exact (_root_.Orientation.map_eq_iff_det_pos w A (Fintype.card_fin _)).2 hA

/-- The map `z ↦ z² / 2` is continuously differentiable. -/
theorem contMDiff_halfSquare : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 halfSquare :=
  ((contDiff_id.pow 2).div_const 2 : ContDiff ℝ 1 fun z : ℂ => z ^ 2 / 2).contMDiff.comp
    contMDiff_subtype_val

/-- The map `z ↦ z² / 2` of the punctured plane to the plane preserves the orientation. -/
theorem preserves_halfSquare (w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (ManifoldOrientation.restrict (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) halfSquare := fun x =>
  (preservesAt_sq_div_two w x.2).comp (ManifoldOrientation.preserves_restrict _ _ x)
    (hasFDerivAt_sq_div_two x).differentiableAt.mdifferentiableAt
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)

/-- The differential of `z ↦ z² / 2` at `x` multiplies the vectors of a frame by `x`. -/
theorem vec_differential_halfSquare {w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))}
    (p : OrientedFrameBundle (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)) (i : Fin (finrank ℝ ℂ)) :
    ((differential (preserves_halfSquare w) contMDiff_halfSquare rfl p).vec i : ℂ) =
      ContinuousLinearMap.mul ℝ ℂ p.1.1 ((differential (ManifoldOrientation.preserves_restrict
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane) contMDiff_subtype_val
          rfl p).vec i) := by
  have h1 := OrientedFrameBundle.vec_pushMap (hf := preserves_halfSquare w)
    (hc := contMDiff_halfSquare) (h := rfl) p i
  have h2 := OrientedFrameBundle.vec_pushMap (hf := ManifoldOrientation.preserves_restrict
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)
    (hc := contMDiff_subtype_val) (h := rfl) p i
  refine h1.trans (Eq.trans ?_ (congrArg (fun v : ℂ => (p.1.1 : ℂ) * v) h2).symm)
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((fun z : ℂ => z ^ 2 / 2) ∘ (Subtype.val : puncturedPlane → ℂ))
      p.1.1 = _ := mfderiv_comp p.1.1
        (hasFDerivAt_sq_div_two p.1.1).differentiableAt.mdifferentiableAt
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
  refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L (p.vec (Fin.cast rfl i))) h3).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_sq_div_two _).fderiv]
  rfl

/-- An orientation of the plane with a frame of the vectors `1` and `i`. -/
theorem exists_orientation_frame :
    ∃ (w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))
      (q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)) (i j : Fin (finrank ℝ ℂ)),
      i ≠ j ∧ q.vec i = (1 : ℂ) ∧ q.vec j = Complex.I := by
  let b : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ :=
    Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  refine ⟨b.orientation, ⟨((0 : ℂ), fun i => ⟨0, b i⟩), b, rfl, fun _ => rfl⟩,
    finCongr Complex.finrank_real_complex.symm 0, finCongr Complex.finrank_real_complex.symm 1,
    fun h => absurd ((finCongr _).injective h) (by decide), ?_, ?_⟩
  · change b _ = 1
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Complex.coe_basisOneI]
    rfl
  · change b _ = Complex.I
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Complex.coe_basisOneI]
    rfl

/-- Along the unit circle, the differential of `z ↦ z² / 2` turns the frame of the vectors `1` and
`i` once around. -/
theorem differential_halfSquare {w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))}
    {q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)} {i j : Fin (finrank ℝ ℂ)}
    (h : i ≠ j) (hi : q.vec i = (1 : ℂ)) (hj : q.vec j = Complex.I) {z : Circle}
    {p : OrientedFrameBundle (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)}
    (hp : differential (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val rfl p =
      constantFraming q (unitCircle z)) :
    differential (preserves_halfSquare w) contMDiff_halfSquare rfl p =
      OrientedFrameBundle.rotationLoop (constantFraming q (halfSquare (unitCircle z))) i j h z := by
  have hx : p.1.1 = unitCircle z := Subtype.ext (congrArg (fun r => r.1.1) hp)
  refine OrientedFrameBundle.ext_vec (congrArg halfSquare hx) fun m => ?_
  refine (vec_differential_halfSquare p m).trans ?_
  rw [hp, hx]
  have hm : m = i ∨ m = j := by
    have h2 := Complex.finrank_real_complex
    have := m.2; have := i.2; have := j.2
    have h3 : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    rcases (by omega : (m : ℕ) = i ∨ (m : ℕ) = j) with e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext e)
  have key : ∀ a b : ℂ, a = 1 → b = Complex.I →
      (z : ℂ) * a = (z : ℂ).re • a + (z : ℂ).im • b ∧
        (z : ℂ) * b = -(z : ℂ).im • a + (z : ℂ).re • b := by
    rintro a b rfl rfl
    exact ⟨Complex.ext (by simp) (by simp), Complex.ext (by simp) (by simp)⟩
  rcases hm with rfl | rfl
  · exact (key _ _ hi hj).1.trans (OrientedFrameBundle.rotatedVec_left
      (constantFraming q (halfSquare (unitCircle z))) m j z).symm
  · exact (key _ _ hi hj).2.trans (OrientedFrameBundle.rotatedVec_right
      (constantFraming q (halfSquare (unitCircle z))) h z).symm

end Published2.SpinStructure
