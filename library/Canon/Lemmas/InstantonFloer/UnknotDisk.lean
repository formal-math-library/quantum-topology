/-
The flat meridian disk of the standard unknot of `ℝ³`.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.InstantonFloer.MeridianFrame

/-!
# The flat meridian disk of the unknot

The unknot of `ℝ³` is the circle `t ↦ (cos t, sin t, 0)`.  The flat unit disk around its point
`(1, 0, 0)` in the plane `y = 0` is a meridian disk, with normal vector `(1, 0, 0)`.

## Main results

* `SingularInstanton.unknotDisk`: the disk `w ↦ (1 + Re w, 0, Im w)`.
* `SingularInstanton.unknotDisk_arcLink_link`: its link is the Hopf link.
* `SingularInstanton.frame_unknotDisk`, `SingularInstanton.det_frame_unknotDisk`: its frame is
  `(1, 0, 0), (0, 0, 1), (0, 1, 0)`, with determinant `-1`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace SingularInstanton

/-- The flat unit disk around `(1, 0, 0)` in the plane `y = 0` of `ℝ³`. -/
def unknotFlat (w : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[1 + w.re, 0, w.im]

/-- The flat disk around `(1, 0, 0)` is the standard disk of the unit ball, scaled by `4` and
taken in the opposite direction. -/
theorem unknotFlat_eq : unknotFlat = ((4 : ℝ) • ballDisk) ∘ Complex.conjCLE := by
  funext w
  ext i
  fin_cases i <;> simp [unknotFlat, ballDisk] <;> ring

/-- The values of the derivative of the flat disk around `(1, 0, 0)`: it is
`u ↦ (Re u, 0, Im u)` at every point. -/
theorem fderiv_unknotFlat_apply (w u : ℂ) : fderiv ℝ unknotFlat w u = !₂[u.re, 0, u.im] := by
  have h : HasFDerivAt unknotFlat
      (((4 : ℝ) • ballDiskLinear).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
    rw [unknotFlat_eq]
    exact ((hasFDerivAt_ballDisk _).const_smul 4).comp w
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  rw [h.fderiv]
  ext i
  fin_cases i <;> simp [ballDiskLinear_apply] <;> ring

/-- The flat disk around `(1, 0, 0)` is smooth. -/
theorem contDiff_unknotFlat : ContDiff ℝ ∞ unknotFlat := by
  rw [unknotFlat_eq]
  exact (contDiff_ballDisk.const_smul (4 : ℝ)).comp Complex.conjCLE.contDiff

/-- The flat disk around `(1, 0, 0)` is injective. -/
theorem unknotFlat_injective : Function.Injective unknotFlat := by
  intro w w' h
  have h0 : 1 + w.re = 1 + w'.re := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h2 : w.im = w'.im := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  exact Complex.ext (by linarith) h2

/-- The velocity of the unknot at its point `(1, 0, 0)` is `(0, 1, 0)`. -/
theorem deriv_unknot_zero :
    deriv (Knot.unknot 0) 0 = (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
  have h : deriv (Knot.unknot 0) 0 = !₂[-Real.sin 0, Real.cos 0, 0] :=
    (Knot.hasDerivAt_unknotCurve 0).deriv
  rw [h, Real.sin_zero, Real.cos_zero, neg_zero]

/-- The vector `(1, 0, 0)` as a tangent vector of `ℝ³` at the point `(1, 0, 0)` of the unknot: it
points away from the centre of the unknot. -/
def unknotNormal : TangentSpace (𝓡 3) (Knot.unknot 0 0) :=
  (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))

/-- The flat disk `w ↦ (1 + Re w, 0, Im w)` as a meridian disk of the unknot of `ℝ³` at its point
`(1, 0, 0)`, with normal vector `(1, 0, 0)`. -/
def unknotDisk : MeridianDisk Knot.unknot 0 0 unknotNormal :=
  MeridianDisk.ofContDiff Knot.unknot 0 0 unknotFlat contDiff_unknotFlat
    (fun w _ u u' h => by
      rw [fderiv_unknotFlat_apply, fderiv_unknotFlat_apply] at h
      have h0 : u.re = u'.re := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h2 : u.im = u'.im := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      exact Complex.ext h0 h2)
    (fun _ _ _ _ h => unknotFlat_injective h)
    (by
      show unknotFlat 0 = Knot.unknotCurve 0
      ext i
      fin_cases i <;> simp [unknotFlat, Knot.unknotCurve])
    (fun w hw j s h => by
      have h0 : 1 + w.re = Real.cos s := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 : (0 : ℝ) = Real.sin s := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      have h2 : w.im = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      have h3 := Real.sin_sq_add_cos_sq s
      rw [← h1, ← h0] at h3
      have h4 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        have h5 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        rw [Complex.sq_norm, Complex.normSq_apply] at h5
        nlinarith
      have h6 : w.re = 0 := by nlinarith
      exact Complex.ext h6 h2)
    (fun w h => by
      rw [fderiv_unknotFlat_apply, deriv_unknot_zero] at h
      have h1 : (0 : ℝ) = 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      norm_num at h1)
    unknotNormal
    (by
      rw [fderiv_unknotFlat_apply]
      show (!₂[(1 : ℂ).re, 0, (1 : ℂ).im] : EuclideanSpace ℝ (Fin 3)) = !₂[1, 0, 0]
      simp)

/-- The points of the flat meridian disk of the unknot. -/
theorem unknotDisk_apply (w : ℂ) : unknotDisk w = !₂[1 + w.re, 0, w.im] := rfl

/-- The link `K ⊔ L` of the flat meridian disk of the unknot is the Hopf link: the new circle is
`θ ↦ (1 + cos θ, 0, sin θ)`. -/
theorem unknotDisk_arcLink_link : unknotDisk.arcLink.link = Knot.hopfLink := by
  refine Knot.Link.ext fun j θ => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [MeridianDisk.arcLink_link_last]
    show unknotFlat (Complex.exp (θ * Complex.I)) = Knot.hopfCurve 1 θ
    ext k
    fin_cases k <;>
      simp [unknotFlat, Knot.hopfCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rw [MeridianDisk.arcLink_link_castSucc]
    fin_cases j'
    show Knot.unknotCurve θ = Knot.hopfCurve 0 θ
    rw [Knot.hopfCurve_zero]

/-- The frame of the flat meridian disk of the unknot: `(1, 0, 0)`, `(0, 0, 1)` and the velocity
`(0, 1, 0)` of the unknot. -/
theorem frame_unknotDisk :
    unknotDisk.frame = ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 0, 1], !₂[0, 1, 0]] := by
  rw [MeridianDisk.frame_eq_fderiv]
  have h1 : fderiv ℝ unknotDisk 0 (1 : ℂ) = (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (fderiv_unknotFlat_apply 0 1).trans ?_
    simp
  have h2 : fderiv ℝ unknotDisk 0 Complex.I = (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
    refine (fderiv_unknotFlat_apply 0 Complex.I).trans ?_
    simp
  rw [h1, h2, deriv_unknot_zero]

/-- The determinant of the frame of the flat meridian disk of the unknot is `-1`: the frame is
not positive for the standard orientation of `ℝ³`. -/
theorem det_frame_unknotDisk :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det unknotDisk.frame = -1 := by
  refine (congrArg (fun u : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u) frame_unknotDisk).trans ?_
  rw [det_basisFun_three]
  simp

end SingularInstanton
