/-
Framed links of Euclidean 3-space carried to the 3-sphere by the inverse stereographic projection.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Carrying a framed link of `ℝ³` to the 3-sphere

The differential of the inverse stereographic projection carries the velocity of a link of `ℝ³` to
the velocity of its image, and a nowhere tangent field to a nowhere tangent field.

## Main results

* `Published3.FramedLink.smul_mfderiv_toSphere`: the velocity of the image of a link.
* `Published3.FramedLink.exists_sphere_parametrization`: the carried directions and framing vectors
  are those of a parametrised link of the 3-sphere with a nowhere tangent field.
* `Published3.FramedLink.sphereVector`: a tangent vector of the 3-sphere as a vector of `ℝ⁴`, and
  the values of the differential of the inverse stereographic projection in `ℝ⁴`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.FramedLink

variable {n : ℕ}

/-- The multiples of the velocity of the image of a link in the 3-sphere are the images of those of
the velocity of the link, under the differential of the inverse stereographic projection. -/
theorem smul_mfderiv_toSphere (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t a : ℝ) : a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t) (a • deriv (L i) t) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv (L i t) :=
    (Knot.contMDiff_stereoInv.mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (L i) t :=
    ((L.contMDiff i).mdifferentiable (by simp)) _
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ L i) t =
      (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t) :=
    mfderiv_comp t h1 h2
  have h4 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      deriv (L i) t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (f := L i)
  have h5 : L.toSphere i = Knot.stereoInv ∘ L i := rfl
  rw [h5, h3, ← h4]
  exact ((mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t)).map_smul a _).symm

/-- A smooth field along a smooth curve of `ℝ³` is a smooth curve in the tangent bundle. -/
theorem contMDiff_field {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hv : ContDiff ℝ ∞ v) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞
      fun t => (⟨γ t, v t⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun t =>
  Bundle.contMDiffAt_totalSpace.2 ⟨hγ.contMDiff t, by simpa using hv.contMDiff t⟩

/-- Equal vectors at equal points of `ℝ³` have equal images in the tangent bundle of the
3-sphere. -/
theorem tangentMap_stereoInv_congr {x x' v v' : EuclideanSpace ℝ (Fin 3)} (hx : x = x')
    (hv : v = v') : tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, v⟩ =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x', v'⟩ := by
  subst hx hv
  rfl

/-- The directions and the framing vectors of a framed link of `ℝ³`, carried to the 3-sphere by
the differential of the inverse stereographic projection, are those of a parametrised link with a
smooth nowhere tangent field. -/
theorem exists_sphere_parametrization (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (m : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (ν : Fin m → ℝ → TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (ν i)) ∧
      (∀ i, Function.Periodic (ν i) (2 * Real.pi)) ∧
      (∀ i t, (ν i t).proj = K i t) ∧
      (∀ i t (c : ℝ), ν i t ≠ ⟨K i t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)⟩) ∧
      {w | ∃ i t, ∃ a : ℝ, 0 < a ∧ w = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
          ⟨L.toFun i t, a • deriv (L.toFun i) t⟩} =
        {w | ∃ i t, ∃ a : ℝ, 0 < a ∧ w = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)⟩} ∧
      {w | ∃ i t, w = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨L.toFun i t, L.framing i t⟩} =
        {w | ∃ i t, w = ν i t} := by
  refine ⟨n, L.toLink.toSphere, fun i t => tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    ⟨L.toFun i t, L.framing i t⟩, fun i => ?_, fun i t => ?_, fun i t => rfl, fun i t c hc => ?_,
    ?_, rfl⟩
  · exact (Knot.contMDiff_stereoInv.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_field (L.toLink.contDiff i) (L.contDiff_framing i))
  · exact tangentMap_stereoInv_congr (L.toLink.periodic i t) (L.periodic_framing i t)
  · rw [smul_mfderiv_toSphere] at hc
    exact L.not_tangent i t c (Knot.mfderiv_stereoInv_injective _ (Bundle.TotalSpace.mk_inj.1 hc))
  · simp only [smul_mfderiv_toSphere]
    rfl

/-- A tangent vector of the 3-sphere as a vector of `ℝ⁴`. -/
def sphereVector (w : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
    w.proj w.2

/-- **The field in coordinates**: in `ℝ⁴` the framing vectors of the image are the images of those
of `L` under the derivative of the map `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem sphereVector_tangentMap (x v : EuclideanSpace ℝ (Fin 3)) :
    sphereVector (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, v⟩) =
      fderiv ℝ (fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) x v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp x (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp) (x := Knot.stereoInv x))
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

/-- The velocity of the plane circle becomes the velocity of the great circle
`(cos t, sin t, 0, 0)`. -/
theorem sphereVector_deriv_unknotCurve (t a : ℝ) :
    sphereVector (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
      ⟨Knot.unknotCurve t, a • deriv Knot.unknotCurve t⟩) =
      a • !₂[-Real.sin t, Real.cos t, 0, 0] := by
  have h1 := (((Knot.contDiff_coe_stereoInv.differentiable (by simp))
    (Knot.unknotCurve t)).hasFDerivAt).comp_hasDerivAt t (Knot.hasDerivAt_unknotCurve t)
  have h2 : (fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) ∘ Knot.unknotCurve =
      fun s => !₂[Real.cos s, Real.sin s, 0, 0] := by
    funext s
    have hn : ‖Knot.unknotCurve s‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_three]
      simp [Knot.unknotCurve]
    rw [Function.comp_apply, Knot.stereoInv_of_norm_eq_one hn]
    simp [Knot.unknotCurve]
  have h3 : HasDerivAt (fun s => (!₂[Real.cos s, Real.sin s, 0, 0] : EuclideanSpace ℝ (Fin 4)))
      !₂[-Real.sin t, Real.cos t, 0, 0] t := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro j
    fin_cases j
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
  rw [h2] at h1
  rw [sphereVector_tangentMap, map_smul, (Knot.hasDerivAt_unknotCurve t).deriv, h1.unique h3]

end Published3.FramedLink

end
