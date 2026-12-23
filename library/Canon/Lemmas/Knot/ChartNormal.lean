/-
The unit normal that a flattening chart gives to a surface of Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertNormal
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Instances.Sign

/-!
# The unit normal of a flattening chart

A chart `φ` of the smooth structure of `ℝ³` that carries a piece of a surface into the coordinate
plane `y₀ = 0` gives the surface a unit normal on the domain of the chart: the normalised
gradient of the first coordinate `φ₀` of the chart.  It is multiplied by the sign of the Jacobian
determinant of the chart, so that the normal only depends on the parametrisation of the surface
by the plane, up to the orientation of that parametrisation.

## Main definitions

* `Knot.IsUnitNormal S ν`: the field `ν` is a continuous field of unit normals along the set `S`:
  the three clauses on the normal field in `Knot.IsOrientedSpan`.
* `Knot.chartNormal φ q`: the unit normal of the chart `φ` at the point `q`.

## Main results

* `Knot.norm_chartNormal`, `Knot.continuousOn_chartNormal`: on the domain of a chart of the
  smooth structure the normal has length one and is continuous.
* `Knot.inner_chartNormal_eq_zero`: if the chart carries the part of `S` in its domain into the
  plane `y₀ = 0`, its normal is orthogonal to the velocity of every curve that stays in `S`.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Knot

/-- `ν` is a continuous field of unit normals along the set `S` of `ℝ³`: it is continuous on
`S`, of length one at the points of `S`, and orthogonal to the velocity of every curve that
starts in `S` and stays in `S`.  These are the three clauses on the normal field of
`Knot.IsOrientedSpan`. -/
structure IsUnitNormal (S : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  continuousOn : ContinuousOn ν S
  norm_eq_one : ∀ p ∈ S, ‖ν p‖ = 1
  inner_eq_zero : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
    (∀ s, 0 ≤ s → γ s ∈ S) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0

/-- A field of unit normals along a set is one along every subset. -/
theorem IsUnitNormal.mono {S T : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsUnitNormal T ν)
    (hST : S ⊆ T) : IsUnitNormal S ν :=
  ⟨h.continuousOn.mono hST, fun p hp => h.norm_eq_one p (hST hp),
    fun γ w hγ hw => h.inner_eq_zero γ w (fun s hs => hST (hγ s hs)) hw⟩

/-- The unit normal that a chart `φ` of `ℝ³` gives, at a point `q` of its domain, to the surface
`φ₀ = const` through `q`: the normalised gradient of the first coordinate of `φ`, multiplied by
the sign of the Jacobian determinant of `φ` at `q`. -/
def chartNormal
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (SignType.sign (fderiv ℝ φ q).det : ℝ) •
    (‖gradient (fun x => φ x 0) q‖⁻¹ • gradient (fun x => φ x 0) q)

variable {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- The Jacobian determinant of a chart of the smooth structure of `ℝ³` does not vanish. -/
theorem det_fderiv_chart_ne_zero
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ φ.source) : (fderiv ℝ φ q).det ≠ 0 := by
  have h : (fderiv ℝ φ.symm (φ q)).comp (fderiv ℝ φ q) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearMap.ext fun x => fderiv_chart_symm_comp hφ hq x
  have h2 : (fderiv ℝ φ.symm (φ q)).det * (fderiv ℝ φ q).det = 1 := by
    have := congrArg ContinuousLinearMap.det h
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
  exact right_ne_zero_of_mul_eq_one h2

/-- The first coordinate of a chart of `ℝ³` and its derivative. -/
theorem hasFDerivAt_chart_zero
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ φ.source) :
    HasFDerivAt (fun x => φ x 0)
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (fderiv ℝ φ q)) q :=
  (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q
    (differentiableAt_chart hφ hq).hasFDerivAt

/-- The gradient of the first coordinate of a chart pairs with a vector as the first coordinate
of the image of the vector under the derivative of the chart. -/
theorem inner_gradient_chart_zero
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ φ.source) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (gradient (fun x => φ x 0) q) w = fderiv ℝ φ q w 0 := by
  rw [gradient, (hasFDerivAt_chart_zero hφ hq).fderiv, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The gradient of the first coordinate of a chart of `ℝ³` does not vanish. -/
theorem gradient_chart_zero_ne_zero
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ φ.source) : gradient (fun x => φ x 0) q ≠ 0 := by
  intro h
  have h1 := inner_gradient_chart_zero hφ hq
    (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  rw [h, inner_zero_left, fderiv_chart_comp_symm hφ hq] at h1
  simp at h1

/-- The normal of a chart has length one on the domain of the chart. -/
theorem norm_chartNormal
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ φ.source) : ‖chartNormal φ q‖ = 1 := by
  have h1 := det_fderiv_chart_ne_zero hφ hq
  have h2 : ‖gradient (fun x => φ x 0) q‖ ≠ 0 :=
    norm_ne_zero_iff.2 (gradient_chart_zero_ne_zero hφ hq)
  have h3 : |(SignType.sign (fderiv ℝ φ q).det : ℝ)| = 1 := by
    rcases lt_or_gt_of_ne h1 with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  rw [chartNormal, norm_smul, norm_smul, Real.norm_eq_abs, h3, norm_inv, norm_norm,
    inv_mul_cancel₀ h2, one_mul]

/-- The derivative of a chart of the smooth structure of `ℝ³` is continuous on its domain. -/
theorem continuousOn_fderiv_chart
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) :
    ContinuousOn (fderiv ℝ φ) φ.source := by
  have h := contMDiffOn_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h
  exact h.continuousOn_fderiv_of_isOpen φ.open_source (by simp)

/-- The normal of a chart of the smooth structure of `ℝ³` is continuous on the domain of the
chart. -/
theorem continuousOn_chartNormal
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) :
    ContinuousOn (chartNormal φ) φ.source := by
  have hD := continuousOn_fderiv_chart hφ
  have hgrad : ContinuousOn (fun q => gradient (fun x => φ x 0) q) φ.source := by
    have h : ∀ q ∈ φ.source, gradient (fun x => φ x 0) q =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
          ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
            (fderiv ℝ φ q)) := fun q hq => by
      rw [gradient, (hasFDerivAt_chart_zero hφ hq).fderiv]
    refine ContinuousOn.congr ?_ h
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ
        (EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).continuous.comp_continuousOn hD)
  have hsign : ContinuousOn (fun q => (SignType.sign (fderiv ℝ φ q).det : ℝ)) φ.source := by
    intro q hq
    have h1 : ContinuousWithinAt (fun q => (fderiv ℝ φ q).det) φ.source q :=
      ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt (hD q hq)
    have h2 : ContinuousWithinAt (SignType.sign ∘ fun q => (fderiv ℝ φ q).det) φ.source q :=
      ContinuousAt.comp_continuousWithinAt
        (continuousAt_sign_of_ne_zero (det_fderiv_chart_ne_zero hφ hq)) h1
    exact ContinuousAt.comp_continuousWithinAt (g := fun s : SignType => (s : ℝ))
      (continuous_of_discreteTopology.continuousAt) h2
  have hinv : ContinuousOn (fun q => ‖gradient (fun x => φ x 0) q‖⁻¹) φ.source :=
    (hgrad.norm).inv₀ fun q hq => norm_ne_zero_iff.2 (gradient_chart_zero_ne_zero hφ hq)
  exact hsign.smul (hinv.smul hgrad)

/-- If a chart carries the part of `S` in its domain into the plane `y₀ = 0` (a flattening
chart of a surface, or of a surface with edge), its normal is orthogonal to the velocity of
every curve that starts in the domain and stays in `S`. -/
theorem inner_chartNormal_eq_zero
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : φ '' (φ.source ∩ S) ⊆ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ S) (h0 : γ 0 ∈ φ.source)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) : inner ℝ (chartNormal φ (γ 0)) w = 0 := by
  have h1 : HasDerivWithinAt (fun s => φ (γ s) 0) (fderiv ℝ φ (γ 0) w 0) (Ici 0) 0 :=
    (hasFDerivAt_chart_zero hφ h0).comp_hasDerivWithinAt (0 : ℝ) hw
  have h2 : (fun s => φ (γ s) 0) =ᶠ[𝓝[Ici 0] 0] fun _ => (0 : ℝ) := by
    have hmem : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), γ s ∈ φ.source :=
      hw.continuousWithinAt.preimage_mem_nhdsWithin (φ.open_source.mem_nhds h0)
    filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs0
    exact hS (mem_image_of_mem φ ⟨hs, hγ s hs0⟩)
  have h3 : HasDerivWithinAt (fun s => φ (γ s) 0) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq h2
      (by simpa using hS (mem_image_of_mem φ ⟨h0, hγ 0 le_rfl⟩))
  have h4 : fderiv ℝ φ (γ 0) w 0 = 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h3
  rw [chartNormal, inner_smul_left, inner_smul_left, inner_gradient_chart_zero hφ h0, h4]
  simp

end Knot
