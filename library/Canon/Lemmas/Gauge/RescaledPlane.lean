import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Chart expressions of maps, and the plane with rescaled preferred charts

* `Manifold.eventually_mfderiv_comp_extChartAt_symm`: the chain rule that compares, near a chart
  point, the derivative of the inverse chart followed by a map with the derivative of the chart
  expression of the map followed by the inverse chart of the target.
* `RescaledPlane`: the plane with the atlas of the rescalings `q ↦ e^{p₁} q`, the rescaling by
  `e^{p₁}` being the preferred chart at `p`.  The preferred charts at different points differ, as
  they do on a sphere with its stereographic charts, and the chart at `p` has derivative `e^{p₁}`.
  `RescaledPlane.toPlane` is the smooth identification with the plane, with derivative
  `e^{-p₁}` at `p` (`RescaledPlane.mfderiv_toPlane`); the chart at `p` has derivative
  `e^{p₁ - z₁}` at `z` (`RescaledPlane.mfderiv_extChartAt`).
* `LieGroup.planeConstForm`: the closed one-form `dy` on the plane with values in the Lie algebra
  of `ℝˣ`.
* `Units.extDeriv_smul_const_apply`: `d(g L)(v, w) = dg(v) L(w) - dg(w) L(v)` for a function `g`
  and a constant one-form `L`; `Units.extDeriv_exp_neg_fst_smul_snd`,
  `Units.extDeriv_exp_neg_fst_sq_smul_snd`: the cases `g = e^{-x}` and `g = e^{-2x}` with `L = dy`
  at the origin.
-/

open scoped Manifold ContDiff Topology
open Set Filter

section ChartExpression

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H'' Y]

/-- Near the chart point of `x`, the points of the model space lie in the target of the chart at
`x` and are carried by a continuous map `φ` into the domain of the chart at `φ x`. -/
theorem Manifold.eventually_mem_extChartAt {φ : X → Y} (hφ : Continuous φ) (x : X) :
    ∀ᶠ y in 𝓝[range I'] (extChartAt I' x x), y ∈ (extChartAt I' x).target ∧
      φ ((extChartAt I' x).symm y) ∈ (extChartAt I'' (φ x)).source := by
  refine Filter.Eventually.and (extChartAt_target_mem_nhdsWithin x) ?_
  have h1 : ContinuousAt (φ ∘ (extChartAt I' x).symm) (extChartAt I' x x) :=
    ContinuousAt.comp (by rw [extChartAt_to_inv]; exact hφ.continuousAt)
      (continuousAt_extChartAt_symm x)
  have h2 : (extChartAt I'' (φ x)).source ∈
      𝓝 ((φ ∘ (extChartAt I' x).symm) (extChartAt I' x x)) := by
    rw [Function.comp_apply, extChartAt_to_inv]
    exact extChartAt_source_mem_nhds (φ x)
  exact nhdsWithin_le_nhds (h1 h2)

/-- The chain rule for a map `φ` between manifolds in the charts at `x` and at `φ x`.  Near the
chart point of `x`, the chart expression `F` of `φ` followed by the inverse chart at `φ x` is `φ`
after the inverse chart at `x`, and the derivatives agree: `dφ ∘ d(ψ⁻¹) = d(ψ'⁻¹) ∘ dF`. -/
theorem Manifold.eventually_mfderiv_comp_extChartAt_symm [IsManifold I' 1 X] [IsManifold I'' 1 Y]
    {φ : X → Y} (hφ : ContMDiff I' I'' 1 φ) (x : X) :
    ∀ᶠ y in 𝓝[range I'] (extChartAt I' x x),
      (extChartAt I'' (φ x)).symm (writtenInExtChartAt I' I'' x φ y) =
        φ ((extChartAt I' x).symm y) ∧
      ∀ u : E', (mfderiv I' I'' φ ((extChartAt I' x).symm y) : E' →L[ℝ] E'')
          (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y u) =
        (mfderivWithin 𝓘(ℝ, E'') I'' (extChartAt I'' (φ x)).symm (range I'')
          (writtenInExtChartAt I' I'' x φ y) : E'' →L[ℝ] E'')
          (fderivWithin ℝ (writtenInExtChartAt I' I'' x φ) (range I') y u) := by
  have h0 := Manifold.eventually_mem_extChartAt (I' := I') (I'' := I'') hφ.continuous x
  filter_upwards [h0, eventually_eventually_nhdsWithin.2 h0] with y hy hy'
  obtain ⟨hy1, hy2⟩ := hy
  have hyr : y ∈ range I' := extChartAt_target_subset_range x hy1
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E') (range I') y :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (I'.uniqueDiffOn y hyr)
  have hsymm : MDifferentiableWithinAt 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y :=
    mdifferentiableWithinAt_extChartAt_symm hy1
  have hφy : MDifferentiableAt I' I'' φ ((extChartAt I' x).symm y) :=
    hφ.mdifferentiable (by simp) _
  have e1 : mfderivWithin 𝓘(ℝ, E') I'' (φ ∘ (extChartAt I' x).symm) (range I') y =
      (mfderiv I' I'' φ ((extChartAt I' x).symm y)).comp
        (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y) :=
    mfderiv_comp_mfderivWithin y hφy hsymm hu
  have hFt : writtenInExtChartAt I' I'' x φ y ∈ (extChartAt I'' (φ x)).target :=
    (extChartAt I'' (φ x)).map_source hy2
  have hinv : (extChartAt I'' (φ x)).symm (writtenInExtChartAt I' I'' x φ y) =
      φ ((extChartAt I' x).symm y) := (extChartAt I'' (φ x)).left_inv hy2
  have hsymm' : MDifferentiableWithinAt 𝓘(ℝ, E'') I'' (extChartAt I'' (φ x)).symm (range I'')
      (writtenInExtChartAt I' I'' x φ y) := mdifferentiableWithinAt_extChartAt_symm hFt
  have hFd : MDifferentiableWithinAt 𝓘(ℝ, E') 𝓘(ℝ, E'') (writtenInExtChartAt I' I'' x φ)
      (range I') y :=
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I''])).comp_mdifferentiableWithinAt
      y (hφy.comp_mdifferentiableWithinAt y hsymm)
  have e2 : mfderivWithin 𝓘(ℝ, E') I'' (φ ∘ (extChartAt I' x).symm) (range I') y =
      mfderivWithin 𝓘(ℝ, E') I'' ((extChartAt I'' (φ x)).symm ∘ writtenInExtChartAt I' I'' x φ)
        (range I') y := by
    apply Filter.EventuallyEq.mfderivWithin_eq
    · filter_upwards [hy'] with y' hy'
      exact ((extChartAt I'' (φ x)).left_inv hy'.2).symm
    · exact hinv.symm
  have e3 : mfderivWithin 𝓘(ℝ, E') I'' ((extChartAt I'' (φ x)).symm ∘
        writtenInExtChartAt I' I'' x φ) (range I') y =
      (mfderivWithin 𝓘(ℝ, E'') I'' (extChartAt I'' (φ x)).symm (range I'')
        (writtenInExtChartAt I' I'' x φ y)).comp
        (mfderivWithin 𝓘(ℝ, E') 𝓘(ℝ, E'') (writtenInExtChartAt I' I'' x φ) (range I') y) :=
    mfderivWithin_comp y hsymm' hFd (fun y' _ ↦ mem_range_self _) hu
  have e4 := e1.symm.trans (e2.trans e3)
  rw [mfderivWithin_eq_fderivWithin] at e4
  exact ⟨hinv, fun u ↦ congrArg (fun L : E' →L[ℝ] E'' ↦ L u) e4⟩

end ChartExpression

/-- The plane with rescaled preferred charts: its points are those of `ℝ × ℝ`, its atlas consists
of the rescalings `q ↦ e^{p₁} q`, one for each point `p`, and the rescaling by `e^{p₁}` is the
preferred chart at `p`. -/
def RescaledPlane : Type := ℝ × ℝ

namespace RescaledPlane

/-- `RescaledPlane` carries the topology of the plane. -/
instance : TopologicalSpace RescaledPlane := inferInstanceAs (TopologicalSpace (ℝ × ℝ))

/-- The point of the plane that a point of the rescaled plane is. -/
def toPlane (p : RescaledPlane) : ℝ × ℝ := p

/-- The point of the rescaled plane that a point of the plane is. -/
def ofPlane (q : ℝ × ℝ) : RescaledPlane := q

/-- The point of the plane that `ofPlane q` is, is `q`. -/
@[simp] theorem toPlane_ofPlane (q : ℝ × ℝ) : toPlane (ofPlane q) = q := rfl

/-- The point of the rescaled plane that `toPlane p` is, is `p`. -/
@[simp] theorem ofPlane_toPlane (p : RescaledPlane) : ofPlane (toPlane p) = p := rfl

/-- The factor `e^{p₁}` of the preferred chart at `p`. -/
noncomputable def scale (p : RescaledPlane) : ℝ := Real.exp (toPlane p).1

/-- The factor of the preferred chart at a point of the rescaled plane is not zero. -/
theorem scale_ne_zero (p : RescaledPlane) : scale p ≠ 0 := Real.exp_ne_zero _

/-- The factor of the preferred chart at the point `ofPlane q` is the exponential of the first
coordinate of `q`. -/
theorem scale_ofPlane (q : ℝ × ℝ) : scale (ofPlane q) = Real.exp q.1 := rfl

/-- The rescaling by `e^{p₁}`, a chart of the plane. -/
noncomputable def chart (p : RescaledPlane) : OpenPartialHomeomorph RescaledPlane (ℝ × ℝ) :=
  (Homeomorph.smulOfNeZero (scale p) (scale_ne_zero p) : ℝ × ℝ ≃ₜ ℝ × ℝ).toOpenPartialHomeomorph

/-- `RescaledPlane` is a charted space over the plane, whose preferred chart at `p` is the rescaling
by `scale p`. -/
noncomputable instance : ChartedSpace (ℝ × ℝ) RescaledPlane where
  atlas := Set.range chart
  chartAt := chart
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas p := Set.mem_range_self p

/-- The preferred chart of the rescaled plane at `p` multiplies the points by `scale p`. -/
theorem extChartAt_apply (p q : RescaledPlane) :
    extChartAt 𝓘(ℝ, ℝ × ℝ) p q = scale p • toPlane q := rfl

/-- The inverse of the preferred chart of the rescaled plane at `p` divides the points of the plane
by `scale p`. -/
theorem extChartAt_symm_apply (p : RescaledPlane) (y : ℝ × ℝ) :
    (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm y = ofPlane ((scale p)⁻¹ • y) := rfl

/-- `RescaledPlane` is a smooth manifold: its charts differ by dilations. -/
instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ RescaledPlane := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
  have h : ContDiff ℝ ∞ (fun y : ℝ × ℝ ↦ scale p' • (scale p)⁻¹ • y) := by fun_prop
  exact h.contDiffOn

/-- The identification of the rescaled plane with the plane is smooth. -/
theorem contMDiff_toPlane : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ toPlane := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_id.continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ (fun y : ℝ × ℝ ↦ (scale p)⁻¹ • y) := by fun_prop
  exact h.contDiffWithinAt

/-- In the preferred chart at `p`, the identification of the rescaled plane with the plane has
derivative `e^{-p₁}`. -/
theorem mfderiv_toPlane (p : RescaledPlane) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toPlane p =
      (scale p)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [(contMDiff_toPlane.mdifferentiable (by simp) p).mfderiv]
  have h : HasFDerivAt (fun y : ℝ × ℝ ↦ (scale p)⁻¹ • y)
      ((scale p)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (extChartAt 𝓘(ℝ, ℝ × ℝ) p p) :=
    (hasFDerivAt_id (𝕜 := ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) p p)).fun_const_smul _
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact h.fderiv

/-- In the preferred charts, the chart at `p` has derivative `e^{p₁ - z₁}` at `z`. -/
theorem mfderiv_extChartAt (p z : RescaledPlane) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) p) z =
      (scale p * (scale z)⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [(mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ℝ × ℝ)) (x := p) (y := z) (Set.mem_univ _)).mfderiv]
  have h : HasFDerivAt (fun y : ℝ × ℝ ↦ scale p • (scale z)⁻¹ • y)
      ((scale p * (scale z)⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (extChartAt 𝓘(ℝ, ℝ × ℝ) z z) := by
    have h0 := (hasFDerivAt_id (𝕜 := ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) z z)).fun_const_smul
      (scale p * (scale z)⁻¹)
    simpa only [id, mul_smul] using h0
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact h.fderiv

end RescaledPlane

namespace LieGroup

/-- The closed one-form `dy` on the plane, with values in the Lie algebra `ℝ` of `ℝˣ`. -/
noncomputable def planeConstForm :
    ∀ p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The value of `dy` on `v` is `v₂`. -/
theorem planeConstForm_apply (p v : ℝ × ℝ) : planeConstForm p v = v.2 := rfl

end LieGroup

namespace Units

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- For a function `g` and a constant one-form `L` on a normed space,
`d(g L)(v, w) = dg(v) L(w) - dg(w) L(v)`. -/
theorem extDeriv_smul_const_apply {g : E → ℝ} {g' : E →L[ℝ] ℝ} {p : E} (hg : HasFDerivAt g g' p)
    (L : E →L[ℝ] F) (v w : E) :
    extDeriv (fun y : E ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (g y • L)) p
      ![v, w] = g' v • L w - g' w • L v := by
  set C := ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) L
  have hω : (fun y : E ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (g y • L)) =
      fun y ↦ g y • C := by
    funext y
    ext u
    simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.smul_apply, C]
    rfl
  have hD : HasFDerivAt (fun y : E ↦ g y • C) (g'.smulRight C) p := hg.smul_const C
  rw [hω, extDeriv, hD.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two, C, Fin.removeNth, sub_eq_add_neg]

/-- On the plane, `d(e^{-x} dy)` at the origin has the value `-1` on the coordinate vectors. -/
theorem extDeriv_exp_neg_fst_smul_snd :
    extDeriv (fun y : ℝ × ℝ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      ((Real.exp y.1)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 ![(1, 0), (0, 1)] = -1 := by
  have hg : HasFDerivAt (fun y : ℝ × ℝ ↦ (Real.exp y.1)⁻¹)
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 := by
    have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ Real.exp (-y.1))
        (Real.exp (-(0 : ℝ × ℝ).1) • -(ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 :=
      (hasFDerivAt_fst.neg).exp
    have h2 : (fun y : ℝ × ℝ ↦ (Real.exp y.1)⁻¹) = fun y ↦ Real.exp (-y.1) := by
      funext y
      rw [Real.exp_neg]
    rw [h2]
    simpa using h1
  rw [extDeriv_smul_const_apply hg]
  simp

/-- On the plane, `d(e^{-2x} dy)` at the origin has the value `-2` on the coordinate vectors. -/
theorem extDeriv_exp_neg_fst_sq_smul_snd :
    extDeriv (fun y : ℝ × ℝ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (((Real.exp y.1)⁻¹ * (Real.exp y.1)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0
        ![(1, 0), (0, 1)] = -2 := by
  have hg : HasFDerivAt (fun y : ℝ × ℝ ↦ Real.exp (-y.1))
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 := by
    have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ Real.exp (-y.1))
        (Real.exp (-(0 : ℝ × ℝ).1) • -(ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 :=
      (hasFDerivAt_fst.neg).exp
    simpa using h1
  have h2 : (fun y : ℝ × ℝ ↦ (Real.exp y.1)⁻¹ * (Real.exp y.1)⁻¹) =
      fun y ↦ Real.exp (-y.1) * Real.exp (-y.1) := by
    funext y
    rw [Real.exp_neg]
  have hg2 : HasFDerivAt (fun y : ℝ × ℝ ↦ (Real.exp y.1)⁻¹ * (Real.exp y.1)⁻¹)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    rw [h2]
    have h3 := hg.mul hg
    have h4 : Real.exp (-(0 : ℝ × ℝ).1) • -(ContinuousLinearMap.fst ℝ ℝ ℝ) +
        Real.exp (-(0 : ℝ × ℝ).1) • -(ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      ext
      · simp
        ring
      · simp
    rw [← h4]
    exact h3
  rw [extDeriv_smul_const_apply hg2]
  simp

end Units
