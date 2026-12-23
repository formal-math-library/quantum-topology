/-
Positive parametrizations of oriented surfaces in a normed space.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.LevelBicollar.Fields

/-!
# Parametrizations of oriented surfaces

The library describes the orientation of a link cobordism by two fields of linear forms.  Here an
abstract oriented surface is embedded in a normed space.  A pair of forms has the sign of the
orientation at a point, or not, and if it has this sign at all points, then the charts of the
surface give positive parametrizations of its image.

## Main definitions

* `Knot.OrientedSurface.IsPositive`: the positive pairs of tangent vectors.
* `Knot.OrientedSurface.sgn`: the sign of the standard basis of the model plane.

## Main results

* `Knot.OrientedSurface.exists_isPositiveChart`: positive parametrizations.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Knot.OrientedSurface

/-- The model of the tangent planes. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The standard basis of the model plane. -/
def base : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of a pair of forms on two vectors of a plane is their determinant times its value
on the standard basis. -/
theorem wedge_map (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (A : E2 →L[ℝ] E) (u v : E2) :
    wedge ab (A u) (A v) = base.det ![u, v] * wedge ab (A (base 0)) (A (base 1)) := by
  conv_lhs => rw [← base.sum_repr u, ← base.sum_repr v]
  rw [Manifold.det_pair_eq]
  simp only [wedge, Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
  ring

/-- An embedded tangent plane has a pair of forms with any given sign on the standard basis. -/
theorem exists_forms [FiniteDimensional ℝ E] {A : E2 →L[ℝ] E} (hA : Function.Injective A)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ), 0 < σ * wedge ab (A (base 0)) (A (base 1)) := by
  obtain ⟨P, hP⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  have hPA : ∀ z, P (A z) = z := fun z => LinearMap.congr_fun hP z
  refine ⟨(σ • LinearMap.toContinuousLinearMap (base.coord 0 ∘ₗ P),
    LinearMap.toContinuousLinearMap (base.coord 1 ∘ₗ P)), ?_⟩
  have : 0 < σ * σ := mul_self_pos.2 hσ
  simpa [wedge, hPA] using this

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The differential of a map of a surface into a normed space. -/
def tangentMap (f : F → E) (x : F) : TangentSpace (𝓡∂ 2) x →L[ℝ] E :=
  mvfderiv (𝓡∂ 2) f x

variable [IsManifold (𝓡∂ 2) ∞ F] {f : F → E}

/-- The pair `(u, v)` of tangent vectors at a point of the oriented surface is positive. -/
def IsPositive (o : Manifold.Orientation (𝓡∂ 2) F) (x : F) (u v : TangentSpace (𝓡∂ 2) x) : Prop :=
  Manifold.IsPositiveFrame base finrank_euclideanSpace_fin o x u v

/-- The sign at a point of an oriented surface: `1` if the standard basis of the model plane is
positive there, and `-1` if not. -/
def sgn (o : Manifold.Orientation (𝓡∂ 2) F) (x : F) : ℝ :=
  o.sign (base.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation x

/-- A pair of tangent vectors is positive if its determinant in the standard basis has the sign of
the orientation at the point. -/
theorem isPositive_iff (o : Manifold.Orientation (𝓡∂ 2) F) (x : F) (u v : TangentSpace (𝓡∂ 2) x) :
    IsPositive o x u v ↔ 0 < sgn o x * base.det ![(u : E2), v] := Iff.rfl

/-- The sign of the orientation at a point squares to one. -/
theorem sgn_mul_self (o : Manifold.Orientation (𝓡∂ 2) F) (x : F) : sgn o x * sgn o x = 1 := by
  unfold sgn Manifold.Orientation.sign
  split_ifs <;> norm_num

/-- The pair of forms `ab` is positive on exactly the positive pairs of tangent vectors at a point
as soon as it has the sign of the standard basis there. -/
theorem isPositive_iff_of_sgn {o : Manifold.Orientation (𝓡∂ 2) F} {x : F}
    {ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
    (h : 0 < sgn o x * wedge ab (tangentMap f x (base 0)) (tangentMap f x (base 1)))
    (u v : TangentSpace (𝓡∂ 2) x) :
    IsPositive o x u v ↔ 0 < wedge ab (tangentMap f x u) (tangentMap f x v) := by
  have h1 : wedge ab (tangentMap f x u) (tangentMap f x v) = base.det ![(u : E2), v] *
      wedge ab (tangentMap f x (base 0)) (tangentMap f x (base 1)) :=
    wedge_map ab (tangentMap f x) u v
  rw [isPositive_iff, h1]
  have h2 := sgn_mul_self o x
  set W := wedge ab (tangentMap f x (base 0)) (tangentMap f x (base 1))
  have e : sgn o x * base.det ![(u : E2), v] * (sgn o x * W) = base.det ![(u : E2), v] * W := by
    rw [mul_mul_mul_comm, h2, one_mul]
  rw [← e]
  exact (mul_pos_iff_of_pos_right h).symm

/-- A pair of forms that is positive on one positive pair of tangent vectors has the sign of the
standard basis. -/
theorem sgn_pos_of_isPositive {o : Manifold.Orientation (𝓡∂ 2) F} {x : F}
    {ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {u v : TangentSpace (𝓡∂ 2) x}
    (h : IsPositive o x u v) (h' : 0 < wedge ab (tangentMap f x u) (tangentMap f x v)) :
    0 < sgn o x * wedge ab (tangentMap f x (base 0)) (tangentMap f x (base 1)) := by
  have h1 : wedge ab (tangentMap f x u) (tangentMap f x v) = base.det ![(u : E2), v] *
      wedge ab (tangentMap f x (base 0)) (tangentMap f x (base 1)) :=
    wedge_map ab (tangentMap f x) u v
  rw [isPositive_iff] at h
  rw [h1] at h'
  set W := wedge ab (tangentMap f x (base 0)) (tangentMap f x (base 1))
  have h2 := mul_pos h h'
  have e : sgn o x * base.det ![(u : E2), v] * (base.det ![(u : E2), v] * W) =
      base.det ![(u : E2), v] ^ 2 * (sgn o x * W) := by ring
  rw [e] at h2
  exact pos_of_mul_pos_right h2 (sq_nonneg _)

/-- **Parametrizations of an oriented surface.** Let the surface be smoothly embedded, and let the
forms `c` be positive on the positive pairs of tangent vectors. Then around every point `x₀` off the
boundary a chart gives a positive parametrization of the image. -/
theorem exists_isPositiveChart {o : Manifold.Orientation (𝓡∂ 2) F}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (hι : Topology.IsEmbedding f)
    {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
    (hc : ∀ x, 0 < sgn o x * wedge (c (f x)) (tangentMap f x (base 0)) (tangentMap f x (base 1)))
    {x₀ : F} (hx₀ : (𝓡∂ 2).IsInteriorPoint x₀) {N : Set F} (hN : N ∈ 𝓝 x₀) :
    ∃ V φ, IsPositiveChart (range f) c V φ ∧ f x₀ ∈ φ '' V ∧ φ '' V ⊆ f '' N := by
  set e := extChartAt (𝓡∂ 2) x₀ with he
  set σ := sgn o x₀ with hσ
  have hσσ : σ * σ = 1 := sgn_mul_self o x₀
  -- the parameters
  let T : (ℝ × ℝ) ≃L[ℝ] E2 := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (base 0) +
      (σ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (base 1))
    ((LinearMap.toContinuousLinearMap (base.coord 0)).prod
      (σ • LinearMap.toContinuousLinearMap (base.coord 1)))
    (fun q => by
      refine Prod.ext ?_ ?_
      · simp
      · simp [← mul_assoc, hσσ])
    (fun z => by
      have := base.sum_repr z
      rw [Fin.sum_univ_two] at this
      simpa [← mul_assoc, hσσ, smul_smul] using this)
  have hT : ∀ q, T q = q.1 • base 0 + (σ * q.2) • base 1 := fun q => by
    simp [T]
  -- the part of the chart that is used
  have hr : range (𝓡∂ 2) ∈ 𝓝 (e x₀) := mem_interior_iff_mem_nhds.1 hx₀
  have ht : e.target ∈ 𝓝 (e x₀) := by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x₀
    rwa [nhdsWithin_eq_nhds.2 hr] at h
  have hs := o.eventually_sign_mul_det_pos
    (base.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation x₀
  have hn : e.symm ⁻¹' (N ∩ {y | 0 < sgn o y * σ * (tangentCoordChange (𝓡∂ 2) y x₀ y).det}) ∈
      𝓝 (e x₀) := by
    refine (continuousAt_extChartAt_symm (I := 𝓡∂ 2) x₀).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact inter_mem hN hs
  obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem ht (interior_mem_nhds.2 hr)) hn)
  have hWt : W ⊆ e.target := fun z hz => (hW hz).1.1
  set φ : ℝ × ℝ → E := fun q => f (e.symm (T q)) with hφ
  -- the derivative of the parametrization
  have hd : ∀ q ∈ T ⁻¹' W, ∀ w, fderiv ℝ φ q w = tangentMap f (e.symm (T q))
      (tangentCoordChange (𝓡∂ 2) x₀ (e.symm (T q)) (e.symm (T q)) (T w)) := by
    intro q hq w
    set y := e.symm (T q) with hy
    have hys : y ∈ e.source := e.map_target (hWt hq)
    have hyc : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
      rwa [← extChartAt_source (𝓡∂ 2)]
    have hey : e y = T q := e.right_inv (hWt hq)
    have hrq : range (𝓡∂ 2) ∈ 𝓝 (T q) :=
      mem_interior_iff_mem_nhds.1 (hW hq).1.2
    have h1 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange
      (I := 𝓡∂ 2) hyc
    rw [← he, hey, mfderivWithin_of_mem_nhds hrq] at h1
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡∂ 2) e.symm (T q) :=
      (mdifferentiableWithinAt_extChartAt_symm (hWt hq)).mdifferentiableAt hrq
    have h3 : fderiv ℝ (f ∘ e.symm : E2 → E) (T q) =
        (tangentMap f y).comp (mfderiv 𝓘(ℝ, E2) (𝓡∂ 2) e.symm (T q)) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp (T q) (hf.mdifferentiable (by simp) y) h2
    have h4 : fderiv ℝ φ q = (fderiv ℝ (f ∘ e.symm : E2 → E) (T q)).comp
        (T : (ℝ × ℝ) →L[ℝ] E2) := T.comp_right_fderiv (f := (f ∘ e.symm : E2 → E))
    rw [h4, h3, h1]
    rfl
  refine ⟨T ⁻¹' W, φ, ⟨hWo.preimage T.continuous, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.comp
      T.contDiff.contDiffOn fun q hq => hWt hq)
  · intro q hq q' hq' h
    exact T.injective (e.symm.injOn (hWt hq) (hWt hq') (hι.injective h))
  · intro V' hV' hV'o
    have hO := (continuousOn_extChartAt (I := 𝓡∂ 2) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) (T.toHomeomorph.isOpenMap V' hV'o)
    obtain ⟨U, hU, hUO⟩ := hι.isInducing.isOpen_iff.1 hO
    refine ⟨U, hU, ?_⟩
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h1 : e.symm (T q) ∈ f ⁻¹' U := by
        rw [hUO]
        exact ⟨e.map_target (hWt (hV' hq)), q, hq, (e.right_inv (hWt (hV' hq))).symm⟩
      exact ⟨⟨_, rfl⟩, h1⟩
    · rintro ⟨⟨p, rfl⟩, hpU⟩
      have h1 : p ∈ f ⁻¹' U := hpU
      rw [hUO] at h1
      obtain ⟨h2, q, hq, h3⟩ := h1
      refine ⟨q, hq, ?_⟩
      have h4 : T q = e p := h3
      rw [hφ]
      simp only
      rw [h4, e.left_inv h2]
  · intro q hq
    set y := e.symm (T q) with hy
    have hys : y ∈ e.source := e.map_target (hWt hq)
    have hyc : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
      rwa [← extChartAt_source (𝓡∂ 2)]
    have h1 : 0 < sgn o y * σ * (tangentCoordChange (𝓡∂ 2) y x₀ y).det := (hW hq).2.2
    have h2 := Manifold.det_tangentCoordChange_mul_det (I := 𝓡∂ 2) (mem_chart_source _ y) hyc
    have h3 : wedge (c (f y)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) =
        (tangentCoordChange (𝓡∂ 2) x₀ y y).det * σ *
          wedge (c (f y)) (tangentMap f y (base 0)) (tangentMap f y (base 1)) := by
      rw [hd q hq, hd q hq]
      refine (wedge_map (c (f y)) (tangentMap f y) _ _).trans ?_
      congr 1
      have h5 := Manifold.det_pair_map base ((tangentCoordChange (𝓡∂ 2) x₀ y y : E2 →L[ℝ] E2) :
        E2 →ₗ[ℝ] E2) (T (1, 0)) (T (0, 1))
      refine h5.trans ?_
      congr 1
      rw [hT, hT, Manifold.det_pair_eq]
      simp
    show 0 < wedge (c (f y)) _ _
    rw [h3]
    have h4 := hc y
    set D := (tangentCoordChange (𝓡∂ 2) y x₀ y).det
    set D' := (tangentCoordChange (𝓡∂ 2) x₀ y y).det
    set A := wedge (c (f y)) (tangentMap f y (base 0)) (tangentMap f y (base 1))
    have h6 : D' * σ * A = D' ^ 2 * (sgn o y * σ * D) * (sgn o y * A) := by
      have := sgn_mul_self o y
      linear_combination (-(D' ^ 2 * D * σ * A)) * this - D' * σ * A * h2
    rw [h6]
    have h7 : D' ≠ 0 := left_ne_zero_of_mul_eq_one h2
    positivity
  · refine ⟨T.symm (e x₀), by simpa using hzW, ?_⟩
    show f (e.symm (T (T.symm (e x₀)))) = f x₀
    rw [T.apply_symm_apply, he, extChartAt_to_inv]
  · rintro - ⟨q, hq, rfl⟩
    exact ⟨_, (hW hq).2.1, rfl⟩

end Knot.OrientedSurface
