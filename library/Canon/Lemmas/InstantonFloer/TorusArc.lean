/-
Vertical arcs and vertical vector fields of the cylinder over the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.TorusCylinder

/-!
# Vertical arcs of the cylinder over the flat three-torus

In the cylinder `[0, 1] × ℝ³ / ℤ³`, the vertical arc through a point `x` of the torus is
`t ↦ (t, x)`, and the vertical vector field of a vector `w` of `ℝ³` is `(0, w)` at every point.

* `InstantonFloer.TorusAxis.arc x`: the vertical arc, a path from the point `x` of the incoming
  end to the point `x` of the outgoing end; it is an embedding (`isEmbedding_arc`) and meets
  the ends only at its end points (`arc_notMem_range_incl`).
* `InstantonFloer.TorusAxis.vertical w`: the vertical vector field, smooth
  (`contMDiff_vertical`); the differentials of the two ends send `w` to it
  (`mfderiv_cylinder_incl_inl`, `mfderiv_cylinder_incl_inr`).
* `InstantonFloer.TorusAxis.apply_eq_zero_of_hasMFDerivWithinAt`: the one-sided velocity
  vectors of curves in the product of the segment with a coordinate circle.
* `InstantonFloer.TorusAxis.exists_chart_arc`: charts of the cylinder adapted to such a product
  and to a vertical arc in it.
* `InstantonFloer.TorusAxis.mfderiv_cylinderDiffeomorph`: the differential of the
  diffeomorphism onto `ℝ³ / ℤ³ × [0, 1]`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open InstantonFloer.OrientedCylinder

/-- The vertical arc `t ↦ (t, x)` of the cylinder over the flat three-torus, from the point `x`
of the incoming end to the point `x` of the outgoing end. -/
def arc (x : FlatTorus 3) : Path (cylinder.incl (Sum.inl x)) (cylinder.incl (Sum.inr x)) where
  toFun t := (ofProd (t, x) : Space 3 (FlatTorus 3))
  continuous_toFun := (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := (cylinder_incl_inl x).symm
  target' := (cylinder_incl_inr x).symm

/-- The vertical arc through `x` is at the level `t` at time `t`. -/
theorem arc_apply (x : FlatTorus 3) (t : unitInterval) :
    arc x t = (ofProd (t, x) : Space 3 (FlatTorus 3)) :=
  rfl

/-- The vertical arc is an embedding of the segment. -/
theorem isEmbedding_arc (x : FlatTorus 3) : Topology.IsEmbedding (arc x) :=
  (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).isEmbedding.comp
    (isEmbedding_prodMkLeft x)

/-- The points of the vertical arc through `x` are the points `(t, x)` of the cylinder. -/
theorem mem_range_arc {x : FlatTorus 3} {p : Space 3 (FlatTorus 3)} :
    p ∈ range (arc x) ↔ (toProd p).2 = x := by
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro h
    exact ⟨(toProd p).1, by rw [arc_apply, ← h]; rfl⟩

/-- The vertical arc through a point of `K` runs in the product `[0, 1] × K`. -/
theorem range_arc_subset {K : Set (FlatTorus 3)} {x : FlatTorus 3} (hx : x ∈ K) :
    range (arc x) ⊆ cylinderOver K := by
  rintro _ ⟨t, rfl⟩
  exact hx

/-- The vertical arc meets the two ends of the cylinder only at its end points. -/
theorem arc_notMem_range_incl (x : FlatTorus 3) (t : unitInterval) (h0 : 0 < (t : ℝ))
    (h1 : (t : ℝ) < 1) : arc x t ∉ range cylinder.incl := by
  rintro ⟨y | y, hy⟩
  · rw [cylinder_incl_inl, arc_apply] at hy
    have := congrArg (fun p : Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ)) hy
    change (0 : ℝ) = t at this
    linarith
  · rw [cylinder_incl_inr, arc_apply] at hy
    have := congrArg (fun p : Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ)) hy
    change (1 : ℝ) = t at this
    linarith

/-- The vector field of the cylinder over the flat three-torus that is `(0, w)` in every
preferred chart, for a vector `w` of `ℝ³`: the vector `w` of the torus, at every level. -/
def vertical (w : EuclideanSpace ℝ (Fin 3)) (p : Space 3 (FlatTorus 3)) :
    TangentSpace (𝓡∂ (3 + 1)) p :=
  modelEquiv 3 (0, w)

/-- The vertical vector of `w` at a point is `(0, w)`, read in the preferred chart. -/
theorem vertical_eq (w : EuclideanSpace ℝ (Fin 3)) (p : Space 3 (FlatTorus 3)) :
    vertical w p = modelEquiv 3 (0, w) :=
  rfl

/-- The vertical vector field of `w` is smooth: the changes of coordinates of the torus are
translations. -/
theorem contMDiff_vertical (w : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun p : Space 3 (FlatTorus 3) => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (3 + 1))) p
        (vertical w p) : TangentBundle (𝓡∂ (3 + 1)) (Space 3 (FlatTorus 3)))) := by
  intro p₀
  rw [Bundle.contMDiffAt_section]
  have hev : (fun p : Space 3 (FlatTorus 3) =>
      (trivializationAt (EuclideanSpace ℝ (Fin (3 + 1))) (TangentSpace (𝓡∂ (3 + 1))) p₀
        (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (3 + 1))) p (vertical w p))).2)
        =ᶠ[𝓝 p₀] fun _ => modelEquiv 3 (0, w) := by
    have hs : (extChartAt (𝓡∂ (3 + 1)) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    filter_upwards [hs] with p hp
    have hp' := (mem_extChartAt_source_iff p₀ p).1 hp
    have hp2 := hp'
    rw [extChartAt_prod] at hp2
    have h := tangentCoordChange_eq p p₀ p ⟨mem_extChartAt_source _, hp'⟩
    rw [tangentCoordChange_prod ⟨mem_extChartAt_source _, hp2.1⟩
      ⟨mem_extChartAt_source _, hp2.2⟩,
      FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source _) hp2.2] at h
    rw [TangentBundle.trivializationAt_apply]
    change tangentCoordChange (𝓡∂ (3 + 1)) p p₀ p (modelEquiv 3 (0, w)) = _
    rw [h]
    simp
  exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- The differential of the incoming end of the cylinder over the flat three-torus sends a
vector `w` to the vertical vector of `w`. -/
theorem mfderiv_cylinder_incl_inl (y : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ (3 + 1)) cylinder.incl (Sum.inl y) w = modelEquiv 3 (0, w) := by
  have h := InstantonFloer.mfderiv_cylinder_incl_inl closedManifold y
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) => L w) h

/-- The differential of the outgoing end of the cylinder over the flat three-torus sends a
vector `w` to the vertical vector of `w`. -/
theorem mfderiv_cylinder_incl_inr (y : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ (3 + 1)) cylinder.incl (Sum.inr y) w = modelEquiv 3 (0, w) := by
  have h := InstantonFloer.mfderiv_cylinder_incl_inr closedManifold y
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) => L w) h

/-- A one-sided velocity vector of a curve that runs in the product of the segment with a
coordinate circle of the flat three-torus in the first direction has no component in the
second and the third direction of the torus. -/
theorem apply_eq_zero_of_hasMFDerivWithinAt {a : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → Space 3 (FlatTorus 3)} {w : EuclideanSpace ℝ (Fin (3 + 1))}
    (hγ : γ '' Ici 0 ⊆ cylinderOver (range (circle 0 a)))
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight w)) : w 2 = 0 ∧ w 3 = 0 := by
  have hπ : HasMFDerivAt (𝓡∂ (3 + 1)) (𝓡 3)
      (fun p : Space 3 (FlatTorus 3) => (toProd p).2) (γ 0)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).comp
        (modelEquiv 3).symm.toContinuousLinearMap) :=
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) (toProd (γ 0))).comp (γ 0)
      (hasMFDerivAt_toProd (γ 0))
  have hL : ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 3))).comp (modelEquiv 3).symm.toContinuousLinearMap).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) =
      (1 : ℝ →L[ℝ] ℝ).smulRight ((modelEquiv 3).symm w).2 :=
    ContinuousLinearMap.ext fun t => by simp
  have hcomp := (hπ.comp_hasMFDerivWithinAt 0 hd).congr_mfderiv hL
  have hγ' : (fun p : Space 3 (FlatTorus 3) => (toProd p).2) ∘ γ '' Ici 0 ⊆
      range (curve 0 a) := by
    rintro _ ⟨t, ht, rfl⟩
    have h3 : (toProd (γ t)).2 ∈ range (circle 0 a) := hγ ⟨t, ht, rfl⟩
    rwa [circle, Manifold.range_circleDescent (periodic_curve 0 a)] at h3
  have h1 := tangent_apply_eq_zero hγ' hcomp (i := 1) (by decide)
  have h2 := tangent_apply_eq_zero hγ' hcomp (i := 2) (by decide)
  have hw : ∀ j : Fin 3, w j.succ = ((modelEquiv 3).symm w).2 j := fun j => by
    have := modelEquiv_apply_succ 3 ((modelEquiv 3).symm w) j
    rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  exact ⟨(hw 1).trans h1, (hw 2).trans h2⟩

/-- In the cylinder over the flat three-torus, a vector with a component in the second or the
third direction of the torus is not a combination of one-sided velocity vectors of curves that
start at a given point and run in the product of the segment with a coordinate circle in the
first direction. -/
theorem notMem_span_cylinderOver (a : EuclideanSpace ℝ (Fin 3)) (p : Space 3 (FlatTorus 3))
    (v : EuclideanSpace ℝ (Fin (3 + 1))) (hv : v 2 ≠ 0 ∨ v 3 ≠ 0) :
    v ∉ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
      ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧
        γ '' Ici 0 ⊆ cylinderOver (range (circle 0 a)) ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  intro h
  have hle : Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
      ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧
        γ '' Ici 0 ⊆ cylinderOver (range (circle 0 a)) ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
      LinearMap.ker (EuclideanSpace.proj (2 : Fin (3 + 1)) :
          EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).toLinearMap ⊓
        LinearMap.ker (EuclideanSpace.proj (3 : Fin (3 + 1)) :
          EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨γ, -, hγ, hd⟩
    exact apply_eq_zero_of_hasMFDerivWithinAt hγ hd
  have hmem := hle h
  rcases hv with hv | hv
  · exact hv hmem.1
  · exact hv hmem.2

/-- In the flat three-torus, a vector with a component in the second or the third direction is
not a combination of one-sided velocity vectors of curves that start at a given point and run
in a coordinate circle in the first direction. -/
theorem notMem_span_circle (a : EuclideanSpace ℝ (Fin 3)) (q : FlatTorus 3)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v 1 ≠ 0 ∨ v 2 ≠ 0) :
    v ∉ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 3) | ∃ γ : ℝ → FlatTorus 3, γ 0 = q ∧
      γ '' Ici 0 ⊆ range (circle 0 a) ∧
      HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  intro h
  have hle : Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 3) | ∃ γ : ℝ → FlatTorus 3,
      γ 0 = q ∧ γ '' Ici 0 ⊆ range (circle 0 a) ∧
      HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
      LinearMap.ker
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap ⊓
        LinearMap.ker
          (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨γ, -, hγ, hd⟩
    have hγ' : γ '' Ici 0 ⊆ range (curve 0 a) := by
      rwa [circle, Manifold.range_circleDescent (periodic_curve 0 a)] at hγ
    exact ⟨tangent_apply_eq_zero hγ' hd (by decide), tangent_apply_eq_zero hγ' hd (by decide)⟩
  have hmem := hle h
  rcases hv with hv | hv
  · exact hv hmem.1
  · exact hv hmem.2

/-- **Charts of the cylinder adapted to a product surface and a vertical arc.**  Around every
point `(t, x)` of the cylinder over the flat three-torus there is a chart of the smooth
structure in which the product of the segment with the coordinate circle through `x` in the
first direction is cut out by the vanishing of the last two coordinates, and the vertical arc
through `x` by the vanishing of the last three. -/
theorem exists_chart_arc (p : Space 3 (FlatTorus 3)) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)), p ∈ φ.source ∧
      ∀ y ∈ φ.source,
        (((toProd y).2 1 = (toProd p).2 1 ∧ (toProd y).2 2 = (toProd p).2 2) ↔
          (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        ((toProd y).2 = (toProd p).2 ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) := by
  obtain ⟨ψ, hψ, hpψ, hψq⟩ := FlatTorus.exists_centredChart (toProd p).2
  refine ⟨prodChart (toProd p).1 ψ, prodChart_mem_maximalAtlas _ hψ,
    (mem_prodChart_source _ _ _).2 ⟨mem_chart_source _ _, hpψ⟩, fun y hy => ?_⟩
  obtain ⟨-, hy2⟩ := (mem_prodChart_source _ _ _).1 hy
  have h0 := prodChart_apply_succ (toProd p).1 ψ y 0
  have h1 := prodChart_apply_succ (toProd p).1 ψ y 1
  have h2 := prodChart_apply_succ (toProd p).1 ψ y 2
  have e0 : (prodChart (toProd p).1 ψ y).1 1 = ψ (toProd y).2 0 := h0
  have e1 : (prodChart (toProd p).1 ψ y).1 2 = ψ (toProd y).2 1 := h1
  have e2 : (prodChart (toProd p).1 ψ y).1 3 = ψ (toProd y).2 2 := h2
  rw [e0, e1, e2, ← hψq _ hy2 0, ← hψq _ hy2 1, ← hψq _ hy2 2]
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The differential of the diffeomorphism of the cylinder over the flat three-torus onto the
product manifold `ℝ³ / ℤ³ × [0, 1]` sends the vector `(u, w)`, read in a preferred chart, to
`(w, u)`. -/
theorem mfderiv_cylinderDiffeomorph (p : Space 3 (FlatTorus 3))
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) cylinderDiffeomorph p (modelEquiv 3 z) =
      ((z.2, z.1) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) := by
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) ((𝓡 3).prod (𝓡∂ 1))
      (fun q : Icc (0 : ℝ) 1 × FlatTorus 3 => (q.2, q.1)) (toProd p)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).prod
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))) :=
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) (toProd p)).prodMk
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 3) (toProd p))
  have h2 := h1.comp p (hasMFDerivAt_toProd p)
  have h3 : mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) cylinderDiffeomorph p = _ := h2.mfderiv
  rw [h3]
  change (((modelEquiv 3).symm (modelEquiv 3 z)).2, ((modelEquiv 3).symm (modelEquiv 3 z)).1) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

end InstantonFloer.TorusAxis
