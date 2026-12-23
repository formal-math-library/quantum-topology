import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Great circles of the three-sphere

A linear isometry `j : ℂ → ℝ⁴` carries the unit circle of `ℂ` onto a great circle of the unit
sphere of `ℝ⁴`, and this map of the circle into the three-sphere is a smooth embedding
(`InstantonFloer.GreatCircle.isSmoothEmbedding_map`): in the stereographic charts of the circle
at `z` and of the sphere at `j z` it is a linear injection `ℝ¹ → ℝ³`.

For two coordinates `a ≠ b` of `ℝ⁴`, `InstantonFloer.GreatCircle.plane a b` is the isometry
`z ↦ re z • e_a + im z • e_b`; its great circle is the set of the points of the sphere whose
other two coordinates vanish (`range_map_plane_zero_one`, `range_map_plane_two_three`).  The
great circles of the planes `(0, 1)` and `(2, 3)` are disjoint: together they are the Hopf link.
-/

open Metric Module Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace InstantonFloer.GreatCircle

/-- The great circle of the unit sphere of `ℝ⁴` in the plane that is the image of the linear
isometry `j : ℂ → ℝ⁴`: the map `z ↦ j z` of the unit circle of `ℂ` into the sphere. -/
noncomputable def map (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (z : Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨j z, by rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map]; exact Circle.norm_coe z⟩

/-- The point `map j z` of the sphere is the vector `j z` of `ℝ⁴`. -/
@[simp]
theorem coe_map (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (z : Circle) :
    (map j z : EuclideanSpace ℝ (Fin 4)) = j z := rfl

/-- A great circle is traced once: `map j` is injective. -/
theorem injective_map (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : Function.Injective (map j) :=
  fun _ _ hab => Subtype.ext (j.injective (congrArg Subtype.val hab))

/-- The map `map j` of the circle into the sphere is continuous. -/
theorem continuous_map (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : Continuous (map j) :=
  (j.continuous.comp continuous_subtype_val).subtype_mk _

/-- A great circle of the three-sphere is a smooth embedding of the circle: in the stereographic
charts of `Circle` at `x` and of the sphere at `map j x` it is a linear injection `ℝ¹ → ℝ³`. -/
theorem isSmoothEmbedding_map (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (map j) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨?_, ((continuous_map j).isClosedEmbedding (injective_map j)).isEmbedding⟩
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, fun x => ?_⟩
  let p : sphere (0 : ℂ) 1 := -(x : sphere (0 : ℂ) 1)
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := -(map j x)
  have hq : (q : EuclideanSpace ℝ (Fin 4)) = j (p : ℂ) := by
    simp [p, q]
  let U₁ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
    (ne_zero_of_mem_unit_sphere p)).repr
  let U₃ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere q)).repr
  have hmem : ∀ w : (ℝ ∙ (p : ℂ))ᗮ, j w ∈ (ℝ ∙ (q : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    intro w
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hq, j.inner_map_map]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
  let Jr : (ℝ ∙ (p : ℂ))ᗮ →ₗ[ℝ] (ℝ ∙ (q : EuclideanSpace ℝ (Fin 4)))ᗮ :=
    LinearMap.codRestrict _ (j.toLinearMap ∘ₗ Submodule.subtype _) hmem
  let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    U₃.toLinearEquiv.toLinearMap ∘ₗ Jr ∘ₗ U₁.symm.toLinearEquiv.toLinearMap
  have hLinj : Function.Injective L := by
    intro a b hab
    have h1 := U₃.injective hab
    have h2 : (j (U₁.symm a : ℂ)) = j (U₁.symm b : ℂ) := congrArg Subtype.val h1
    exact U₁.symm.injective (Subtype.ext (j.injective h2))
  have hpt : ∀ u, map j ((chartAt (EuclideanSpace ℝ (Fin 1)) x).symm u) =
      stereoInvFun (norm_eq_of_mem_sphere q) (Jr (U₁.symm u)) := by
    intro u
    apply Subtype.ext
    have he := stereographic'_symm_apply (n := 1) p u
    simp only [coe_map, stereoInvFun_apply]
    change j ((stereographic' 1 p).symm u : ℂ) = _
    rw [he]
    have hJ : ∀ w, (Jr w : EuclideanSpace ℝ (Fin 4)) = j (w : ℂ) := fun w => rfl
    have hn : ∀ w, ‖Jr w‖ = ‖(w : ℂ)‖ := fun w => by
      show ‖(Jr w : EuclideanSpace ℝ (Fin 4))‖ = ‖(w : ℂ)‖
      rw [hJ, j.norm_map]
    simp only [map_add, map_smul, hJ, hq, hn]
    rw [smul_add, smul_smul, smul_smul]
  have key : ∀ u, (chartAt (EuclideanSpace ℝ (Fin 3)) (map j x))
      (map j ((chartAt (EuclideanSpace ℝ (Fin 1)) x).symm u)) = L u := by
    intro u
    rw [hpt]
    change U₃ (stereographic (norm_eq_of_mem_sphere q) _) = _
    have hr := stereo_right_inv (norm_eq_of_mem_sphere q) (Jr (U₁.symm u))
    rw [stereoToFun_apply, innerSL_apply_apply] at hr
    rw [stereographic_apply, hr]
    rfl
  let F := (LinearMap.range L)ᗮ
  have hc : IsCompl (LinearMap.range L) F := Submodule.isCompl_orthogonal _
  let eqv : (EuclideanSpace ℝ (Fin 1) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (((LinearEquiv.ofInjective L hLinj).prodCongr (LinearEquiv.refl ℝ F)).trans
      (Submodule.prodEquivOfIsCompl _ _ hc)).toContinuousLinearEquiv
  have hF : finrank ℝ F = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    show finrank ℝ (LinearMap.range L)ᗮ = _
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
    rw [LinearMap.finrank_range_of_inj hLinj] at h1
    simp only [finrank_euclideanSpace_fin] at h1 ⊢
    omega
  have himm : Manifold.IsImmersionAtOfComplement F (𝓡 1) (𝓡 3) ∞ (map j) x := by
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (continuous_map j).continuousAt
      eqv (chartAt _ x) (chartAt _ (map j x)) (mem_chart_source _ x) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _) ?_
    intro u _
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id]
    rw [key]
    simp [eqv, Submodule.coe_prodEquivOfIsCompl']
  exact himm.trans_F (ContinuousLinearEquiv.ofFinrankEq hF)

/-- The linear isometry `z ↦ re z • e_a + im z • e_b` of `ℂ` onto the coordinate plane of two
coordinates `a ≠ b` of `ℝ⁴`. -/
noncomputable def plane (a b : Fin 4) (hab : a ≠ b) : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Complex.reLm.smulRight (EuclideanSpace.single a (1 : ℝ)) +
    Complex.imLm.smulRight (EuclideanSpace.single b (1 : ℝ))).isometryOfInner fun z w => by
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, Complex.inner, hab, hab.symm]

/-- The coordinates of a point of a coordinate plane: `re z` at `a`, `im z` at `b`, zero at the
other two. -/
theorem plane_apply (a b : Fin 4) (hab : a ≠ b) (z : ℂ) (i : Fin 4) :
    plane a b hab z i = (if i = a then z.re else 0) + if i = b then z.im else 0 := by
  simp [plane]

/-- The great circle of the coordinate plane `(a, b)` is the set of the points of the sphere
whose other coordinates vanish. -/
theorem mem_range_map_plane_iff (a b : Fin 4) (hab : a ≠ b)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ range (map (plane a b hab)) ↔ ∀ i, i ≠ a → i ≠ b → x.1 i = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ i hia hib
    simp [plane_apply, hia, hib]
  · intro h
    have hx : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq,
      Finset.sum_eq_add a b hab (fun i _ hi => by rw [h i hi.1 hi.2]; simp)
        (fun ha => absurd (Finset.mem_univ a) ha) (fun hb => absurd (Finset.mem_univ b) hb)] at hx
    have hz : ‖(⟨x.1 a, x.1 b⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine ⟨⟨_, show _ ∈ Submonoid.unitSphere ℂ from mem_sphere_zero_iff_norm.2 hz⟩,
      Subtype.ext (PiLp.ext fun i => ?_)⟩
    show plane a b hab _ i = _
    rw [plane_apply]
    by_cases hia : i = a
    · subst hia
      simp [hab]
    · by_cases hib : i = b
      · subst hib
        simp [hia]
      · simp [hia, hib, h i hia hib]

/-- The great circle of the first two coordinates: the points with `x 2 = x 3 = 0`. -/
theorem range_map_plane_zero_one :
    range (map (plane 0 1 (by decide))) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  ext x
  rw [mem_range_map_plane_iff]
  exact ⟨fun h => ⟨h 2 (by decide) (by decide), h 3 (by decide) (by decide)⟩, fun h i h0 h1 => by
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact h.1
    · exact h.2⟩

/-- The great circle of the last two coordinates: the points with `x 0 = x 1 = 0`. -/
theorem range_map_plane_two_three :
    range (map (plane 2 3 (by decide))) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} := by
  ext x
  rw [mem_range_map_plane_iff]
  exact ⟨fun h => ⟨h 0 (by decide) (by decide), h 1 (by decide) (by decide)⟩, fun h i h2 h3 => by
    fin_cases i
    · exact h.1
    · exact h.2
    · exact absurd rfl h2
    · exact absurd rfl h3⟩

/-- The great circles of the planes `(0, 1)` and `(2, 3)` do not meet: a common point would be
the origin. -/
theorem disjoint_range_map_plane :
    Disjoint (range (map (plane 0 1 (by decide)))) (range (map (plane 2 3 (by decide)))) := by
  rw [range_map_plane_zero_one, range_map_plane_two_three, Set.disjoint_left]
  rintro x ⟨h2, h3⟩ ⟨h0, h1⟩
  have hx : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h0, h1, h2, h3] at hx
  norm_num at hx

end InstantonFloer.GreatCircle
