/-
Charts of space onto the model rays at the vertices of a web.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LorentzRays

/-!
# Charts at the vertices

Any three distinct directions are carried to any other three by a conformal map of the sphere.  Such
maps come from the linear maps preserving the Lorentz form, and their radial extensions are
homeomorphisms of space, smooth with smooth inverse off the origin.  So at a vertex every web has a
chart onto the model tripod that is a diffeomorphism off the vertex, and in which the corner map is
in normal coordinates of space.

## Main results

* `GaugeAnalysis.WebAtlas.exists_vertexChart`: the chart at a vertex.
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- Three different rays are the image of the model rays by a homeomorphism of space that fixes the
origin and is smooth with smooth inverse off it, the radial extension of a Lorentz map. -/
theorem exists_homeomorph_rays {d : Fin 3 → E3} (hd : ∀ i, d i ≠ 0)
    (hr : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) :
    ∃ (Θ : E3 ≃ₜ E3) (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)), Θ 0 = 0 ∧
      (∀ x, x ≠ 0 → IsDiffeoAt Θ x ∧ IsDiffeoAt Θ.symm x) ∧
      (∀ p, p ∈ rays modelDirections ↔ Θ p ∈ rays d) ∧
      (∀ a b, lorentz (L a) (L b) = lorentz a b) ∧
      (∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) ∧
      ∀ x, Θ x = radial L x := by
  obtain ⟨L, hL, f1, f2, hLm⟩ := exists_lorentz_rays hd hr
  choose c hc hLm using hLm
  let Θ : E3 ≃ₜ E3 :=
    { toFun := radial L.toLinearMap
      invFun := radial L.symm.toLinearMap
      left_inv := radial_left_inverse L.symm_apply_apply f1
      right_inv := radial_left_inverse L.apply_symm_apply f2
      continuous_toFun := continuous_radial f1
      continuous_invFun := continuous_radial f2 }
  have hnorm1 : ∀ x, ‖Θ x‖ = ‖x‖ := norm_radial f1
  have hnorm2 : ∀ x, ‖Θ.symm x‖ = ‖x‖ := norm_radial f2
  refine ⟨Θ, L.toLinearMap, norm_eq_zero.1 (by rw [hnorm1]; simp), fun x hx => ⟨?_, ?_⟩,
    fun p => ?_, hL, f1, fun _ => rfl⟩
  · exact IsDiffeoAt.of_leftInverse (g := Θ.symm) (smoothNear_radial f1 hx)
      (smoothNear_radial f2 (norm_ne_zero_iff.1 (by rw [hnorm1]; simpa using hx))).differentiableAt
      (Eventually.of_forall Θ.symm_apply_apply)
  · exact IsDiffeoAt.of_leftInverse (g := Θ) (smoothNear_radial f2 hx)
      (smoothNear_radial f1 (norm_ne_zero_iff.1 (by rw [hnorm2]; simpa using hx))).differentiableAt
      (Eventually.of_forall Θ.apply_symm_apply)
  · have hray : ∀ (i : Fin 3) (t : ℝ), 0 ≤ t → Θ (t • modelDirections i) =
        t • ‖d i‖⁻¹ • d i := by
      intro i t ht
      rcases ht.eq_or_lt with rfl | ht'
      · rw [zero_smul, zero_smul]
        exact norm_eq_zero.1 (by rw [hnorm1]; simp)
      change radial L.toLinearMap _ = _
      have e : ((‖t • modelDirections i‖, t • modelDirections i) : ℝ × E3) =
          t • ((1 : ℝ), modelDirections i) := by
        simp [norm_smul, norm_modelDirections, abs_of_pos ht']
      rw [radial, e, LinearEquiv.coe_coe, map_smul, hLm]
      simp [norm_smul, norm_modelDirections, abs_of_pos ht', smul_smul]
      have := (hc i).ne'
      field_simp
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨i, t * ‖d i‖⁻¹, by positivity, by rw [hray i t ht, smul_smul]⟩
    · rintro ⟨i, t, ht, he⟩
      refine ⟨i, t * ‖d i‖, by positivity, Θ.injective ?_⟩
      rw [he, hray i _ (by positivity)]
      simp [smul_smul, norm_ne_zero_iff.2 (hd i)]

/-- At a vertex a web has a chart onto the model rays that is a diffeomorphism off the vertex and
whose domain contains no other vertex.  Near the vertex it is the radial extension of a Lorentz map
in smooth coordinates of space. -/
theorem exists_vertexChart (K : Web) {v : E3} (hv : v ∈ K.vertices) :
    ∃ φ : OpenPartialHomeomorph E3 E3, v ∈ φ.source ∧ φ v = 0 ∧
      (∀ x ∈ φ.source, x ∈ K.vertices → x = v) ∧
      (∀ x ∈ φ.source, x ≠ v → IsDiffeoAt φ x) ∧
      (∀ y ∈ φ.target, y ≠ 0 → IsDiffeoAt φ.symm y) ∧
      (∀ x ∈ φ.source, x ∈ K.carrier ↔ φ x ∈ rays modelDirections) ∧
      ∃ (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) (ψ : E3 → E3),
        (∀ a b, lorentz (L a) (L b) = lorentz a b) ∧
        (∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ ψ 0 ∧
        ∀ᶠ y in 𝓝 0, φ.symm y = ψ (radial L y) := by
  obtain ⟨d, hd, hr, -, ψ, hvψ, hψ0, hs, hs', hK⟩ := K.planar_vertex v hv
  obtain ⟨Θ, L, hΘ0, hΘd, hΘ, hL, hf, hΘL⟩ := exists_homeomorph_rays hd hr
  have hΘs0 : Θ.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, hΘ0]
  let φ := (ψ.transHomeomorph Θ.symm).restrOpen (K.vertices \ {v})ᶜ
    (K.finite_vertices.subset sdiff_subset).isClosed.isOpen_compl
  have hsrc : φ.source = ψ.source ∩ (K.vertices \ {v})ᶜ := rfl
  have hval : ∀ x, φ x = Θ.symm (ψ x) := fun x => rfl
  have hψd : ∀ x ∈ ψ.source, IsDiffeoAt ψ x := fun x hx =>
    IsDiffeoAt.of_leftInverse (g := ψ.symm) (SmoothNear.of_contDiffOn ψ.open_source hs hx)
      (SmoothNear.of_contDiffOn ψ.open_target hs' (ψ.map_source hx)).differentiableAt
      (by filter_upwards [ψ.open_source.mem_nhds hx] with y hy using ψ.left_inv hy)
  have hne : ∀ x ∈ φ.source, x ≠ v → ψ x ≠ 0 := fun x hx hxv h =>
    hxv (ψ.injOn hx.1 hvψ (h.trans hψ0.symm))
  have hdiff : ∀ x ∈ φ.source, x ≠ v → IsDiffeoAt φ x := fun x hx hxv =>
    IsDiffeoAt.comp (g := Θ.symm) (f := ψ) (hΘd _ (hne x hx hxv)).2 (hψd x hx.1)
  refine ⟨φ, ⟨hvψ, fun h => h.2 rfl⟩, by rw [hval, hψ0, hΘs0],
    fun x hx hxV => by_contra fun h => hx.2 ⟨hxV, h⟩, hdiff, fun y hy hy0 => ?_, fun x hx => ?_,
    L, ψ.symm, hL, hf, ?_, .of_forall fun y => ?_⟩
  · have hx := φ.map_target hy
    have hxv : φ.symm y ≠ v := fun h => hy0 (by rw [← φ.right_inv hy, h, hval, hψ0, hΘs0])
    obtain ⟨e, he, hex, -, hes⟩ := (hdiff _ hx hxv).exists_chart
    have hey : e (φ.symm y) = y := by rw [he, φ.right_inv hy]
    refine (hey ▸ hes _ (e.map_source hex)).congr ?_
    have hc : ∀ᶠ z in 𝓝 y, φ.symm z ∈ e.source :=
      (φ.continuousAt_symm hy).preimage_mem_nhds (e.open_source.mem_nhds hex)
    filter_upwards [φ.open_target.mem_nhds hy, hc] with z hz hze
    conv_rhs => rw [show z = e (φ.symm z) by rw [he, φ.right_inv hz]]
    exact (e.left_inv hze).symm
  · rw [hK x hx.1, hΘ, hval, Θ.apply_symm_apply]
  · exact ⟨{ ψ.symm.toPartialEquiv with
      open_source := ψ.open_target
      open_target := ψ.open_source
      contMDiffOn_toFun := hs'.contMDiffOn
      contMDiffOn_invFun := hs.contMDiffOn }, hψ0 ▸ ψ.map_source hvψ, fun _ _ => rfl⟩
  · exact congrArg ψ.symm (hΘL y)

end GaugeAnalysis.WebAtlas

end
