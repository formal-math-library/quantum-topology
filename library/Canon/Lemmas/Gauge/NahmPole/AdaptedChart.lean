/-
Oriented charts round a point of a four-manifold with boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.LinearAlgebra.Orientation

/-!
# Oriented charts round a point

Either the preferred chart at a point or its reflection in a tangential coordinate is oriented on
a neighbourhood of the point, so every neighbourhood of a point contains the domain of an
oriented chart round it.

## Main results

* `KapustinWitten.exists_isOrientedChart_subset`: small oriented charts round every point.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace KapustinWitten

/-- Reversal of the first tangential coordinate. -/
def reflectFirst : Coord ≃L[ℝ] Coord :=
  ContinuousLinearEquiv.piCongrRight fun μ : Fin 4 =>
    if μ = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

theorem reflectFirst_apply (z : Coord) (μ : Fin 4) :
    reflectFirst z μ = if μ = 0 then -z μ else z μ := by
  simp only [reflectFirst, ContinuousLinearEquiv.piCongrRight_apply]
  split_ifs <;> rfl

theorem reflectFirst_reflectFirst (z : Coord) : reflectFirst (reflectFirst z) = z := by
  funext μ
  simp only [reflectFirst_apply]
  split_ifs <;> simp

/-- Reversal of the first tangential coordinate in the model half-space. -/
def reflectModel : EuclideanHalfSpace 4 ≃ₜ EuclideanHalfSpace 4 where
  toFun q := ⟨reorder (reflectFirst (reorder.symm q.1)), by
    rw [reorder_apply_zero, reflectFirst_apply, if_neg (by decide),
      ← reorder_apply_zero (reorder.symm q.1), reorder.apply_symm_apply]
    exact q.2⟩
  invFun q := ⟨reorder (reflectFirst (reorder.symm q.1)), by
    rw [reorder_apply_zero, reflectFirst_apply, if_neg (by decide),
      ← reorder_apply_zero (reorder.symm q.1), reorder.apply_symm_apply]
    exact q.2⟩
  left_inv q := Subtype.ext (by simp [reflectFirst_reflectFirst])
  right_inv q := Subtype.ext (by simp [reflectFirst_reflectFirst])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem contMDiff_reflectModel : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ reflectModel := by
  have h : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun q : EuclideanHalfSpace 4 =>
      (reflectModel q).1 :=
    ((reorder.contDiff.comp (reflectFirst.contDiff.comp reorder.symm.contDiff))).contMDiff.comp
      (𝓡∂ 4).contMDiff
  have h' := (𝓡∂ 4).contMDiffOn_symm.comp h.contMDiffOn
    (s := univ) fun q _ => mem_range_self (f := (𝓡∂ 4)) (reflectModel q)
  exact contMDiffOn_univ.1 (h'.congr fun q _ => ((𝓡∂ 4).left_inv (reflectModel q)).symm)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- A chart followed by the reflection is a chart. -/
theorem transHomeomorph_reflectModel_mem_maximalAtlas
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) :
    φ.transHomeomorph reflectModel ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W :=
  (φ.transHomeomorph reflectModel).mem_maximalAtlas_of_contMDiffOn
    (contMDiff_reflectModel.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hφ))
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp contMDiff_reflectModel.contMDiffOn
      fun _ hy => hy)

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
theorem coords_transHomeomorph_reflectModel (x : W) :
    coords (φ.transHomeomorph reflectModel) x = reflectFirst (coords φ x) :=
  reorder.symm_apply_apply _

/-- A chart inside the preferred chart at `x₀` that differs from it by a linear map has the
coordinate frame of that map, carried from `x₀`. -/
theorem tangentCoordChange_frame (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {x₀ : W}
    (hsub : ψ.source ⊆ (chartAt (EuclideanHalfSpace 4) x₀).source) (S : Coord ≃L[ℝ] Coord)
    (hS : ∀ x ∈ ψ.source, coords ψ x = S.symm (coords (chartAt (EuclideanHalfSpace 4) x₀) x))
    {z : Coord} (hz : z ∈ domain ψ) (μ : Fin 4) :
    tangentCoordChange (𝓡∂ 4) (param ψ z) x₀ (param ψ z) (frame ψ z μ) =
      reorder (S (Pi.single μ 1)) := by
  let φ₀ := chartAt (EuclideanHalfSpace 4) x₀
  have hφ₀ : φ₀ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W := IsManifold.chart_mem_maximalAtlas x₀
  let p := param ψ z
  have hp : p ∈ φ₀.source := hsub (param_mem_source hz)
  let O := domain ψ ∩ param ψ ⁻¹' φ₀.source
  have hO : ∀ w ∈ O, coords φ₀ (param ψ w) = S w := fun w hw => by
    have h := hS _ (param_mem_source hw.1)
    rw [coords_param hw.1] at h
    exact ((congrArg S h).trans (S.apply_symm_apply _)).symm
  have hd : fderivWithin ℝ (coords φ₀ ∘ param ψ) O z = (S : Coord →L[ℝ] Coord) := by
    rw [show fderivWithin ℝ (coords φ₀ ∘ param ψ) O z = fderivWithin ℝ (fun w => S w) O z from
      fderivWithin_congr hO (hO z ⟨hz, hp⟩)]
    exact S.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_overlap hψ φ₀ z ⟨hz, hp⟩)
  let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    tangentCoordChange (𝓡∂ 4) x₀ p p
  have hpar : param φ₀ = (extChartAt (𝓡∂ 4) x₀).symm ∘ reorder := rfl
  have hframe : ∀ ν, (frame φ₀ (coords φ₀ p) ν : EuclideanSpace ℝ (Fin 4)) =
      T (reorder (Pi.single ν 1)) := by
    intro ν
    have hw : coords φ₀ p ∈ domain φ₀ := coords_mem_domain hp
    have hr : reorder (coords φ₀ p) = extChartAt (𝓡∂ 4) x₀ p := reorder.apply_symm_apply _
    have hg : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4)
        (extChartAt (𝓡∂ 4) x₀).symm (range (𝓡∂ 4)) (reorder (coords φ₀ p)) :=
      mdifferentiableWithinAt_extChartAt_symm hw
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, Coord) (domain φ₀) (coords φ₀ p) :=
      (uniqueDiffOn_domain φ₀ _ hw).uniqueMDiffWithinAt
    have hc := mfderivWithin_comp (coords φ₀ p) hg
      (reorder.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt
        (s := domain φ₀))
      (fun w hw' => extChartAt_target_subset_range x₀ hw') hu
    rw [mfderivWithin_eq_fderivWithin,
      reorder.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_domain φ₀ _ hw),
      hr, Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange hp] at hc
    unfold frame
    rw [hpar, hc]
    rfl
  have key : (frame ψ z μ : EuclideanSpace ℝ (Fin 4)) = T (reorder (S (Pi.single μ 1))) := by
    rw [frame_eq_sum hψ hφ₀ hz hp μ, hd]
    conv_rhs => rw [pi_eq_sum_univ' (S (Pi.single μ 1))]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun ν _ => congrArg _ (hframe ν)
  have hx₀ : p ∈ (extChartAt (𝓡∂ 4) x₀).source := by rwa [extChartAt_source]
  rw [key]
  show tangentCoordChange (𝓡∂ 4) p x₀ p (tangentCoordChange (𝓡∂ 4) x₀ p p
    (reorder (S (Pi.single μ 1)))) = _
  rw [tangentCoordChange_comp ⟨⟨hx₀, mem_extChartAt_source p⟩, hx₀⟩, tangentCoordChange_self hx₀]

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
private theorem exists_orientation_eq
    (σ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    ∃ S : Coord ≃L[ℝ] Coord, (S = ContinuousLinearEquiv.refl ℝ Coord ∨ S = reflectFirst) ∧
      (((Pi.basisFun ℝ (Fin 4)).map (S.trans reorder).toLinearEquiv).reindex
        (finCongr finrank_euclideanSpace_fin).symm).orientation = σ := by
  let b : (Coord ≃L[ℝ] Coord) → Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (EuclideanSpace ℝ (Fin 4)) := fun S =>
    ((Pi.basisFun ℝ (Fin 4)).map (S.trans reorder).toLinearEquiv).reindex
      (finCongr finrank_euclideanSpace_fin).symm
  have hb : ∀ S j, b S j =
      reorder (S (Pi.single (finCongr finrank_euclideanSpace_fin j) 1)) := fun S j => by
    simp [b]
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) :=
    (finCongr finrank_euclideanSpace_fin).symm 0
  have hflip : b reflectFirst =
      (b (.refl ℝ Coord)).unitsSMul (Function.update 1 i₀ (-1)) := by
    refine Basis.eq_of_apply_eq fun j => ?_
    rw [Basis.unitsSMul_apply, hb, hb]
    by_cases hj : j = i₀
    · subst hj
      rw [Function.update_self, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
        ← map_neg]
      refine congrArg reorder (funext fun ν => ?_)
      simp only [i₀, Equiv.apply_symm_apply, reflectFirst_apply]
      by_cases hν : ν = 0 <;> simp [hν]
    · rw [Function.update_of_ne hj, Pi.one_apply, one_smul]
      refine congrArg reorder (funext fun ν => ?_)
      have h0 : finCongr finrank_euclideanSpace_fin j ≠ (0 : Fin 4) := fun h =>
        hj ((finCongr finrank_euclideanSpace_fin).injective
          (by rw [h, Equiv.apply_symm_apply]))
      simp only [reflectFirst_apply]
      split_ifs with hν
      · subst hν
        rw [ContinuousLinearEquiv.refl_apply, Pi.single_eq_of_ne h0.symm, neg_zero]
      · rfl
  rcases (b (.refl ℝ Coord)).orientation_eq_or_eq_neg σ with h | h
  · exact ⟨_, .inl rfl, h.symm⟩
  · refine ⟨reflectFirst, .inr rfl, ?_⟩
    change (b reflectFirst).orientation = σ
    rw [hflip, Basis.orientation_neg_single, h]

/-- Every neighbourhood of a point contains the domain of an oriented chart round it. -/
theorem exists_isOrientedChart_subset (o : Manifold.Orientation (𝓡∂ 4) W) {x₀ : W} {U : Set W}
    (hU : U ∈ 𝓝 x₀) : ∃ φ, x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ IsOrientedChart o φ := by
  let φ₀ := chartAt (EuclideanHalfSpace 4) x₀
  have hφ₀ : φ₀ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W := IsManifold.chart_mem_maximalAtlas x₀
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem hU (inter_mem (o.locally_const x₀)
    (φ₀.open_source.mem_nhds (mem_chart_source _ x₀))))
  obtain ⟨S, hS, hor⟩ := exists_orientation_eq (o.toFun x₀)
  obtain ⟨ψ₀, hψ₀, hψs, hψc⟩ : ∃ ψ₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4),
      ψ₀ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧ ψ₀.source = φ₀.source ∧
        ∀ x, coords ψ₀ x = S.symm (coords φ₀ x) := by
    rcases hS with rfl | rfl
    · exact ⟨φ₀, hφ₀, rfl, fun x => rfl⟩
    · refine ⟨_, transHomeomorph_reflectModel_mem_maximalAtlas hφ₀, rfl, fun x => ?_⟩
      rw [coords_transHomeomorph_reflectModel, ContinuousLinearEquiv.eq_symm_apply,
        reflectFirst_reflectFirst]
  let ψ := ψ₀.restr O
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W := restr_mem_maximalAtlas _ hψ₀ hO
  have hsrc : ψ.source = φ₀.source ∩ O := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hO, hψs]
  refine ⟨ψ, ?_, ?_, hψ, fun z hz => ?_⟩
  · rw [hsrc]
    exact ⟨mem_chart_source _ x₀, hxO⟩
  · rw [hsrc]
    exact fun x hx => (hOsub hx.2).1
  have hp : param ψ z ∈ ψ.source := param_mem_source hz
  have hpO : param ψ z ∈ O := (hsrc.subset hp).2
  obtain ⟨A, hA, ho⟩ := (hOsub hpO).2.1
  have hframe := tangentCoordChange_frame hψ (hsrc.trans_subset inter_subset_left) S
    (fun x _ => hψc x) hz
  let v₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    ((Pi.basisFun ℝ (Fin 4)).map (S.trans reorder).toLinearEquiv).reindex
      (finCongr finrank_euclideanSpace_fin).symm
  have hv₀ : ∀ j, v₀ j = reorder (S (Pi.single (finCongr finrank_euclideanSpace_fin j) 1)) :=
    fun j => by simp [v₀]
  let v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) x₀) := v₀
  refine ⟨v.map A.symm, fun j => A.injective ?_, ?_⟩
  · rw [Basis.map_apply, LinearEquiv.apply_symm_apply, hA, hframe]
    exact hv₀ j
  · rw [Basis.orientation_map, show v.orientation = o.toFun x₀ from hor, ← ho,
      ← _root_.Orientation.map_symm]
    exact (_root_.Orientation.map _ A).symm_apply_apply _

end KapustinWitten

end
