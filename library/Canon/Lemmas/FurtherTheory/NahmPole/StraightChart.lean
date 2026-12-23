/-
Oriented charts that straighten a link round one of its points.
-/
import Canon.Gauge.NahmPole.Knot.IteratedEdge
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart
import Canon.Lemmas.Gauge.NahmPole.OrientedChange

/-!
# Oriented straightening charts

A chart is oriented where the Jacobian of its change to an oriented chart has positive
determinant.  So either a straightening chart or its reflection along the link, which straightens
too, is oriented near a given point of the link.

## Main results

* `KapustinWitten.exists_isOrientedChart_isStraightAlong`: such a chart round every point.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ ψ χ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- A chart with positive Jacobian to an oriented chart is oriented. -/
theorem isOrientedChart_of_det_pos (hφ : IsOrientedChart o φ)
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hsub : χ.source ⊆ φ.source)
    (hpos : ∀ z ∈ domain χ, 0 < (chartJacobian χ φ z).det) : IsOrientedChart o χ := by
  refine ⟨hχ, fun z hz => ?_⟩
  have hzφ : param χ z ∈ φ.source := hsub (param_mem_source hz)
  obtain ⟨c, hc, hco⟩ := hφ.2 _ (coords_mem_domain hzφ)
  let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := c
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4) :=
    fun j => frame χ z (σ j)
  have hexp : ∀ j, v j = ∑ k, chartJacobian χ φ z (σ j) (σ k) • c' k := fun j => by
    have h2 : ∀ k, c' k = (frame φ (coords φ (param χ z)) (σ k) : EuclideanSpace ℝ (Fin 4)) := hc
    show (frame χ z (σ j) : EuclideanSpace ℝ (Fin 4)) = _
    rw [frame_eq_sum hχ hφ.1 hz hzφ]
    refine (Fintype.sum_equiv σ _ _ fun k => ?_).symm
    rw [h2]
    rfl
  have hm : c'.toMatrix v = (chartJacobian χ φ z)ᵀ.submatrix σ σ := by
    ext i j
    rw [Basis.toMatrix_apply, hexp, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact congrFun (c'.repr_sum_self fun k => chartJacobian χ φ z (σ j) (σ k)) i
  have hdet : 0 < c'.det v := by
    rw [Basis.det_apply, hm, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
    exact hpos z hz
  obtain ⟨hli, hsp⟩ := (c'.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hdet.ne')
  let b' := Basis.mk hli hsp.ge
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (TangentSpace (𝓡∂ 4) (param χ z)) := b'
  refine ⟨b, fun j => congrFun (Basis.coe_mk hli hsp.ge) j, ?_⟩
  have hb : c'.orientation = b'.orientation := by
    refine (Basis.orientation_eq_iff_det_pos c' b').2 ?_
    rwa [Basis.coe_mk]
  let O : W → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := fun x => o.toFun x
  show b'.orientation = O (param χ z)
  exact hb.symm.trans ((show c'.orientation = O _ from hco).trans (congrArg O (param_coords hzφ)))

/-- The Jacobian of a linear change. -/
def linearJacobian (S : Coord ≃L[ℝ] Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ k => S (Pi.single μ 1) k

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- If the coordinates of `ψ` are a linear map `S` of those of `χ`, the Jacobian from `χ` is that
of `S` times the one from `ψ`. -/
theorem chartJacobian_linear (hχ : χ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hsub : χ.source ⊆ ψ.source ∩ φ.source) (S : Coord ≃L[ℝ] Coord)
    (hS : ∀ x ∈ χ.source, coords ψ x = S (coords χ x)) {z : Coord} (hz : z ∈ domain χ) :
    chartJacobian χ φ z = linearJacobian S * chartJacobian ψ φ (S z) := by
  set O := domain χ ∩ param χ ⁻¹' φ.source
  set O' := domain ψ ∩ param ψ ⁻¹' φ.source
  have hp : ∀ w ∈ domain χ, S w = coords ψ (param χ w) := fun w hw => by
    rw [hS _ (param_mem_source hw), coords_param hw]
  have hpar : ∀ w ∈ domain χ, param ψ (S w) = param χ w := fun w hw => by
    rw [hp w hw, param_coords (hsub (param_mem_source hw)).1]
  have hmaps : MapsTo S O O' := fun w hw => by
    refine ⟨?_, ?_⟩
    · rw [hp w hw.1]
      exact coords_mem_domain (hsub (param_mem_source hw.1)).1
    · rw [mem_preimage, hpar w hw.1]
      exact hw.2
  have hzO : z ∈ O := ⟨hz, (hsub (param_mem_source hz)).2⟩
  have hT : HasFDerivWithinAt (coords φ ∘ param ψ)
      (fderivWithin ℝ (coords φ ∘ param ψ) O' (S z)) O' (S z) :=
    ((contDiffOn_coords_param hψ hφ _ (hmaps hzO)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have hd : fderivWithin ℝ (coords φ ∘ param χ) O z =
      (fderivWithin ℝ (coords φ ∘ param ψ) O' (S z)).comp (S : Coord →L[ℝ] Coord) :=
    ((hT.comp z S.hasFDerivAt.hasFDerivWithinAt hmaps).congr
      (fun w hw => by simp [hpar w hw.1]) (by simp [hpar z hz])).fderivWithin
      (uniqueDiffOn_overlap hχ φ z hzO)
  ext μ ν
  rw [Matrix.mul_apply]
  show fderivWithin ℝ (coords φ ∘ param χ) O z (Pi.single μ 1) ν = _
  rw [hd, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [pi_eq_sum_univ' ((S : Coord →L[ℝ] Coord) (Pi.single μ 1))]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The reflection in the first coordinate reverses orientation. -/
theorem det_linearJacobian_reflectFirst : (linearJacobian reflectFirst).det = -1 := by
  have h : linearJacobian reflectFirst = Matrix.diagonal ![-1, 1, 1, 1] := by
    ext μ k
    simp only [linearJacobian, reflectFirst_apply]
    fin_cases μ <;> fin_cases k <;> simp
  rw [h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- **An oriented chart straightening a link round one of its points.** -/
theorem exists_isOrientedChart_isStraightAlong (o : Manifold.Orientation (𝓡∂ 4) W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {S : Set W} (hS : IsStraightAlong ψ S) {x : W}
    (hx : x ∈ ψ.source) :
    ∃ χ, IsOrientedChart o χ ∧ x ∈ χ.source ∧ χ.source ⊆ ψ.source ∧ IsStraightAlong χ S := by
  obtain ⟨φ, hxφ, hφψ, hφ⟩ := exists_isOrientedChart_subset o (ψ.open_source.mem_nhds hx)
  set D := fun z => (chartJacobian ψ φ z).det
  have hDc : ContinuousOn D (domain ψ ∩ param ψ ⁻¹' φ.source) := by
    simp only [D, Matrix.det_apply]
    exact continuousOn_finsetSum _ fun p _ => (continuousOn_finsetProd _ fun i _ =>
      continuousOn_chartJacobian hψ hφ.1 _ _).const_smul _
  set z₀ := coords ψ x
  have hz₀ : z₀ ∈ domain ψ ∩ param ψ ⁻¹' φ.source :=
    ⟨coords_mem_domain hx, by rw [mem_preimage, param_coords hx]; exact hxφ⟩
  have hne : D z₀ ≠ 0 := by
    have h := congrArg Matrix.det (chartJacobian_mul hφ hψ (coords_mem_domain hxφ)
      (by rwa [param_coords hxφ]))
    rw [param_coords hxφ, Matrix.det_mul, Matrix.det_one] at h
    exact right_ne_zero_of_mul_eq_one h
  have hcomp : ContinuousOn (fun y => D (coords ψ y)) φ.source :=
    hDc.comp ((contMDiffOn_coords hψ).continuousOn.mono hφψ) fun y hy =>
      ⟨coords_mem_domain (hφψ hy), by rw [mem_preimage, param_coords (hφψ hy)]; exact hy⟩
  -- the straightening chart, or its reflection, with its sign
  obtain ⟨ψ', T, hψ', hsrc, hcr, hT, hax⟩ : ∃ (ψ' : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
      (T : Coord ≃L[ℝ] Coord), ψ' ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧ ψ'.source = ψ.source ∧
      (∀ y, coords ψ y = T (coords ψ' y)) ∧ 0 < (linearJacobian T).det * D z₀ ∧
      IsStraightAlong ψ' S := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨_, reflectFirst, transHomeomorph_reflectModel_mem_maximalAtlas hψ, rfl,
        fun y => by rw [coords_transHomeomorph_reflectModel, reflectFirst_reflectFirst], ?_,
        fun y hy => ?_⟩
      · rw [det_linearJacobian_reflectFirst]
        linarith
      · simp only [coords_transHomeomorph_reflectModel, reflectFirst_apply, Fin.reduceEq,
          if_false]
        exact hS y hy
    · refine ⟨ψ, .refl ℝ Coord, hψ, rfl, fun y => rfl, ?_, hS⟩
      rw [show linearJacobian (.refl ℝ Coord) = 1 by
        ext μ k; simp [linearJacobian, Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one,
        one_mul]
      exact h
  set O := φ.source ∩ (fun y => (linearJacobian T).det * D (coords ψ y)) ⁻¹' Ioi 0
  have hO : IsOpen O :=
    (hcomp.const_smul (linearJacobian T).det).isOpen_inter_preimage φ.open_source isOpen_Ioi
  have hxO : x ∈ O := ⟨hxφ, hT⟩
  have hsrc' : (ψ'.restr O).source = ψ.source ∩ O := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hO, hsrc]
  have hχ := restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 4)) hψ' hO
  refine ⟨ψ'.restr O, isOrientedChart_of_det_pos hφ hχ (fun y hy => (hsrc'.subset hy).2.1)
    fun z hz => ?_, hsrc'.superset ⟨hx, hxO⟩, fun y hy => (hsrc'.subset hy).1,
    fun y hy => hax y (hsrc.superset (hsrc'.subset hy).1)⟩
  have hy := param_mem_source hz
  have hzS : T z = coords ψ (param (ψ'.restr O) z) := by
    rw [hcr]
    exact congrArg T (coords_param hz).symm
  rw [chartJacobian_linear hχ hψ hφ.1
    (fun y hy => ⟨(hsrc'.subset hy).1, (hsrc'.subset hy).2.1⟩) T (fun y _ => hcr y) hz,
    Matrix.det_mul, hzS]
  exact (hsrc'.subset hy).2.2

end KapustinWitten

end
