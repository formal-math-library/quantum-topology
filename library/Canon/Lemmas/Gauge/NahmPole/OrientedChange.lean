/-
Changes between oriented charts of a four-manifold with boundary.
-/
import Canon.Gauge.NahmPole.Chart
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Gauge.NahmPole.Extension
import Canon.Lemmas.Gauge.NahmPole.Covariance.Divergence

/-!
# Changes between oriented charts

The Jacobian of a change of coordinates of two oriented charts is continuous up to `y = 0`, has
positive determinant there too and moves one Gram matrix to the other; on a compact part of an
overlap the two normal coordinates are comparable.
-/

open Set Filter Module
open scoped Manifold ContDiff Bundle Topology Matrix

noncomputable section

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The Jacobian `∂z'^ν/∂z^μ` of the change of coordinates from `φ` to `ψ`, with the derivatives
taken within the overlap. -/
def chartJacobian (φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => fderivWithin ℝ (coords ψ ∘ param φ) (domain φ ∩ param φ ⁻¹' ψ.source) z
    (Pi.single μ 1) ν

variable [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Where `y > 0` it is the Jacobian of the change of coordinates. -/
theorem chartJacobian_eq_jacobianOf (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (hpos : 0 < z 3) (hzψ : param φ z ∈ ψ.source) :
    chartJacobian φ ψ z = jacobianOf (coords ψ ∘ param φ) z := by
  have hd : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩) inter_subset_left
  have h : domain φ ∩ param φ ⁻¹' ψ.source ∈ 𝓝 z := by
    have h' := overlap_mem_nhdsWithin hφ hz hzψ
    rwa [nhdsWithin_eq_nhds.2 hd] at h'
  funext μ ν
  simp only [chartJacobian, jacobianOf, fderivWithin_of_mem_nhds h]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The Jacobian is continuous up to the boundary. -/
theorem continuousOn_chartJacobian (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (μ ν : Fin 4) :
    ContinuousOn (fun z => chartJacobian φ ψ z μ ν) (domain φ ∩ param φ ⁻¹' ψ.source) :=
  (continuous_apply ν).comp_continuousOn
    (((contDiffOn_coords_param hφ hψ).continuousOn_fderivWithin (uniqueDiffOn_overlap hφ ψ)
      (by simp)).clm_apply continuousOn_const)

/-- The Gram matrices of two charts differ by the Jacobian. -/
theorem gram_eq_mul (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {z : Coord} (hz : z ∈ domain φ) (hzψ : param φ z ∈ ψ.source) :
    gram g φ z = chartJacobian φ ψ z * gram g ψ (coords ψ (param φ z)) *
      (chartJacobian φ ψ z)ᵀ := by
  let B : W → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun x => g.inner x
  have hB : B (param ψ (coords ψ (param φ z))) = B (param φ z) := congrArg B (param_coords hzψ)
  let u : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun a => frame ψ (coords ψ (param φ z)) a
  let f : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun a => frame φ z a
  have hf : ∀ μ, f μ = ∑ a, chartJacobian φ ψ z μ a • u a := fun μ =>
    frame_eq_sum hφ hψ hz hzψ μ
  have h2 : ∀ a b, gram g ψ (coords ψ (param φ z)) a b = B (param φ z) (u a) (u b) := fun a b =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ =>
      L (u a) (u b)) hB
  ext μ ν
  rw [show gram g φ z μ ν = B (param φ z) (f μ) (f ν) from rfl, hf μ, hf ν]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h2, map_sum, map_smul,
    _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The Jacobian of two oriented charts has positive determinant**, at `y = 0` too. -/
theorem det_chartJacobian_pos {o : Manifold.Orientation (𝓡∂ 4) W} (hφ : IsOrientedChart o φ)
    (hψ : IsOrientedChart o ψ) {z : Coord} (hz : z ∈ domain φ) (hzψ : param φ z ∈ ψ.source) :
    0 < (chartJacobian φ ψ z).det := by
  obtain ⟨b, hb, hbo⟩ := hφ.2 z hz
  obtain ⟨c, hc, hco⟩ := hψ.2 _ (coords_mem_domain hzψ)
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := b
  let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := c
  let O : W → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := fun x => o.toFun x
  have ho : c'.orientation = b'.orientation :=
    (show c'.orientation = O _ from hco).trans
      ((congrArg O (param_coords hzψ)).trans (show O _ = b'.orientation from hbo.symm))
  have hpos := (Basis.orientation_eq_iff_det_pos c' b').1 ho
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  have hexp : ∀ j, b' j = ∑ k, chartJacobian φ ψ z (σ j) (σ k) • c' k := fun j => by
    have h1 : b' j = (frame φ z (σ j) : EuclideanSpace ℝ (Fin 4)) := hb j
    have h2 : ∀ k, c' k = (frame ψ (coords ψ (param φ z)) (σ k) : EuclideanSpace ℝ (Fin 4)) := hc
    rw [h1, frame_eq_sum hφ.1 hψ.1 hz hzψ]
    refine (Fintype.sum_equiv σ _ _ fun k => ?_).symm
    rw [h2]
    rfl
  have hm : c'.toMatrix b' = (chartJacobian φ ψ z)ᵀ.submatrix σ σ := by
    ext i j
    rw [Basis.toMatrix_apply, hexp, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact congrFun (c'.repr_sum_self fun k => chartJacobian φ ψ z (σ j) (σ k)) i
  rwa [Basis.det_apply, hm, Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at hpos

/-- The Jacobian of the reverse change is the inverse matrix. -/
theorem chartJacobian_mul {o : Manifold.Orientation (𝓡∂ 4) W} (hφ : IsOrientedChart o φ)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ)
    (hzψ : param φ z ∈ ψ.source) :
    chartJacobian φ ψ z * chartJacobian ψ φ (coords ψ (param φ z)) = 1 := by
  obtain ⟨b, hb, -⟩ := hφ.2 z hz
  let f : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun μ => frame φ z μ
  have hli : LinearIndependent ℝ f := by
    have : f = (fun k => (b k : EuclideanSpace ℝ (Fin 4))) ∘
        (finCongr finrank_euclideanSpace_fin).symm := by
      funext μ; simp [f, hb]; rfl
    rw [this]
    exact b.linearIndependent.comp _ (Equiv.injective _)
  have hz' : coords ψ (param φ z) ∈ domain ψ := coords_mem_domain hzψ
  have hz'φ : param ψ (coords ψ (param φ z)) ∈ φ.source := by
    rw [param_coords hzψ]; exact param_mem_source hz
  have hback : coords φ (param ψ (coords ψ (param φ z))) = z := by
    rw [param_coords hzψ, coords_param hz]
  set J := chartJacobian φ ψ z
  set K := chartJacobian ψ φ (coords ψ (param φ z))
  ext μ ρ
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli
    (fun ρ => (J * K) μ ρ - (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ρ) ?_ ρ)
  let u : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun ν => frame ψ (coords ψ (param φ z)) ν
  have h1 : f μ = ∑ ν, J μ ν • u ν := frame_eq_sum hφ.1 hψ hz hzψ μ
  have h2 : ∀ ν, u ν = ∑ ρ, K ν ρ • f ρ := fun ν => by
    refine (frame_eq_sum hψ hφ.1 hz' hz'φ ν).trans ?_
    rw [hback]
    rfl
  have h3 : f μ = ∑ ρ, (J * K) μ ρ • f ρ := by
    rw [h1]
    simp only [h2, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  simp only [sub_smul, Finset.sum_sub_distrib, ← h3, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]

omit [IsManifold (𝓡∂ 4) ∞ W] [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The image of a part of an overlap under the change of coordinates lies in the reverse
overlap. -/
theorem image_coords_param_subset {K : Set Coord} (hK : K ⊆ domain φ ∩ param φ ⁻¹' ψ.source) :
    coords ψ ∘ param φ '' K ⊆ domain ψ ∩ param ψ ⁻¹' φ.source := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨coords_mem_domain (hK hz).2, ?_⟩
  rw [mem_preimage, Function.comp_apply, param_coords (hK hz).2]
  exact param_mem_source (hK hz).1

/-- On a compact part of an overlap the new normal coordinate is bounded by a multiple of the
old one. -/
theorem exists_coords_le_mul (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {K : Set Coord} (hK : IsCompact K)
    (hKsub : K ⊆ domain φ ∩ param φ ⁻¹' ψ.source) :
    ∃ C, 0 < C ∧ ∀ z ∈ K, coords ψ (param φ z) 3 ≤ C * z 3 := by
  have hzero : ∀ z ∈ K, z 3 ≤ 0 → coords ψ (param φ z) 3 = 0 := fun z hz h =>
    le_antisymm (not_lt.1 fun h' =>
      h.not_gt ((coords_param_pos_iff hφ hψ (hKsub hz).1 (hKsub hz).2).1 h'))
      (nonneg_of_mem_domain (coords_mem_domain (hKsub hz).2))
  suffices h : ∃ C, ∀ z ∈ K, coords ψ (param φ z) 3 ≤ C * z 3 by
    obtain ⟨C, hC⟩ := h
    exact ⟨max C 1, lt_max_of_lt_right one_pos, fun z hz => (hC z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg_of_mem_domain (hKsub hz).1))⟩
  refine hK.induction_on (p := fun s => ∃ C, ∀ z ∈ s ∩ K, coords ψ (param φ z) 3 ≤ C * z 3)
    ⟨0, by simp⟩ ?_ ?_ ?_ |>.imp fun C h z hz => h z ⟨hz, hz⟩
  · rintro s t hst ⟨C, hC⟩
    exact ⟨C, fun z hz => hC z ⟨hst hz.1, hz.2⟩⟩
  · rintro s t ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨max C D, fun z hz => ?_⟩
    have h0 := nonneg_of_mem_domain (hKsub hz.2).1
    rcases hz.1 with h | h
    · exact (hC z ⟨h, hz.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · exact (hD z ⟨h, hz.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  · intro p hp
    obtain ⟨r, hr⟩ : ∃ r, ∀ᶠ z in 𝓝[K] p, 0 < z 3 → coords ψ (param φ z) 3 / z 3 ≤ r := by
      rcases (nonneg_of_mem_domain (hKsub hp).1).lt_or_eq with h | h
      · have hc : ContinuousWithinAt (fun z => coords ψ (param φ z) 3 / z 3) K p :=
          ((((continuous_apply 3).comp_continuousOn
            (contDiffOn_coords_param hφ hψ).continuousOn).mono hKsub) p hp).div
            (continuous_apply 3).continuousWithinAt h.ne'
        exact ⟨_, (hc.eventually (ge_mem_nhds (lt_add_one _))).mono fun z hz _ => hz⟩
      · obtain ⟨l, hl⟩ := exists_tendsto_div_coords hψ hφ (hKsub hp).1 h.symm (hKsub hp).2
        refine ⟨l + 1, ?_⟩
        have h' := eventually_nhdsWithin_iff.1 (hl.eventually (ge_mem_nhds (lt_add_one l)))
        exact eventually_nhdsWithin_iff.2 (h'.mono fun z hz _ => hz)
    refine ⟨_, inter_mem self_mem_nhdsWithin hr, r, fun z hz => ?_⟩
    rcases (nonneg_of_mem_domain (hKsub hz.2).1).lt_or_eq with h | h
    · exact (div_le_iff₀ h).1 (hz.1.2 h)
    · rw [hzero z hz.2 h.ge, ← h, mul_zero]

/-- **On a compact part of an overlap the normal coordinates of the two charts are comparable.** -/
theorem exists_mul_le_coords_le_mul (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {K : Set Coord} (hK : IsCompact K)
    (hKsub : K ⊆ domain φ ∩ param φ ⁻¹' ψ.source) :
    ∃ c C, 0 < c ∧ 0 < C ∧
      ∀ z ∈ K, c * z 3 ≤ coords ψ (param φ z) 3 ∧ coords ψ (param φ z) 3 ≤ C * z 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_coords_le_mul hφ hψ hK hKsub
  obtain ⟨D, hD0, hD⟩ := exists_coords_le_mul hψ hφ
    (hK.image_of_continuousOn ((contDiffOn_coords_param hφ hψ).continuousOn.mono hKsub))
    (image_coords_param_subset hKsub)
  refine ⟨D⁻¹, C, inv_pos.2 hD0, hC0, fun z hz => ⟨?_, hC z hz⟩⟩
  have h := hD _ (mem_image_of_mem _ hz)
  rw [Function.comp_apply, param_coords (hKsub hz).2, coords_param (hKsub hz).1] at h
  rw [inv_mul_le_iff₀ hD0]
  exact h

end KapustinWitten

end
