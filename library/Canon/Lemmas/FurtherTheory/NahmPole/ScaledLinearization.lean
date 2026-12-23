/-
The operator `y L` of a Nahm pole, inside and on the boundary.
-/
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic

/-!
# `L₀ = y L` up to the boundary

* Where `y > 0` the operator is `y` times the linearisation of the jets, so that it is elliptic
  uniformly degenerate exactly if `y L` is edge elliptic.
* Where `y L` is edge elliptic, its value at `y = 0` is the zero order coefficient on the value of
  the argument, and it is the limit from the interior of the values on every `C¹` argument.
-/

open Set Filter
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten.FurtherTheory

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}

/-- Where `y > 0` the value is `y` times the linearisation of the jets. -/
theorem scaledLinearization_of_pos (u : Coord → fieldValues G) {z : Coord} (hz : 0 < z 3) :
    scaledLinearization g F φ i u z = z 3 • linearization g F φ i z
      ((((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))).1,
          fun μ => (fderiv ℝ u z (Pi.single μ 1) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).1),
        (((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))).2,
          fun μ => (fderiv ℝ u z (Pi.single μ 1) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).2)) :=
  if_pos hz

/-- That `L₀` is elliptic uniformly degenerate is the same as that `y L` is edge elliptic. -/
theorem isEllipticUniformlyDegenerate_scaledLinearization_iff
    {o : Manifold.Orientation (𝓡∂ 4) W} :
    IsEllipticUniformlyDegenerate P o (scaledLinearization g F) ↔ IsEdgeElliptic g o F := by
  refine ⟨fun h φ hφ i hi => ?_, fun h φ hφ i hi => ?_⟩ <;>
    obtain ⟨L, hL, hLe⟩ := h φ hφ i hi <;>
    refine ⟨L, hL, fun u z hz hy hu => (hLe u z hz hy hu).trans ?_⟩
  · exact scaledLinearization_of_pos u hy
  · exact (scaledLinearization_of_pos u hy).symm

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The points with `y > 0` are dense near every point of a chart. -/
theorem nhdsWithin_pos_neBot {z : Coord} (hz : z ∈ domain φ) :
    (𝓝[domain φ ∩ {w | 0 < w 3}] z).NeBot := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hz' : z ∈ U ∩ {w : Coord | 0 ≤ w 3} := hUe ▸ hz
  have hc : Continuous fun t : ℝ => z + t • (Pi.single 3 1 : Coord) := by fun_prop
  refine ((inferInstance : (𝓝[>] (0 : ℝ)).NeBot).map
    fun t : ℝ => z + t • (Pi.single 3 1 : Coord)).mono (tendsto_nhdsWithin_iff.2
      ⟨by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hU.preimage hc).mem_nhds (by simpa using hz'.1))]
    with t (ht : 0 < t) htU
  have hy : 0 < (z + t • (Pi.single 3 1 : Coord)) 3 := by
    simpa using add_pos_of_nonneg_of_pos hz'.2 ht
  exact ⟨hUe.symm ▸ ⟨htU, hy.le⟩, hy⟩

/-- At `y = 0` the value is the limit from the interior of `y L` on the constant pair, wherever
this limit exists. -/
theorem scaledLinearization_of_tendsto (u : Coord → fieldValues G) {z : Coord}
    (hz : z ∈ domain φ) (hy : z 3 = 0) {v : Target 𝔸}
    (hv : Tendsto (fun w => w 3 • linearization g F φ i w
      (((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).1, 0), ((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).2, 0)))
      (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 v)) :
    scaledLinearization g F φ i u z = v := by
  have := nhdsWithin_pos_neBot (φ := φ) hz
  rw [scaledLinearization, if_neg hy.not_gt, if_pos ⟨hz, v, hv⟩]
  exact hv.limUnder_eq

/-- At `y = 0` the value is zero where that limit does not exist. -/
theorem scaledLinearization_of_not_tendsto (u : Coord → fieldValues G) {z : Coord}
    (hy : z 3 = 0)
    (hv : ∀ v : Target 𝔸, ¬ Tendsto (fun w => w 3 • linearization g F φ i w
      (((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).1, 0), ((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).2, 0)))
      (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 v)) :
    scaledLinearization g F φ i u z = 0 := by
  rw [scaledLinearization, if_neg hy.not_gt, if_neg fun h => h.2.elim hv]

/-- Where `y L` is edge elliptic the value at `y = 0` is linear and continuous in the value of the
argument, and on a `C¹` argument it is the limit of the values from the interior. -/
theorem exists_boundaryCoefficient [FiniteDimensional ℝ 𝔸]
    {o : Manifold.Orientation (𝓡∂ 4) W} (hell : IsEdgeElliptic g o F)
    (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i) :
    ∃ b : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] Target 𝔸,
      ContinuousOn b (domain φ) ∧ ∀ z ∈ domain φ, z 3 = 0 → ∀ u : Coord → fieldValues G,
        scaledLinearization g F φ i u z = b z (u z) ∧
          (ContDiff ℝ 1 u → Tendsto (scaledLinearization g F φ i u)
            (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (scaledLinearization g F φ i u z))) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hell.exists_coefficients hφ hi
  refine ⟨b, hb, fun z hz hy u => ?_⟩
  have := nhdsWithin_pos_neBot (φ := φ) hz
  have hle : 𝓝[domain φ ∩ {w | 0 < w 3}] z ≤ 𝓝[domain φ] z :=
    nhdsWithin_mono z inter_subset_left
  have hbz : ∀ p, Tendsto (fun w => b w p) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (b z p)) :=
    fun p => ((hb.clm_apply continuousOn_const) z hz).mono_left hle
  have heq : scaledLinearization g F φ i u z = b z (u z) := by
    refine scaledLinearization_of_tendsto u hz hy ((hbz _).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    refine (((hab w hw.1 hw.2 _ (u z).2 0 fun μ => zero_mem _).trans ?_).symm)
    simp
  refine ⟨heq, fun hu => ?_⟩
  set d : Fin 4 → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ w =>
    (fderiv ℝ u w (Pi.single μ 1) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))
  have hd : ∀ μ, Continuous (d μ) := fun μ =>
    continuous_subtype_val.comp ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hlim : Tendsto (fun w => ∑ μ, a μ w (w 3 • d μ w) + b w (u w))
      (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (∑ μ, a μ z (z 3 • d μ z) + b z (u z))) :=
    ((continuousOn_finsetSum _ fun μ _ =>
      (ha μ).clm_apply (((continuous_apply 3).smul (hd μ)).continuousOn)).add
        (hb.clm_apply (continuous_subtype_val.comp hu.continuous).continuousOn) z hz).mono_left hle
  simp only [hy, zero_smul, map_zero, Finset.sum_const_zero, zero_add] at hlim
  rw [heq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [scaledLinearization_of_pos u hw.2]
  exact (hab w hw.1 hw.2 _ (u w).2 (fun μ => d μ w) fun μ => (fderiv ℝ u w _).2).symm

end KapustinWitten.FurtherTheory
