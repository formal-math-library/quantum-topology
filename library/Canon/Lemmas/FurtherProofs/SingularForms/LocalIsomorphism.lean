/-
Isomorphisms of bundles over the double cover of the three-sphere near the link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ByFrames
import Canon.Lemmas.FurtherProofs.SingularForms.ParallelPairs
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Isomorphisms of bundles near the link

Let two manifolds with bundles lie over open parts of the three-sphere which agree near a point, and
let a gauge transformation carry the connection of one to that of the other, up to a smooth form
over the orbifold: it is a combination of functions which carry the connections to each other, with
smooth real coefficients.  Then it is an isomorphism of the bundles, which extends to the points
over the link.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.exists_isCovered`: near points where the bundles are
  flat.
* `FurtherProofs.InstantonKnot.IsReading.isCovered`: over the open part of the sphere.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 3}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [BoundarylessManifold I' M] {T' : MetricFrame I' M 3}
  {V V' W B : Set ℍ[ℝ]} {G R G' R' : Gram} {A A' : Form}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {p : N → ℍ[ℝ]} {p' : M → ℍ[ℝ]} {y : N}
  {e : OpenPartialHomeomorph N M}

/-- **Isomorphisms near a point** at which the bundles are flat. -/
theorem IsReading.exists_isCovered (h : IsReading V G A R F p) (h' : IsReading V' G' A' R' F' p')
    (hre : ∀ a, ∀ x ∈ V, (A a x).re = 0) (hre' : ∀ a, ∀ x ∈ V', (A' a x).re = 0)
    (he : ContMDiffOn I I' ∞ e e.source) (hpe : ∀ z ∈ e.source, p' (e z) = p z) (hy : y ∈ e.source)
    (hF : ∀ᶠ z in 𝓝 y, ∀ i j, F.curvatureMap i j z = 0)
    (hF' : ∀ᶠ z in 𝓝 (e y), ∀ i j, F'.curvatureMap i j z = 0) (hD : Dense (p ⁻¹' V))
    (hO : ∀ U ∈ 𝓝 y, ∃ O, IsOpen O ∧ y ∈ O ∧ O ⊆ U ∧ IsPreconnected (O ∩ p ⁻¹' V))
    {ι : Type*} [Fintype ι] {c : ι → ℍ[ℝ] → ℝ} {u : ι → ℍ[ℝ] → ℍ[ℝ]}
    (hB : IsOpen B) (hyB : p y ∈ B) (hc : ∀ i, ContDiffOn ℝ ∞ (c i) B) (hW : IsOpen W)
    (hBW : V ∩ B ⊆ V' ∩ W) (hu : ∀ i, IsIntertwiner (radialForm A) (radialForm A') W (u i))
    {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ z, p z ∈ V ∩ B → ∀ q,
      U z q = star (∑ i, c i (p z) • u i (p z)) * q * ∑ i, c i (p z) • u i (p z)) :
    ∃ (O : Set N) (hO : IsOpen O) (U' : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), y ∈ O ∧
      F.IsCovered F'.toMetricBundle (e.restrOpen O hO) U' ∧ ∀ z ∈ O, p z ∈ V → U' z = U z := by
  have hp : Continuous p := h.contMDiff.continuous
  have hVo : IsOpen (p ⁻¹' V) := by
    have h1 : p ⁻¹' V = p ⁻¹' {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} := by
      ext z
      simp [h.norm_eq_one z]
    exact h1 ▸ h.isOpen.preimage hp
  by_contra hG
  obtain ⟨O₁, P, hO₁, hy₁, hP⟩ := MetricBundle.exists_parallelFrame hF
  obtain ⟨O₂, Q, hO₂, hy₂, hQ⟩ := MetricBundle.exists_parallelFrame hF'
  obtain ⟨O, hOo, hyO, hOU, hOc⟩ := hO (O₁ ∩ (e.source ∩ e ⁻¹' O₂) ∩ p ⁻¹' B)
    (((hO₁.inter (e.isOpen_inter_preimage hO₂)).inter (hB.preimage hp)).mem_nhds
      ⟨⟨hy₁, hy, hy₂⟩, hyB⟩)
  have hOD : IsOpen (O ∩ p ⁻¹' V) := hOo.inter hVo
  obtain ⟨z₀, hz₀O, hz₀V⟩ := hD.inter_open_nonempty O hOo ⟨y, hyO⟩
  -- the maps in the parallel frames
  let κ (i k : ι) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ((Q (e z₀)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (u i (p z₀)))) ∘L
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (u k (p z₀))) ∘L (P z₀ : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  have hκ (i k : ι) (z : N) (hz : z ∈ O ∩ p ⁻¹' V) (q : ℍ[ℝ]) :
      Q (e z) (κ i k q) = star (u i (p z)) * P z q * u k (p z) := by
    refine ext_inner_right ℝ fun w => ?_
    obtain ⟨b, rfl⟩ := (Q (e z)).surjective w
    have hOU' {z} (hz : z ∈ O ∩ p ⁻¹' V) := hOU hz.1
    rw [LinearIsometryEquiv.inner_map_map, ← h.inner_eq h' hre hre' (hu i) (hu k) hW hOD hOc
      (fun z hz => ⟨⟨hz.2, (hBW ⟨hz.2, (hOU hz.1).2⟩).1⟩, (hBW ⟨hz.2, (hOU hz.1).2⟩).2⟩)
      (fun z hz => ((he.contMDiffAt (e.open_source.mem_nhds (hOU hz.1).1.2.1)).mdifferentiableAt
        (by simp))) (fun z hz => hpe z (hOU hz.1).1.2.1) (fun z hz => hP q z (hOU hz.1).1.1)
        (fun z hz => hQ b (e z) (hOU hz.1).1.2.2) ⟨hz₀O, hz₀V⟩ hz, ← (Q (e z₀)).inner_map_map]
    congr 1
    exact ((Q (e z₀)).apply_symm_apply _).trans (mul_assoc _ _ _).symm
  let K (z : N) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ∑ i, ∑ k, (c i (p z) * c k (p z)) • κ i k
  have hKa (z : N) (q : ℍ[ℝ]) : K z q = ∑ i, ∑ k, (c i (p z) * c k (p z)) • κ i k q := by
    simp [K]
  have hK (z : N) (hz : z ∈ O ∩ p ⁻¹' V) (q : ℍ[ℝ]) : Q (e z) (K z q) = U z (P z q) := by
    have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
    rw [hU z ⟨hz.2, (hOU hz.1).2⟩, star_sum, Finset.sum_mul, Finset.sum_mul_sum, hKa, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hκ i k z hz, star_smul, star_trivial (c i (p z)), smul_mul_assoc,
      smul_mul_smul_comm]
  have hKs (z : N) (hz : z ∈ O) (q : ℍ[ℝ]) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => K z q) z := by
    have h1 (i : ι) : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => c i (p z)) z :=
      ((hc i).contDiffAt (hB.mem_nhds (hOU hz).2)).comp_contMDiffAt h.contMDiff.contMDiffAt
    simp only [hKa]
    exact contMDiffAt_finsetSum fun i _ => contMDiffAt_finsetSum fun k _ =>
      ((h1 i).mul (h1 k)).smul contMDiffAt_const
  have hKn (z : N) (hz : z ∈ O) (q : ℍ[ℝ]) : ‖K z q‖ = ‖q‖ := by
    refine tendsto_nhds_unique_of_frequently_eq (hKs z hz q).continuousAt.norm.tendsto
      tendsto_const_nhds (((mem_closure_iff_frequently.1 (hD z)).and_eventually
        (hOo.mem_nhds hz)).mono fun w hw => ?_)
    rw [← (Q (e w)).norm_map, hK w ⟨hw.2, hw.1⟩, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  refine hG ?_
  classical
  let K' (z : N) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if hz : z ∈ O then LinearIsometry.toLinearIsometryEquiv
    ⟨(K z).toLinearMap, hKn z hz⟩ rfl else LinearIsometryEquiv.refl ℝ ℍ[ℝ]
  have hK' (z : N) (hz : z ∈ O) (q : ℍ[ℝ]) : K' z q = K z q := by
    simp only [K', dif_pos hz]
    rfl
  refine ⟨O, hOo, _, hyO, MetricBundle.isCovered_of_frames (P := P) (Q := Q) (K := K')
    (he.mono inter_subset_left) (fun q z hz => (hP q z (hOU hz.2).1.1).1)
    (fun q z hz => (hQ q (e z) (hOU hz.2).1.2.2).1) fun q z hz =>
      (hKs z hz.2 q).congr_of_eventuallyEq ?_, fun z hz hzV => ?_⟩
  · filter_upwards [hOo.mem_nhds hz.2] with w hw using hK' w hw q
  · refine LinearIsometryEquiv.ext fun q => ?_
    obtain ⟨q, rfl⟩ := (P z).surjective q
    rw [← hK z ⟨hz, hzV⟩, ← hK' z hz]
    simp

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] [FiniteDimensional ℝ E']
  [BoundarylessManifold I' M] in
/-- **Isomorphisms over the open part** of the sphere. -/
theorem IsReading.isCovered (h : IsReading V G A R F p) (h' : IsReading V' G' A' R' F' p')
    (he : ContMDiffOn I I' ∞ e e.source) (hpe : ∀ z ∈ e.source, p' (e z) = p z)
    (hV : ∀ z ∈ e.source, p z ∈ V ∩ V') {g : ℍ[ℝ] → ℍ[ℝ]} (hg : SmoothOn g V)
    {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ z ∈ e.source, ∀ q, U z q = star (g (p z)) * q * g (p z)) :
    F.IsCovered F'.toMetricBundle e U := by
  refine MetricBundle.isCovered_of_frames (P := fun _ => .refl ℝ ℍ[ℝ]) (Q := fun _ => .refl ℝ ℍ[ℝ])
    (K := U) he (fun q z hz => h.isSmoothAt_comp (g := fun _ => q) contDiffOn_const (hV z hz).1)
    (fun q z hz => h'.isSmoothAt_comp (g := fun _ => q) contDiffOn_const ?_) fun q z hz => ?_
  · rw [hpe z hz]
    exact (hV z hz).2
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => g (p z)) z := h.contMDiffAt_comp hg (hV z hz).1
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => star (g (p z))) z :=
      conjugation.contDiff.contMDiff.contMDiffAt.comp z h1
    refine ((contDiff_fst.mul contDiff_snd).contDiffAt.comp_contMDiffAt
      (((contDiff_fst.mul contDiff_snd).contDiffAt.comp_contMDiffAt
        (h2.prodMk_space (contMDiffAt_const (c := q)))).prodMk_space h1)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hz] with w hw using hU w hw q

end FurtherProofs.InstantonKnot
