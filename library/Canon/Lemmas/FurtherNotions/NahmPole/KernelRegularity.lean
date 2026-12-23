/-
Kernel elements where the fields are polyhomogeneous at the boundary.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.PoleWindowAt
import Canon.Lemmas.FurtherNotions.NahmPole.PolyhomogeneousGlue

/-!
# Regularity of kernel elements

Where the fields have a window of the Nahm pole and are polyhomogeneous, solutions of the linearised
equations are polyhomogeneous too.  Only the fields and the weight near the points looked at matter.

## Main results

* `FurtherNotions.NahmPole.isPolyhomogeneousIn_kernel`: the regularity theorem in a chart of an atlas.
-/

open Set MeasureTheory Gauge KapustinWitten KapustinWitten.StatementNotions
open FurtherTheory.NahmPole (param_mem_boundary)
open scoped Manifold ContDiff Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F : Fields P}

omit [CompactSpace W] [T2Space W] in
/-- A solution with a Nahm pole has a window at every boundary point. -/
theorem hasPoleWindow_of_isNahmPole (hG : IsCompactSimpleUnitaryGroup G) (hsol : IsSolution g o F)
    (hpole : IsNahmPole g o t F) {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) : HasPoleWindow g o t F x := by
  obtain ⟨ε, -, h⟩ := exists_isPoleWindow hG hsol hpole
  exact ⟨ε, h x hx⟩

/-- Fields that are polyhomogeneous in the charts of atlases whose closed core misses a closed set
are polyhomogeneous near the points off it. -/
theorem isRegularAt_of_forall_isPolyhomogeneousIn {Z : Set W} (hZ : IsClosed Z) (𝒰 : Atlas P o)
    (hF : ∀ (𝒱 : Atlas P o) (c : Fin 𝒱.size), Disjoint (closure (𝒱.core c)) Z →
      F.IsPolyhomogeneousIn 𝒱 c) {x : W} (hx : x ∉ Z) : IsRegularAt F x := by
  obtain ⟨c, hc⟩ := 𝒰.exists_mem_core x
  obtain ⟨S, hS, hxS, hSs, hSc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    ((𝒰.chart c).open_source.inter hZ.isOpen_compl)
    (singleton_subset_iff.2 ⟨𝒰.mem_source_of_mem_core hc, hx⟩)
  set 𝒱 := addChart 𝒰 (𝒰.isOrientedChart c) (𝒰.source_subset c) hS hSc
    (hSs.trans inter_subset_left)
  have hlast : 𝒱.core (Fin.last 𝒰.size) = S := by simp [𝒱, addChart]
  refine isRegularAt_of_isPolyhomogeneousIn (hF 𝒱 (Fin.last 𝒰.size) ?_) (hlast ▸ hxS rfl)
  rw [hlast]
  exact disjoint_left.2 fun y hy => (hSs hy).2

/-- **Regularity of the kernel.**  If near every boundary point of the closed core of a chart the
fields have a window of the Nahm pole and are polyhomogeneous, kernel elements whose component in
this chart is in `y^ν L²`, `-1/2 < ν < 3/2`, are polyhomogeneous in the chart. -/
theorem isPolyhomogeneousIn_kernel (hG : IsCompactSimpleUnitaryGroup G)
    (ht : IsPrincipalTriple G t) {𝒰 : Atlas P o} {c : Fin 𝒰.size}
    (hF : ∀ x ∈ closure (𝒰.core c), x ∈ (𝓡∂ 4).boundary W →
      HasPoleWindow g o t F x ∧ IsRegularAt F x)
    {lam nu : ℝ} (hnu : nu ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    {ψ : Fin 𝒰.size → Coord → (Fin 4 → Matrix n n ℂ) × (Fin 4 → Matrix n n ℂ)}
    (hψ : IsKernelElement g F 𝒰 lam ψ)
    (hL : MemLp (fun z => z 3 ^ (-nu) • ψ c z) 2 (volume.restrict (𝒰.region c))) :
    𝒰.IsPolyhomogeneousIn c (ψ c) := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨proj, cl, hm⟩ := exists_isPoleModel hG ht
  obtain ⟨f, hfψ, hf⟩ := exists_kernel_contDiffOn hm hψ c
  have hb : Bornology.IsBounded (𝒰.coreDomain c) :=
    (((𝒰.isCompact_closure_core c).image_of_continuousOn
      ((contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono
        (𝒰.closure_core_subset c))).isBounded).subset
      (subset_closure.trans closure_coreDomain_subset)
  refine ⟨f, hfψ, isPolyhomogeneousOn_of_forall_exists (exists_isOpen_coreDomain 𝒰 c) hb hf
    fun z₀ hz₀ h0 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := closure_coreDomain_subset hz₀
  have hxs := 𝒰.closure_core_subset c hx
  obtain ⟨⟨ε, φ, i, u, v, e, Ω, hxφ, hφ, hi, hcf, hxΩ, hΩd, hw⟩, hreg⟩ := hF x hx
    (param_coords hxs ▸ param_mem_boundary (𝒰.isOrientedChart c).1 (coords_mem_domain hxs) h0)
  obtain ⟨⟨V₁, hV₁, hxV₁, hA⟩, V₂, hV₂, hxV₂, hΦ⟩ := isPolyhomogeneousAt_gauge hw.isOpen hxΩ
    (hcf.contDiffOn_gauge.1.mono hΩd) (hcf.contDiffOn_gauge.2.mono hΩd)
    (hreg φ hφ.1 i hi hxφ).1 (hreg φ hφ.1 i hi hxφ).2
  have hΩ' : IsOpen (Ω ∩ V₁ ∩ V₂) := (hw.isOpen.inter hV₁).inter hV₂
  obtain ⟨S, hS, hxS, hSs, hSc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    ((contMDiffOn_coords hφ.1).continuousOn.isOpen_inter_preimage φ.open_source hΩ')
    (singleton_subset_iff.2 ⟨hxφ, ⟨hxΩ, hxV₁⟩, hxV₂⟩)
  have hp := isPolyhomogeneousOn_kernel hm hψ hnu hL hf hfψ hφ hi hcf
    (hw.mono_set hΩ' fun z hz => hz.1.1) (fun _ _ => rfl) (fun _ _ => rfl)
    ((HasFullExpansion.of_isPolyhomogeneousOn hV₁ hA).mono_set fun z hz => hz.1.2)
    ((HasFullExpansion.of_isPolyhomogeneousOn hV₂ hΦ).mono_set fun z hz => hz.2)
    hS hSc (subset_trans hSs inter_subset_left) fun z hz => by
      rw [← coords_param hz.1]
      exact (hSs (subset_closure hz.2)).2
  obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1
    (contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn S hS
  refine ⟨V, hV, (hVe.subset ⟨?_, coords_mem_domain hxs⟩).1, ?_⟩
  · rw [mem_preimage, param_coords hxs]
    exact hxS rfl
  · rwa [show V ∩ 𝒰.coreDomain c = 𝒰.coreDomain c ∩ param (𝒰.chart c) ⁻¹' S by
      rw [Atlas.coreDomain, ← inter_assoc, ← hVe]
      ext z
      simp only [mem_inter_iff]
      tauto]

end FurtherNotions.NahmPole

end
