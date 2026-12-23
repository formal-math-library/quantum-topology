/-
The kernel read in charts against forms supported in a chart.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Homotopy
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Localisation
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Manifold.Orientation.Prod

/-!
# A kernel against forms supported in a chart

A compactly supported scalar form on three-space gives, through a chart, a parallel section and a
vector of the Lie algebra, a smooth form with values in the adjoint bundle.  For such a form the
defining identity of a propagator kernel reads: the form `d* φ` in a chart and a parallel section
is the integral over the coordinates of the second point of the kernel read in the two charts,
paired with the reading of the form.

## Main definitions

* `Gauge.AxelrodSinger.chartExtension`: the form given by a scalar form in a chart.

## Main results

* `Gauge.AxelrodSinger.isAdjointForm_chartExtension`, its reading and that of its derivative.
* `Gauge.AxelrodSinger.bilin_formInChartB_twistedCodiff`: the kernel in charts.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite MeasureTheory Module Set Filter Manifold.LocalCohomology
open Jacobi.ConfigurationPartition (coordinateSign)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}

omit [FiniteDimensional ℝ E] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space G] [CompactSpace G] in
/-- A choice of points over all points of the base that agrees with the section on a set. -/
theorem exists_lift {W : Set M} {t : M → P.E} (ht : ∀ x ∈ W, P.proj (t x) = x) :
    ∃ q : M → P.E, (∀ y, P.proj (q y) = y) ∧ ∀ y ∈ W, q y = t y := by
  classical
  choose lift hlift using P.surjective_proj
  refine ⟨fun y => if y ∈ W then t y else lift y, fun y => ?_, fun y hy => if_pos hy⟩
  show P.proj (if y ∈ W then t y else lift y) = y
  split_ifs with hy
  · exact ht y hy
  · exact hlift y

variable {k : ℕ} {W : Set M} {t : M → P.E} {c : M}

/-- The form with values in the adjoint bundle that reads in the chart at `c` and the section `t`
as the scalar form `θ` times `ζ`. -/
def chartExtension (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (W : Set M) (t : M → P.E)
    (c : M) (θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) (ζ : E) :
    P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  sectionExtension I (W ∩ (extChartAt (𝓡 3) c).source) t fun x =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight ζ).compContinuousAlternatingMap
      (chartForm (𝓡 3) c θ x)

variable {θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ}
  {C : Set (EuclideanSpace ℝ (Fin 3))} (ζ : E)

/-- A point of the domain of the chart and the section outside the support. -/
theorem chartForm_eq_zero (hθ0 : ∀ z ∉ C, θ z = 0) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) (hxC : x ∉ (extChartAt (𝓡 3) c).symm '' C) :
    chartForm (𝓡 3) c θ x = 0 := by
  have hz : extChartAt (𝓡 3) c x ∉ C := fun h => hxC ⟨_, h, (extChartAt (𝓡 3) c).left_inv hx⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  show θ (extChartAt (𝓡 3) c x) _ = 0
  rw [hθ0 _ hz]
  rfl

variable (ht : IsParallelSection Θ W t) (hθ : ContDiff ℝ ∞ θ) (hC : IsCompact C)
  (hCt : C ⊆ (extChartAt (𝓡 3) c).target) (hCW : (extChartAt (𝓡 3) c).symm '' C ⊆ W)
  (hθ0 : ∀ z ∉ C, θ z = 0)

include ht hθ hC hCt hCW hθ0

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The extension is a smooth form. -/
theorem isAdjointForm_chartExtension [T2Space M] :
    IsAdjointForm Θ (chartExtension I W t c θ ζ) := by
  refine isAdjointForm_sectionExtension
    (ht.mono (ht.1.inter (isOpen_extChartAt_source c)) inter_subset_left)
    (K := (extChartAt (𝓡 3) c).symm '' C)
    ((hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)).isClosed) ?_ ?_ ?_
  · rintro x ⟨z, hz, rfl⟩
    exact ⟨hCW ⟨z, hz, rfl⟩, (extChartAt (𝓡 3) c).map_target (hCt hz)⟩
  · intro y hy
    rw [Manifold.formInChartB_comp_continuousLinearMap]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℝ E
      (Fin k) ((ContinuousLinearMap.id ℝ ℝ).smulRight ζ)).contDiff.comp_contDiffWithinAt
        (contDiffWithinAt_chartForm hy.2 hθ.contDiffWithinAt)
  · intro x hx hxC
    rw [chartForm_eq_zero hθ0 hx.2 hxC]
    ext v
    simp

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] hθ hC hCt hCW hθ0 in
/-- The extension in the section. -/
theorem chartExtension_apply {x : M} (hx : x ∈ W) (hxc : x ∈ (extChartAt (𝓡 3) c).source)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    chartExtension I W t c θ ζ (t x) v = chartForm (𝓡 3) c θ x v • ζ := by
  have h := sectionForm_sectionExtension (I := I)
    (β := fun x => ((ContinuousLinearMap.id ℝ ℝ).smulRight ζ).compContinuousAlternatingMap
      (chartForm (𝓡 3) c θ x))
    (ht.mono (ht.1.inter (isOpen_extChartAt_source c)) inter_subset_left)
    (show x ∈ W ∩ (extChartAt (𝓡 3) c).source from ⟨hx, hxc⟩)
  exact DFunLike.congr_fun h v

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] hθ hC hCt hCW in
/-- The extension vanishes over the points outside the support. -/
theorem chartExtension_eq_zero {p : P.E} (hp : P.proj p ∉ (extChartAt (𝓡 3) c).symm '' C) :
    chartExtension I W t c θ ζ p = 0 := by
  by_cases hU : P.proj p ∈ W ∩ (extChartAt (𝓡 3) c).source
  · obtain ⟨a, ha⟩ := P.exists_smul_eq ((ht.2.2 _ hU.1).1 : P.proj (t (P.proj p)) = P.proj p)
    refine ContinuousAlternatingMap.ext fun v => ?_
    show chartExtension I W t c θ ζ p v = 0
    rw [← ha]
    refine ((isEquivariantFamily_sectionExtension
      (ht.mono (ht.1.inter (isOpen_extChartAt_source c)) inter_subset_left)) a _ v).trans ?_
    have h0 : chartExtension I W t c θ ζ (t (P.proj p)) v = 0 := by
      rw [chartExtension_apply ζ ht hU.1 hU.2, chartForm_eq_zero hθ0 hU.2 hp]
      exact zero_smul ℝ ζ
    exact (congrArg _ h0).trans (map_zero _)
  · exact sectionExtension_of_not_mem hU

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The derivative of the extension in the section. -/
theorem twistedDeriv_chartExtension_apply [T2Space M] {x : M} (hx : x ∈ W)
    (hxc : x ∈ (extChartAt (𝓡 3) c).source) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)) :
    twistedDeriv Θ (chartExtension I W t c θ ζ) (t x) v =
      chartForm (𝓡 3) c (_root_.extDeriv θ) x v • ζ := by
  have hφ := isAdjointForm_chartExtension ζ ht hθ hC hCt hCW hθ0
  have h1 := twistedDeriv_apply hφ ht hx
  have hev : ∀ᶠ y in 𝓝 x, sectionForm (chartExtension I W t c θ ζ) t y =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ζ).compContinuousAlternatingMap
        (chartForm (𝓡 3) c θ y) :=
    eventually_of_mem ((ht.1.inter (isOpen_extChartAt_source c)).mem_nhds ⟨hx, hxc⟩) fun y hy =>
      ContinuousAlternatingMap.ext fun w => chartExtension_apply ζ ht hy.1 hy.2 w
  rw [Manifold.extDeriv_congr_of_eventuallyEq hev, Manifold.extDeriv_comp_apply _
    ((contDiffWithinAt_chartForm hxc hθ.contDiffWithinAt).differentiableWithinAt (by simp)),
    extDeriv_chartForm hxc hθ.contDiffWithinAt] at h1
  rw [h1]
  show chartForm (𝓡 3) c (extDerivWithin θ (range (𝓡 3))) x v • ζ = _
  simp [extDerivWithin_univ]

/-- The derivative of the extension vanishes over the points outside the support. -/
theorem twistedDeriv_chartExtension_eq_zero [T2Space M] {p : P.E}
    (hp : P.proj p ∉ (extChartAt (𝓡 3) c).symm '' C) :
    twistedDeriv Θ (chartExtension I W t c θ ζ) p = 0 := by
  have hK : IsClosed ((extChartAt (𝓡 3) c).symm '' C) :=
    (hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)).isClosed
  obtain ⟨U, s, hUK, hmem, hs, hsp⟩ := exists_isParallelSection Θ p hK.isOpen_compl hp
  have hφ := isAdjointForm_chartExtension ζ ht hθ hC hCt hCW hθ0
  rw [← hsp, twistedDeriv_apply hφ hs hmem]
  rw [Manifold.extDeriv_congr_of_eqOn hs.1
    (η := sectionForm (chartExtension I W t c θ ζ) s) (η' := 0)
    (fun y hy => chartExtension_eq_zero ζ ht hθ0
      (by rw [(hs.2.2 y hy).1]; exact hUK hy)) hmem]
  have h := Manifold.extDeriv_smul (I := 𝓡 3) (0 : ℝ)
    (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E)
  rw [zero_smul, zero_smul] at h
  exact congrFun h (P.proj p)

omit ht hθ hC hCt hCW hθ0

variable [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The kernel read in the charts at `x₀` and `c` and the sections `s` and `t`. -/
def kernelReading
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) (x₀ c : M) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) (x₀, c)
    (kernelSectionForm L s t)

omit [FiniteDimensional ℝ E] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  [T2Space M] [CompactSpace M] [ChartedSpace H' P.E] [IsManifold I' ∞ P.E] in
/-- The reading at a pair of coordinates. -/
theorem kernelReading_apply (s t : M → P.E) {x₀ c : M} {u z : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ (extChartAt (𝓡 3) x₀).target) (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    kernelReading L s t x₀ c (u, z) =
      (L (s ((extChartAt (𝓡 3) x₀).symm u))
          (t ((extChartAt (𝓡 3) c).symm z))).compContinuousLinearMap
        ((tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm u)
            ((extChartAt (𝓡 3) x₀).symm u)).prodMap
          (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
            ((extChartAt (𝓡 3) c).symm z))) := by
  have hx := (extChartAt (𝓡 3) x₀).map_target hu
  have hy := (extChartAt (𝓡 3) c).map_target hz
  have hsymm : (extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, c)).symm (u, z) =
      ((extChartAt (𝓡 3) x₀).symm u, (extChartAt (𝓡 3) c).symm z) := by
    rw [extChartAt_prod]
    rfl
  show (kernelSectionForm L s t
    ((extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, c)).symm (u, z))).compContinuousLinearMap _ = _
  rw [hsymm, tangentCoordChange_prod (p := (x₀, c))
    (q := ((extChartAt (𝓡 3) x₀).symm u, (extChartAt (𝓡 3) c).symm z))
    ⟨hx, mem_extChartAt_source _⟩ ⟨hy, mem_extChartAt_source _⟩]
  rfl

omit [T2Space G] [CompactSpace G] in
/-- **The kernel in charts**: `d* φ` read at `x₀` and `s` is the integral over the coordinates at
`c` of the pairing of the kernel with the reading `χ` of `Δ φ` in `t`. -/
theorem bilin_formInChartB_twistedCodiff (hL : IsPropagatorKernel Θ g o B L)
    {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (hφ : IsAdjointForm Θ φ)
    (hψ : IsAdjointForm Θ ψ) (hΔ : IsTwistedLaplacian Θ g o φ ψ)
    (s : M → P.E) (ht : IsParallelSection Θ W t)
    (hC : IsCompact C) (hCt : C ⊆ (extChartAt (𝓡 3) c).target)
    (hCW : (extChartAt (𝓡 3) c).symm '' C ⊆ W)
    (hψ0 : ∀ p, P.proj p ∉ (extChartAt (𝓡 3) c).symm '' C → ψ p = 0)
    {σ : ℝ} (hσ : ∀ x ∈ (extChartAt (𝓡 3) c).symm '' C, coordinateSign o c x = σ)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hχ : ∀ z ∈ C, (ψ (t ((extChartAt (𝓡 3) c).symm z))).compContinuousLinearMap
      (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
        ((extChartAt (𝓡 3) c).symm z)) = χ z)
    {x₀ : M} {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ (extChartAt (𝓡 3) x₀).target) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    B (Manifold.formInChartB (𝓡 3) x₀ (sectionForm (twistedCodiff g o Θ φ) s) u v) ξ =
      σ * ∫ z in C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u, z)) (fun _ => χ z)
        (s ((extChartAt (𝓡 3) x₀).symm u)) (t ((extChartAt (𝓡 3) c).symm z)) ξ v
        fun i => EuclideanSpace.single i 1 := by
  obtain ⟨q, hq, hqt⟩ := exists_lift fun x hx => (ht.2.2 x hx).1
  have hK : IsClosed ((extChartAt (𝓡 3) c).symm '' C) :=
    (hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)).isClosed
  have hKc : (extChartAt (𝓡 3) c).symm '' C ⊆ (extChartAt (𝓡 3) c).source := by
    rintro x ⟨z, hz, rfl⟩
    exact (extChartAt (𝓡 3) c).map_target (hCt hz)
  set x := (extChartAt (𝓡 3) x₀).symm u
  set T := tangentCoordChange (𝓡 3) x₀ x x
  have hint := hL.2.2.2 k φ ψ (twistedCodiff g o Θ φ) hφ hψ hΔ
    (isTwistedCodiff_twistedCodiff g o hφ) (s x) ξ (T ∘ v) q hq
  have h := integral_eq_mul_of_supported hint hK hKc
    (fun y w hy => kernelPairing_of_eq_zero (hψ0 _ (by rwa [hq])) _ _ _ _) hσ
  refine h.trans (congrArg (σ * ·) ?_)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_extChartAt_target c).measurableSet hCt fun z hz => ?_]
  · refine setIntegral_congr_fun hC.isClosed.measurableSet fun z hz => ?_
    show kernelPairing L ψ (s x) (q ((extChartAt (𝓡 3) c).symm z)) ξ (T ∘ v)
      (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z) ((extChartAt (𝓡 3) c).symm z) ∘
        fun i => EuclideanSpace.single i 1) = _
    rw [kernelPairing_compContinuousLinearMap, hqt _ (hCW ⟨z, hz, rfl⟩), hχ z hz,
      kernelReading_apply s t hu (hCt hz)]
  · refine kernelPairing_of_eq_zero (hψ0 _ ?_) _ _ _ _
    rw [hq]
    rintro ⟨z', hz', he⟩
    exact hz.2
      ((extChartAt (𝓡 3) c).symm.injOn (by simpa using hCt hz') (by simpa using hz.1) he ▸ hz')

end Gauge.AxelrodSinger

end
