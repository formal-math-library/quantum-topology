/-
Local propagator kernels with polar extensions.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Kernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.CorrectionSmooth
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Existence
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.KernelDifference
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalIntegral
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SingularKernel
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Solve

/-!
# Local propagator kernels

For an acyclic connection, near every point of a chart and a parallel section there is a kernel
over a small set of first points: the parametrix of the chart, cut off in the second point, less
the smooth solution of `d + δ` with its remainder as right-hand side.  These glue to the propagator
kernel, which therefore is a polar kernel.

## Main results

* `Gauge.AxelrodSinger.exists_isKernelOn_hasPolarExtensionOn`;
* `Gauge.AxelrodSinger.exists_isPropagatorKernel_isPolarKernel`: the kernel.
-/

open MulOpposite Module Set Filter Manifold DiracSystem.SectionCharts Gauge.AxelrodSinger.Parametrix
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

section Pieces

variable {F : AdjointFrames Θ B} {x₁ c : M}
  {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {P₀ : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {N : Set (EuclideanSpace ℝ (Fin 3))}

omit [T2Space M] [CompactSpace M] [T2Space G] [CompactSpace G] in
/-- The coefficients of the remainder of one member of the basis and one index are smooth. -/
theorem contDiffOn_remainderCoeff (hK : IsHodgeParametrix g o c K R P₀) (hχ : ContDiff ℝ ∞ χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target) (hN : IsOpen N) (hN1 : ∀ z ∈ N, χ z = 1)
    {d : ℕ} (a : Fin d) (S : Finset (Fin 3)) :
    ContDiffOn ℝ ∞ (fun (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (i : Fin d) =>
      if i = a then (hodgeDensity g o c p.1)⁻¹ •
        cutRemainder g o c χ K R p.1 p.2 (EuclideanSpace.single S 1) else 0) (N ×ˢ univ) := by
  obtain ⟨hρs, hρp⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  have hNT := subset_target_of_eq_one hχT hN1
  refine contDiffOn_pi.2 fun i => ?_
  split_ifs
  · exact ((hρs.comp contDiff_fst.contDiffOn fun p hp => hNT hp.1).inv
      fun p hp => (hρp _ (hNT hp.1)).ne').smul
        ((hK.contDiffOn_cutRemainder hχ hχT hN hN1).clm_apply contDiffOn_const)
  · exact contDiffOn_const

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space G] [CompactSpace G] in
/-- The remainder of one member of the basis and one index gives a smooth tuple. -/
theorem isSmoothTuple_remainder (hK : IsHodgeParametrix g o c K R P₀) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hN : IsOpen N) (hN1 : ∀ z ∈ N, χ z = 1) {q : E₃} (hq : q ∈ N) (a : Fin (finrank ℝ E))
    (S : Finset (Fin 3)) :
    IsSmoothTuple F.flatFrames (chartTuple g o F.flatFrames c x₁ fun z i =>
      if i = a then (hodgeDensity g o c q)⁻¹ •
        cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0) := by
  have h := (contDiffOn_remainderCoeff (d := finrank ℝ E) hK hχ (hχO.trans inter_subset_left) hN
    hN1 a S).comp (f := fun z : E₃ => (q, z)) (contDiff_prodMk_right q).contDiffOn
      (s := univ) fun z _ => ⟨hq, mem_univ z⟩
  exact isSmoothTuple_chartTuple hχc hχO (contDiffOn_univ.1 h) fun z hz => funext fun i => by
    simp [cutRemainder_eq_zero hz]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space G] [CompactSpace G] in
/-- The sections with the remainder as components are smooth in the first point. -/
theorem contDiffOn_reading_remainder (hK : IsHodgeParametrix g o c K R P₀) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hN : IsOpen N) (hN1 : ∀ z ∈ N, χ z = 1) (a : Fin (finrank ℝ E)) (S : Finset (Fin 3))
    {r : E₃ → (flatCharts g o F.flatFrames).sections}
    (hr : ∀ q ∈ N, flatTuple (r q) = chartTuple g o F.flatFrames c x₁ fun z i =>
      if i = a then (hodgeDensity g o c q)⁻¹ •
        cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0)
    (e : Refined E₃ M F.flatFrames.nhds) :
    ContDiffOn ℝ ∞
      (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e (r z.1).1 z.2)
      (N ×ˢ (extChartAt (𝓡 3) e).target) := by
  refine (contDiffOn_reading_chartTuple (g := g) (o := o)
    (F := fun q z i => if i = a then (hodgeDensity g o c q)⁻¹ •
      cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0)
    (contDiffOn_remainderCoeff (d := finrank ℝ E) hK hχ (hχO.trans inter_subset_left) hN hN1 a S)
    hχc hχO (fun q _ z hz => funext fun i => by simp [cutRemainder_eq_zero hz]) e).congr
      fun p hp => ?_
  rw [← hr p.1 hp.1]
  rfl

/-- **The sections of the correction**: solutions of `d + δ` with the remainder as right-hand
side, smooth in the first point. -/
theorem exists_correctionSections (hK : IsHodgeParametrix g o c K R P₀) (hΘ : IsAcyclic Θ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hN : IsOpen N) (hN1 : ∀ z ∈ N, χ z = 1) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
        (flatCharts g o F.flatFrames).sections,
      (∀ q ∈ N, ∀ a S, flatTuple (flatOperator g o F.flatFrames (u q a S)) =
        chartTuple g o F.flatFrames c x₁ fun z i => if i = a then (hodgeDensity g o c q)⁻¹ •
          cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0) ∧
      ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
        (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
        (N ×ˢ (extChartAt (𝓡 3) e.1).target) := by
  have hker : ∀ p : (flatCharts g o F.flatFrames).sections,
      flatOperator g o F.flatFrames p = 0 → p = 0 := fun p hp => F.eq_zero_of_isAcyclic hΘ p hp
  have hex : ∀ q a S, ∃ r u : (flatCharts g o F.flatFrames).sections,
      flatOperator g o F.flatFrames u = r ∧ (q ∈ N → flatTuple r =
        chartTuple g o F.flatFrames c x₁ fun z i => if i = a then (hodgeDensity g o c q)⁻¹ •
          cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0) := fun q a S => by
    by_cases hq : q ∈ N
    · obtain ⟨u, hu⟩ := flatOperator_surjective hker
        (flatSection g o _ (isSmoothTuple_remainder hK hχ hχc hχO hN hN1 hq a S))
      exact ⟨_, u, hu, fun _ => flatTuple_flatSection _ _⟩
    · exact ⟨0, 0, map_zero _, fun h => absurd h hq⟩
  choose r u hu hr using hex
  exact ⟨u, fun q hq a S => by rw [hu, hr q a S hq], fun a S e =>
    contDiffOn_reading_solution hker hN (σ := fun q => r q a S) (fun q _ => hu q a S)
      (fun e => contDiffOn_reading_remainder hK hχ hχc hχO hN hN1 a S
        (fun q hq => hr q a S hq) e.1) e⟩

variable {σ : M → P.E} {Bc : E →L[ℝ] E →L[ℝ] ℝ}
  {u : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
    (flatCharts g o F.flatFrames).sections}

omit [T2Space M] [CompactSpace M] [T2Space G] [CompactSpace G] in
/-- The singular part is equivariant in the second point over a fixed first point. -/
theorem singularKernel_section_smul (hσ : ∀ x, P.proj (σ x) = x) (x : M) (b : G) (q : P.E)
    (w : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E)
    (Ω : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) :
    singularKernel I σ c χ Bc Ω (σ x) (op b • q) w ξ ζ =
      singularKernel I σ c χ Bc Ω (σ x) q w ξ (LieGroup.adjoint I G b ζ) := by
  have h := singularKernel_equivariant (I := I) (c := c) (χ := χ) (Bc := Bc) (Ω := Ω) hσ 1 b
    (σ x) q w ξ ζ
  rw [op_one, one_smul] at h
  exact h.trans (congrArg (fun z => singularKernel I σ c χ Bc Ω (σ x) q w z
    (LieGroup.adjoint I G b ζ)) (adjointMap_one_apply I ξ))

omit [T2Space M] [CompactSpace M] [T2Space G] [CompactSpace G] in
/-- The singular part vanishes at second points off the support of the cut-off. -/
theorem singularKernel_section_eq_zero (hσ : ∀ x, P.proj (σ x) = x) (x : M) (q : P.E)
    (hq : P.proj q ∉ (extChartAt (𝓡 3) c).symm '' tsupport χ)
    (Ω : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) :
    singularKernel I σ c χ Bc Ω (σ x) q = 0 := by
  obtain ⟨b, hb⟩ := P.exists_smul_eq (hσ (P.proj q))
  refine ContinuousAlternatingMap.ext fun w => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  have h := singularKernel_apply (I := I) (c := c) (χ := χ) (Bc := Bc) (Ω := Ω) hσ x (P.proj q)
    1 b w ξ ζ
  rw [op_one, one_smul, hb] at h
  refine h.trans ?_
  rw [singularValues_eq_zero fun hqs => by_contra fun h' =>
    hq ⟨_, subset_tsupport χ h', (extChartAt (𝓡 3) c).left_inv hqs⟩]
  rfl

/-- **The parametrix less the correction is a kernel** over the points where the cut-off is
one. -/
theorem isKernelOn_singularKernel_sub (hK : IsHodgeParametrix g o c K R P₀)
    (hB : IsInvariantUnderAdjointAction I G B) (hτo : IsOrthonormalFraming g o τ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hN : IsOpen N) (hN1 : ∀ z ∈ N, χ z = 1) {V : Set M}
    (hVU : V ⊆ F.dom x₁ ∩ ((extChartAt (𝓡 3) c).source ∩ extChartAt (𝓡 3) c ⁻¹' N))
    (hσ : ∀ x, P.proj (σ x) = x) (hσU : ∀ x ∈ F.dom x₁, σ x = F.sec x₁ x)
    (hBc : ∀ ξ i, Bc ξ (F.basis i) = F.coordinate i ξ)
    (hu : ∀ q ∈ N, ∀ a S, flatTuple (flatOperator g o F.flatFrames (u q a S)) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then (hodgeDensity g o c q)⁻¹ •
        cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0)
    (hus : ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
      (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
      (N ×ˢ (extChartAt (𝓡 3) e.1).target)) :
    IsKernelOn Θ g o B V fun p q => singularKernel I σ c χ Bc (parametrixForm g o c K) p q -
      correctionKernel F τ c u σ (fun y => F.sec y y) p q := by
  have hσ' : ∀ y, P.proj (F.sec y y) = y := fun y => ((F.isParallel y).2.2 y (F.mem y)).1
  have hs := F.isParallel x₁
  have hVs : V ⊆ F.dom x₁ := hVU.trans inter_subset_left
  have heq : ∀ (a b : G) (p q : P.E), P.proj p ∈ V →
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      (fun p q => singularKernel I σ c χ Bc (parametrixForm g o c K) p q -
        correctionKernel F τ c u σ (fun y => F.sec y y) p q) (op a • p) (op b • q) v ξ ζ =
      (fun p q => singularKernel I σ c χ Bc (parametrixForm g o c K) p q -
        correctionKernel F τ c u σ (fun y => F.sec y y) p q) p q v (LieGroup.adjoint I G a ξ)
          (LieGroup.adjoint I G b ζ) := fun a b p q _ v ξ ζ =>
    congrArg₂ (· - ·) (singularKernel_equivariant hσ a b p q v ξ ζ)
      (equivariantKernel_equivariant hσ hσ' _ a b p q v ξ ζ)
  refine ⟨heq, fun U' W s' t hs' ht hU' p₀ => contDiffOn_kernelSectionForm_sub ?_ ?_, ?_⟩
  · exact contDiffOn_singularKernel
      (fun y => by
        obtain ⟨W, t, -, hy, ht, -⟩ :=
          exists_isParallelSection Θ (F.sec y y) isOpen_univ (mem_univ _)
        exact ⟨W, t, ht, by rwa [hσ'] at hy⟩)
      hσ hs hσU hχ hχc hχO (fun x hx => ⟨hVs hx, (hVU hx).2.1⟩) (contDiffOn_parametrixForm hK)
      U' W s' t hs' ht hU' p₀
  · exact contDiffOn_correctionKernel hτo.smooth hσ (fun _ => rfl) hN hus hs
      (fun x hx => (hσU x hx).symm) hVU U' W s' t hs' ht hU' p₀
  refine isIntegralOverConfigurations_of_section hB hs hVs heq (q₀ := fun y => F.sec y y) hσ'
    fun k φ' ψ η hφ hψ hΔ hη x hx ξ v => ?_
  have hsx : σ x = F.sec x₁ x := hσU x (hVs hx)
  rw [← hsx]
  refine isIntegralOverConfigurations_localKernel (F := F) (x₁ := x₁) (u := u) hK hτo hχ hχc hχO
    hN hN1 (hVU hx).2.1 (hVU hx).2.2 (fun a S => hu _ (hVU hx).2.2 a S) hσ hsx
    (fun b q w ξ ζ => singularKernel_section_smul hσ x b q w ξ ζ _) ?_
    (fun q hq => singularKernel_section_eq_zero hσ x q hq _) hφ hψ hΔ hη v
  intro y hy hy₁ i w
  rw [← hσU y hy₁, singularKernel_section hσ]
  show (((extChartAt (𝓡 3) c).source.indicator (fun y => χ (extChartAt (𝓡 3) c y)) y *
    chartPairForm c (parametrixForm g o c K) (x, y) w) • Bc) ξ (F.basis i) = _
  rw [indicator_of_mem hy, _root_.smul_apply, _root_.smul_apply, hBc, smul_eq_mul]
  ring

end Pieces

/-- **A local kernel with a polar extension** exists near every point of a chart and of a parallel
section. -/
theorem exists_isKernelOn_hasPolarExtensionOn
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hΘ : IsAcyclic Θ) (hτo : IsOrthonormalFraming g o τ) (c : M) (U : Set M) (s : M → P.E)
    (hs : IsParallelSection Θ U s) (x₁ : M) (hx₁ : x₁ ∈ U)
    (hx₁c : x₁ ∈ (extChartAt (𝓡 3) c).source) :
    ∃ (V : Set M) (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ)),
      IsOpen V ∧ x₁ ∈ V ∧ V ⊆ U ∧ IsKernelOn Θ g o B V L ∧
        HasPolarExtensionOn B hτo.smooth c U V s L := by
  classical
  obtain ⟨F, rfl, rfl⟩ := exists_adjointFrames_eq_at hB hs hx₁
  obtain ⟨K, R, P₀, hK⟩ := exists_isHodgeParametrix g o c
  set φ := extChartAt (𝓡 3) c with hφ
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' F.dom x₁) :=
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hs.1
  have hO₁ : φ x₁ ∈ φ.target ∩ φ.symm ⁻¹' F.dom x₁ :=
    ⟨φ.map_source hx₁c, show φ.symm (φ x₁) ∈ F.dom x₁ by rwa [φ.left_inv hx₁c]⟩
  obtain ⟨χ, hχ, hχc, hχO, -, N, hN, hxN, hN1⟩ := DiracSystem.exists_cutoff
    (isCompact_singleton (x := φ x₁)) hO (singleton_subset_iff.2 hO₁)
  have hNO : N ⊆ φ.target ∩ φ.symm ⁻¹' F.dom x₁ :=
    fun z hz => hχO (subset_tsupport χ (by simp [hN1 z hz]))
  set V := φ.source ∩ φ ⁻¹' N
  have hVU : V ⊆ F.dom x₁ := fun x hx => by
    have h := (hNO hx.2).2
    rwa [mem_preimage, φ.left_inv hx.1] at h
  set σ : M → P.E := fun x => if x ∈ F.dom x₁ then F.sec x₁ x else F.sec x x with hσdef
  have hσ : ∀ x, P.proj (σ x) = x := fun x => by
    simp only [hσdef]
    split_ifs with h
    · exact ((F.isParallel x₁).2.2 x h).1
    · exact ((F.isParallel x).2.2 x (F.mem x)).1
  have hσU : ∀ x ∈ F.dom x₁, σ x = F.sec x₁ x := fun x hx => if_pos hx
  set Bc : E →L[ℝ] E →L[ℝ] ℝ := ∑ a, (F.coordinate a).smulRight (F.coordinate a) with hBc
  have hBc' : ∀ ξ ζ, Bc ξ ζ = B ξ ζ := fun ξ ζ => by
    rw [← F.sum_coordinate_mul_coordinate ζ ξ]
    simp [hBc, mul_comm]
  obtain ⟨u, hu, hus⟩ := exists_correctionSections hK hΘ hχ hχc hχO hN hN1
  refine ⟨V, _, (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) hN,
    ⟨hx₁c, hxN rfl⟩, hVU,
    isKernelOn_singularKernel_sub hK hB.2.2 hτo hχ hχc hχO hN hN1
      (fun x hx => ⟨hVU hx, hx⟩) hσ hσU
      (fun ξ i => (hBc' ξ _).trans (F.apply_eq_coordinate i ξ)) hu hus, ?_⟩
  exact (hasPolarExtensionOn_singularKernel_parametrixForm hK hτo hσ hσU hBc' hχ
    fun x hx => hN1 _ hx.2).sub (contDiffOn_correctionKernel_diagonal hτo.smooth hσ
      (fun _ => rfl) hN hus hs (fun x hx => (hσU x hx).symm) fun x hx => ⟨hVU hx, hx⟩)

/-- **The propagator kernel is a polar kernel**: for an acyclic connection, an invariant inner
product and an orthonormal framing there are a propagator kernel and a two-form on the manifold
with which it is a polar kernel. -/
theorem exists_isPropagatorKernel_isPolarKernel
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hΘ : IsAcyclic Θ) (hτo : IsOrthonormalFraming g o τ) :
    ∃ L ρ, IsPropagatorKernel Θ g o B L ∧ IsPolarKernel Θ B τ hτo.smooth L ρ :=
  exists_isPropagatorKernel_isPolarKernel_of_local hB hΘ fun c U s hs x₁ hx₁ hx₁c =>
    exists_isKernelOn_hasPolarExtensionOn hB hΘ hτo c U s hs x₁ hx₁ hx₁c

end Gauge.AxelrodSinger

end
