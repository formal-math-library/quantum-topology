/-
Local propagator kernels of any flat connection.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalKernel
import Canon.Lemmas.FurtherNotions.Propagator.HarmonicPart
import Canon.Lemmas.FurtherNotions.Propagator.LocalIntegral

/-!
# Local propagator kernels of any flat connection

Near every point there is a kernel over a small set of first points: the parametrix of a chart, cut
off in the second point, less a smooth solution, up to harmonic sections, of `d + δ` with its
remainder as right-hand side.

## Main results

* `FurtherNotions.Propagator.exists_isKernelOn`.
-/

open MulOpposite Module Set Manifold DiracSystem.SectionCharts Gauge Gauge.AxelrodSinger
open Gauge.AxelrodSinger.Parametrix
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.Propagator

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

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- **The sections of the correction**: solutions of `d + δ` up to harmonic sections, with the
remainder as right-hand side, smooth in the first point. -/
theorem exists_correctionSections (hK : IsHodgeParametrix g o c K R P₀)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hN : IsOpen N) (hN1 : ∀ z ∈ N, χ z = 1) :
    ∃ r u : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
        (flatCharts g o F.flatFrames).sections,
      (∀ q ∈ N, ∀ a S, flatTuple (r q a S) =
        chartTuple g o F.flatFrames c x₁ fun z i => if i = a then (hodgeDensity g o c q)⁻¹ •
          cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0) ∧
      (∀ q a S, flatOperator g o F.flatFrames
        (flatOperator g o F.flatFrames (u q a S) - r q a S) = 0) ∧
      ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
        (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
        (N ×ˢ (extChartAt (𝓡 3) e.1).target) := by
  obtain ⟨T, hT, hTσ⟩ := exists_flatOperator_sub g o F.flatFrames E₃
  have hex : ∀ q a S, ∃ r : (flatCharts g o F.flatFrames).sections, q ∈ N → flatTuple r =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then (hodgeDensity g o c q)⁻¹ •
        cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0 := fun q a S => by
    by_cases hq : q ∈ N
    · exact ⟨flatSection g o _ (isSmoothTuple_remainder hK hχ hχc hχO hN hN1 hq a S),
        fun _ => flatTuple_flatSection _ _⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hex
  exact ⟨r, fun q a S => T (r q a S), fun q hq a S => hr q a S hq, fun q a S => hT _,
    fun a S e => hTσ hN (σ := fun q => r q a S) (fun e => contDiffOn_reading_remainder hK hχ hχc hχO
      hN hN1 a S (fun q hq => hr q a S hq) e.1) e⟩

variable {σ : M → P.E} {Bc : E →L[ℝ] E →L[ℝ] ℝ}
  {r u : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
    (flatCharts g o F.flatFrames).sections}

/-- **The parametrix less the correction is a kernel** over the points where the cut-off is
one. -/
theorem isKernelOn_singularKernel_sub_of_harmonic (hK : IsHodgeParametrix g o c K R P₀)
    (hB : IsInvariantUnderAdjointAction I G B) (hτo : IsOrthonormalFraming g o τ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hN : IsOpen N) (hN1 : ∀ z ∈ N, χ z = 1) {V : Set M}
    (hVU : V ⊆ F.dom x₁ ∩ ((extChartAt (𝓡 3) c).source ∩ extChartAt (𝓡 3) c ⁻¹' N))
    (hσ : ∀ x, P.proj (σ x) = x) (hσU : ∀ x ∈ F.dom x₁, σ x = F.sec x₁ x)
    (hBc : ∀ ξ i, Bc ξ (F.basis i) = F.coordinate i ξ)
    (hr : ∀ q ∈ N, ∀ a S, flatTuple (r q a S) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then (hodgeDensity g o c q)⁻¹ •
        cutRemainder g o c χ K R q z (EuclideanSpace.single S 1) else 0)
    (hu : ∀ q a S, flatOperator g o F.flatFrames
      (flatOperator g o F.flatFrames (u q a S) - r q a S) = 0)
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
  refine isIntegralOverConfigurations_of_harmonic (F := F) (x₁ := x₁) (r := r) (u := u) hK hτo hχ
    hχc hχO hN hN1 (hVU hx).2.1 (hVU hx).2.2 (fun a S => hr _ (hVU hx).2.2 a S)
    (fun a S => hu _ a S) hσ hsx (fun b q w ξ ζ => singularKernel_section_smul hσ x b q w ξ ζ _) ?_
    (fun q hq => singularKernel_section_eq_zero hσ x q hq _) hφ hψ hΔ hη v
  intro y hy hy₁ i w
  rw [← hσU y hy₁, singularKernel_section hσ]
  show (((extChartAt (𝓡 3) c).source.indicator (fun y => χ (extChartAt (𝓡 3) c y)) y *
    chartPairForm c (parametrixForm g o c K) (x, y) w) • Bc) ξ (F.basis i) = _
  rw [indicator_of_mem hy, _root_.smul_apply, _root_.smul_apply, hBc, smul_eq_mul]
  ring

end Pieces

/-- **A local kernel** exists near every point, for every flat connection. -/
theorem exists_isKernelOn
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hτo : IsOrthonormalFraming g o τ) (x₁ : M) :
    ∃ (V : Set M) (L : P.E → P.E →
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
      IsOpen V ∧ x₁ ∈ V ∧ IsKernelOn Θ g o B V L := by
  classical
  obtain ⟨F⟩ := nonempty_adjointFrames (Θ := Θ) hB
  obtain ⟨K, R, P₀, hK⟩ := exists_isHodgeParametrix g o x₁
  set φ := extChartAt (𝓡 3) x₁ with hφ
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' F.dom x₁) :=
    (continuousOn_extChartAt_symm x₁).isOpen_inter_preimage (isOpen_extChartAt_target x₁)
      (F.isParallel x₁).1
  have hx₁ : x₁ ∈ φ.source := mem_extChartAt_source x₁
  have hO₁ : φ x₁ ∈ φ.target ∩ φ.symm ⁻¹' F.dom x₁ :=
    ⟨φ.map_source hx₁, show φ.symm (φ x₁) ∈ F.dom x₁ by rw [φ.left_inv hx₁]; exact F.mem x₁⟩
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
  obtain ⟨r, u, hr, hu, hus⟩ := exists_correctionSections hK hχ hχc hχO hN hN1
  exact ⟨V, _, (continuousOn_extChartAt x₁).isOpen_inter_preimage (isOpen_extChartAt_source x₁) hN,
    ⟨hx₁, hxN rfl⟩,
    isKernelOn_singularKernel_sub_of_harmonic hK hB.2.2 hτo hχ hχc hχO hN hN1
      (fun x hx => ⟨hVU hx, hx⟩) hσ hσU
      (fun ξ i => (hBc' ξ _).trans (F.apply_eq_coordinate i ξ)) hr hu hus⟩

end FurtherNotions.Propagator
