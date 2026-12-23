/-
The loop sum of a polar kernel.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.GraphForm
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.Integrable
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.Configurations
import Canon.Lemmas.FurtherNotions.SelfLoops.LooplessSum
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The loop sum of a polar kernel

The form of a graph without an edge from a vertex to itself in a polar kernel is a form of top
degree, absolutely integrable near every configuration, and it is independent of the orthonormal
basis and of the points in the fibres.  So it has exactly one integral over the configurations, and
the kernel exactly one sum over the graphs of this kind, which only depends on the values at pairs
over distinct points.

## Main results

* `Gauge.AxelrodSinger.IsPolarKernel.existsUnique_isGraphIntegral`: the graph integral.
* `Gauge.AxelrodSinger.IsPolarKernel.existsUnique_isLooplessSum`: the sum.
* `Gauge.AxelrodSinger.isLooplessSum_congr`: only pairs over distinct points matter.
-/

open MulOpposite Set Filter Module Manifold MeasureTheory Jacobi Jacobi.PointClusters
  Jacobi.ConfigurationPartition
open FurtherNotions.SelfLoops (IsLooplessSum)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

/-- A positive symmetric form on a finite dimensional space has an orthonormal basis. -/
theorem exists_bilinForm_orthonormal_basis {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E} (hs : B.IsSymm)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hs)
  have hd : ∀ i, 0 < B (v i) (v i) := fun i => hp _ (v.ne_zero i)
  refine ⟨v.unitsSMul fun i => Units.mk0 (√(B (v i) (v i)))⁻¹
    (inv_ne_zero (Real.sqrt_pos.2 (hd i)).ne'), fun i j => ?_⟩
  simp only [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  split
  · next hij =>
    subst hij
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd i).le, inv_mul_cancel₀ (hd i).ne']
  · next hij =>
    rw [hv hij, mul_zero, mul_zero]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {D : Diagram (Fin m) Empty}

omit [T2Space G] [CompactSpace G] [IsManifold I' ∞ P.E] [T2Space M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Every point has a point of the bundle above it. -/
theorem exists_fibre_choice : ∃ q : M → P.E, ∀ x, P.proj (q x) = x := by
  choose e he _ using P.exists_trivialization
  exact ⟨fun x => (e x).toOpenPartialHomeomorph.symm (x, 1), fun x => (e x).proj_symm_apply' (he x)⟩

omit [T2Space G] [CompactSpace G] [IsManifold I' ∞ P.E] [T2Space M] [FiniteDimensional ℝ E] in
/-- The form of a graph changes between products of charts as a form of top degree. -/
theorem isTopForm_graphForm (D : Diagram (Fin m) Empty) (B : LinearMap.BilinForm ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (q : M → P.E) :
    IsTopForm fun (x : Fin m → M) u =>
      graphForm I D B b L q x fun a t => Diagram.slotVector t u a := by
  choose ψ hψ using fun x => exists_alternatingMap_graphForm (I := I) D B b L q x
  have hs : ∀ u : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3),
      (fun a t => Diagram.slotVector t u a) = fun a => Pi.single a.1 (u a) := fun u => by
    funext a t
    simp only [Diagram.slotVector, Pi.single_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  refine Manifold3.KKT.isTopForm_charts fun x u K => ?_
  simpa only [hψ, hs] using Manifold3.KKT.isLinearTopForm_alternating ψ x u K

omit [T2Space G] [CompactSpace G] in
/-- The form of a graph of a polar kernel is integrable near every configuration. -/
theorem IsPolarKernel.isLocallyIntegrable_graphForm (h : IsPolarKernel Θ B τ hτ L ρ)
    (hs : ∀ z : Fin m → M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ range z ⊆ U)
    (hsymm : ∀ x y, B x y = B y x) (hinv : IsInvariantUnderAdjointAction I G B)
    (hD : D.HasNoLoop) {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {q : M → P.E}
    (hq : ∀ y, P.proj (q y) = y) :
    IsLocallyIntegrable fun (x : Fin m → M) u =>
      graphForm I D B b L q x fun a t => Diagram.slotVector t u a := by
  classical
  refine isLocallyIntegrable_of_places (isTopForm_graphForm D B b L q) fun z => ?_
  obtain ⟨U, s, hsU, hzU⟩ := hs z
  have hz : ∀ v, z v ∈ U := fun v => hzU (mem_range_self v)
  let ζ : (Fin m × Fin 3 → Fin (finrank ℝ E)) → Fin m × Fin 3 →
      (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ := fun κ t =>
    kernelComponent L s (b (κ t)) (b (κ (D.slotPair t)))
  choose N hN hint using fun κ => exists_integrableOn_edgePull (D := D) (ζ := ζ κ) hD z hsU.1 hz
    (fun _ p₀ => h.contDiffOn_kernelComponent hsU _ _ p₀)
    fun _ x hx => h.extendsToBlowupAt hsU _ _ hx
  have hev : ∀ᶠ y in 𝓝 (fun v => extChartAt (𝓡 3) (z v) (z v)),
      (∀ κ, y ∈ N κ) ∧ ∀ v, (extChartAt (𝓡 3) (z v)).symm (y v) ∈ U :=
    (eventually_all.2 hN).and (eventually_all.2 fun v => by
      have hc : ContinuousAt (fun y : Fin m → E3 => (extChartAt (𝓡 3) (z v)).symm (y v))
          (fun v => extChartAt (𝓡 3) (z v) (z v)) :=
        ContinuousAt.comp (g := (extChartAt (𝓡 3) (z v)).symm)
          (f := fun y : Fin m → E3 => y v) (continuousAt_extChartAt_symm (I := 𝓡 3) (z v))
          (continuous_apply v).continuousAt
      exact hc.preimage_mem_nhds (hsU.1.mem_nhds (by rw [extChartAt_to_inv]; exact hz v)))
  obtain ⟨O, hOsub, hO, hmem⟩ := _root_.mem_nhds_iff.1 hev
  refine ⟨O, hO.mem_nhds hmem, ?_⟩
  let A : Fin m → (Fin m → E3) → M := fun v y => (extChartAt (𝓡 3) (z v)).symm (y v)
  have hsum : IntegrableOn (fun y => ∑ κ, (∏ v : Fin m,
      structureConstant I (G := G) B b (κ (v, 0)) (κ (v, 1)) (κ (v, 2))) *
        edgePull D (ζ κ) A y (pointBasis m)) (O ∩ Diagram.configurationChartDomain z) :=
    integrable_finsetSum _ fun κ _ => ((hint κ).mono_set
      (inter_subset_inter_left _ fun y hy => (hOsub hy).1 κ)).const_mul _
  refine hsum.congr_fun (fun y hy => ?_)
    (hO.inter (isOpen_configurationChartDomain z)).measurableSet
  have hw : (fun (a : Fin m × Fin 3) v => mfderiv 𝓘(ℝ, Fin m → E3) (𝓡 3) (A v) y (pointBasis m a)) =
      fun a v => Diagram.slotVector v
        (Diagram.configurationChartFrame z fun v => (extChartAt (𝓡 3) (z v)).symm (y v)) a := by
    funext a v
    have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) (z v)).symm (y v) := by
      simpa [mdifferentiableWithinAt_univ] using
        mdifferentiableWithinAt_extChartAt_symm (hy.2.1 v)
    show mfderiv 𝓘(ℝ, Fin m → E3) (𝓡 3)
        ((extChartAt (𝓡 3) (z v)).symm ∘ fun w : Fin m → E3 => w v) y (pointBasis m a) = _
    rw [mfderiv_comp y hd (differentiableAt_apply v y).mdifferentiableAt, mfderiv_eq_fderiv,
      mfderiv_chart_symm (z v) (hy.2.1 v),
      show fderiv ℝ (fun w : Fin m → E3 => w v) y = ContinuousLinearMap.proj v from
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) v).fderiv, pointBasis_apply]
    show tangentCoordChange (𝓡 3) (z v) ((extChartAt (𝓡 3) (z v)).symm (y v))
        ((extChartAt (𝓡 3) (z v)).symm (y v))
        ((Pi.single a.1 (EuclideanSpace.single a.2 (1 : ℝ)) : Fin m → E3) v) = _
    unfold Diagram.slotVector Diagram.configurationChartFrame
    split
    · next hav => subst hav; rw [Pi.single_eq_same]
    · next hav => rw [Pi.single_eq_of_ne (Ne.symm hav), map_zero]
  show _ = graphForm I D B b L q _ _
  rw [graphForm_eq_section h.equivariant hsymm hinv hb hq (fun y hy => (hsU.2.2 y hy).1) D
    (hOsub hy.1).2]
  refine Finset.sum_congr rfl fun κ _ => congrArg (_ * ·) ?_
  show D.edgeWedge (ζ κ) _ _ = _
  rw [hw]

omit [T2Space G] [CompactSpace G] in
/-- Integrals over configurations only depend on the values at configurations of distinct
points. -/
theorem isIntegralOverConfigurations_congr [CompactSpace M]
    {F F' : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (h : ∀ x : Fin m → M, Function.Injective x → F' x = F x) {r : ℝ}
    (hr : Diagram.IsIntegralOverConfigurations o F r) :
    Diagram.IsIntegralOverConfigurations o F' r := by
  intro w hw
  obtain ⟨hi, hsum⟩ := hr w hw
  have he : ∀ c : Fin m → M, EqOn (Diagram.weightedIntegrand o F' (fun a b => w a b) c)
      (Diagram.weightedIntegrand o F (fun a b => w a b) c) (Diagram.configurationChartDomain c) :=
    fun c y hy => by simp only [Diagram.weightedIntegrand, h _ hy.2]
  exact ⟨fun c => (hi c).congr_fun (he c).symm (isOpen_configurationChartDomain c).measurableSet,
    (finsum_congr fun c => setIntegral_congr_fun
      (isOpen_configurationChartDomain c).measurableSet (he c)).trans hsum⟩

variable [CompactSpace M]

/-- **A graph without an edge from a vertex to itself has exactly one integral in a polar
kernel.** -/
theorem IsPolarKernel.existsUnique_isGraphIntegral
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (h : IsPolarKernel Θ B τ hτ L ρ) (hD : D.HasNoLoop) :
    ∃! r, IsGraphIntegral I o D B L r := by
  obtain ⟨b₀, hb₀⟩ := exists_bilinForm_orthonormal_basis hB.1 hB.2.1
  obtain ⟨q₀, hq₀⟩ := exists_fibre_choice (P := P)
  obtain ⟨r, hr, hu⟩ := ConfigurationPartition.existsUnique_isIntegralOverConfigurations o
    (isTopForm_graphForm D B b₀ L q₀) (h.isLocallyIntegrable_graphForm
      (fun z => exists_isParallelSection_finite Θ (finite_range z) hq₀) hB.1.eq hB.2.2 hD hb₀ hq₀)
  refine ⟨r, ⟨⟨b₀, hb₀⟩, fun b hb q hq => ?_⟩, fun r' hr' => hu r' (hr'.2 b₀ hb₀ q₀ hq₀)⟩
  refine isIntegralOverConfigurations_congr (fun x _ => ?_) hr
  rw [graphForm_eq_section h.equivariant hB.1.eq hB.2.2 hb hq (U := univ) (fun y _ => hq₀ y) D
      fun i => mem_univ (x i),
    graphForm_eq_of_orthonormal hB.1.eq hb hb₀]

/-- **A polar kernel has exactly one sum over the graphs** without an edge from a vertex to itself.
-/
theorem IsPolarKernel.existsUnique_isLooplessSum
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (h : IsPolarKernel Θ B τ hτ L ρ) (l : ℕ) :
    ∃! r, IsLooplessSum I o B L l r := by
  classical
  have hex : ∀ D : Diagram (Fin (2 * l)) Empty, ∃ r,
      D.HasNoLoop → IsGraphIntegral I o D B L r := fun D => by
    by_cases hD : D.HasNoLoop
    · obtain ⟨r, hr, -⟩ := h.existsUnique_isGraphIntegral (o := o) hB hD
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun hD' => absurd hD' hD⟩
  choose J hJ using hex
  refine ⟨_, ⟨J, fun D _ hD => hJ D hD, rfl⟩, fun r hr => ?_⟩
  obtain ⟨J', hJ', rfl⟩ := hr
  refine congrArg (_ * ·) (finsum_mem_congr rfl fun D hD => ?_)
  exact (h.existsUnique_isGraphIntegral hB hD.2).unique (hJ' D hD.1 hD.2) (hJ D hD.2)

omit [T2Space G] [CompactSpace G] [IsManifold I' ∞ P.E] [FiniteDimensional ℝ E] in
/-- The sum over the graphs without an edge from a vertex to itself only depends on the kernel at
pairs over distinct points. -/
theorem isLooplessSum_congr (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p')
    {l : ℕ} {r : ℝ} (h : IsLooplessSum I o B L l r) : IsLooplessSum I o B L' l r := by
  obtain ⟨J, hJ, rfl⟩ := h
  refine ⟨J, fun D hc hD => ⟨(hJ D hc hD).1, fun b hb q hq => ?_⟩, rfl⟩
  exact isIntegralOverConfigurations_congr
    (fun x hx => by simp only [graphForm_congr hD b heq hq hx]) ((hJ D hc hD).2 b hb q hq)

end Gauge.AxelrodSinger

end
