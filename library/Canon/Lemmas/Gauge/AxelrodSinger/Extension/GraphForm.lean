/-
The components of a polar kernel and the forms of graphs in a parallel section.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.Stratum
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Lemmas.Gauge.GraphForm
import Canon.Lemmas.Jacobi.PointClusters.Integrable
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Graph forms of a polar kernel

Finitely many points lie in the domain of one parallel section, read in which the components of a
polar kernel are smooth off the diagonal and extend to the blow-up.  The form of a graph, which is
alternating, can be read in this section.

## Main results

* `Gauge.AxelrodSinger.exists_isParallelSection_finite`: the section.
* `Gauge.AxelrodSinger.IsPolarKernel.contDiffOn_kernelComponent`,
  `Gauge.AxelrodSinger.IsPolarKernel.extendsToBlowupAt`: the components.
* `Gauge.AxelrodSinger.graphForm_eq_section`: the form in the section.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Module Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)

/-- Finitely many points lie in the domain of one parallel section. -/
theorem exists_isParallelSection_finite {F : Set M} (hF : F.Finite) {q : M → P.E}
    (hq : ∀ y, P.proj (q y) = y) :
    ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ F ⊆ U := by
  classical
  obtain ⟨V, hV, hdisj⟩ := hF.t2_separation
  choose U s hUV hxU hs _ using fun x : M =>
    exists_isParallelSection Θ (q x) (hV x).2 (by rw [hq]; exact (hV x).1)
  simp only [hq] at hxU
  let t : M → P.E := fun y => if h : ∃ x ∈ F, y ∈ U x then s h.choose y else q y
  have ht : ∀ x ∈ F, ∀ y ∈ U x, t y = s x y := fun x hx y hy => by
    have hex : ∃ x ∈ F, y ∈ U x := ⟨x, hx, hy⟩
    have he : hex.choose = x := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hex.choose_spec.1 hx hne) (hUV _ hex.choose_spec.2)
        (hUV x hy)
    simp only [t, dif_pos hex, he]
  refine ⟨⋃ x ∈ F, U x, t, ⟨isOpen_biUnion fun x _ => (hs x).1, fun y hy => ?_, fun y hy => ?_⟩,
    fun x hx => mem_biUnion hx (hxU x)⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    have hev : t =ᶠ[𝓝 y] s x := by
      filter_upwards [(hs x).1.mem_nhds hyx] with z hz using ht x hx z hz
    exact (((hs x).2.1.contMDiffAt ((hs x).1.mem_nhds hyx)).congr_of_eventuallyEq
      hev).contMDiffWithinAt
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    have hev : t =ᶠ[𝓝 y] s x := by
      filter_upwards [(hs x).1.mem_nhds hyx] with z hz using ht x hx z hz
    rw [ht x hx y hyx, hev.mfderiv_eq]
    exact (hs x).2.2 y hyx

variable {Θ} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E}

omit [T2Space M] [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A component of a polar kernel in a parallel section is smooth off the diagonal. -/
theorem IsPolarKernel.contDiffOn_kernelComponent (h : IsPolarKernel Θ B τ hτ L ρ)
    (hs : IsParallelSection Θ U s) (ξ ζ : E) (p₀ : M × M) :
    ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (kernelComponent L s ξ ζ))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2}) := by
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (E →L[ℝ] E →L[ℝ] ℝ) ℝ (Fin 2) ev).contDiff.comp_contDiffOn (h.smooth U U s s hs hs p₀)

omit [T2Space M] [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A component of a polar kernel in a parallel section extends to the blow-up over its
domain. -/
theorem IsPolarKernel.extendsToBlowupAt (h : IsPolarKernel Θ B τ hτ L ρ)
    (hs : IsParallelSection Θ U s) (ξ ζ : E) {x : M} (hx : x ∈ U) :
    ExtendsToBlowupAt (kernelComponent L s ξ ζ) x := by
  intro c hc v hv
  obtain ⟨F, hF, hFeq, -⟩ := h.boundary c U s hs ξ ζ
  set T := (extChartAt (𝓡 3) c).target
  have hT : IsOpen T := isOpen_extChartAt_target c
  have hcT : extChartAt (𝓡 3) c x ∈ T := (extChartAt (𝓡 3) c).map_source hc
  have hsymm : ∀ z ∈ T, ContinuousAt (extChartAt (𝓡 3) c).symm z := fun z hz =>
    (continuousOn_extChartAt_symm c).continuousAt (hT.mem_nhds hz)
  refine ⟨chartPairDomain c U, ?_, F, hF, fun p hp hpos => ?_⟩
  · have hmem : ((extChartAt (𝓡 3) c x, 0, v) : PolarSpace) ∈ chartPairDomain c U := by
      have e : extChartAt (𝓡 3) c x + (0 : ℝ) • v = extChartAt (𝓡 3) c x := by
        rw [zero_smul, add_zero]
      refine ⟨hcT, ?_, ?_, ?_, hv⟩
      · show extChartAt (𝓡 3) c x + (0 : ℝ) • v ∈ T
        rw [e]
        exact hcT
      · show (extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c x) ∈ U
        rw [(extChartAt (𝓡 3) c).left_inv hc]
        exact hx
      · show (extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c x + (0 : ℝ) • v) ∈ U
        rw [e, (extChartAt (𝓡 3) c).left_inv hc]
        exact hx
    have h1 : ContinuousAt (fun p : PolarSpace => (polarMap p).1) (extChartAt (𝓡 3) c x, 0, v) :=
      continuousAt_fst
    have h2 : ContinuousAt (fun p : PolarSpace => (polarMap p).2) (extChartAt (𝓡 3) c x, 0, v) := by
      show ContinuousAt (fun p : PolarSpace => p.1 + p.2.1 • p.2.2) _
      fun_prop
    filter_upwards [h1.preimage_mem_nhds (hT.mem_nhds hmem.1),
      h2.preimage_mem_nhds (hT.mem_nhds hmem.2.1),
      ((hsymm _ hmem.1).comp (f := fun p : PolarSpace => (polarMap p).1) h1).preimage_mem_nhds
        (hs.1.mem_nhds hmem.2.2.1),
      ((hsymm _ hmem.2.1).comp (f := fun p : PolarSpace => (polarMap p).2) h2).preimage_mem_nhds
        (hs.1.mem_nhds hmem.2.2.2.1),
      (isOpen_ne_fun (f := fun p : PolarSpace => p.2.2) (g := fun _ => (0 : E3)) (by fun_prop)
        continuous_const).mem_nhds (show v ≠ 0 from hv)] with p a b c' d e
    exact ⟨a, b, c', d, e⟩
  · rw [hFeq p hp hpos]
    refine pairPull_eq_mfderiv ?_ ?_
    · exact (((contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
        (hT.mem_nhds hp.1)).mdifferentiableAt (by simp)).comp p (f := fun p : PolarSpace => p.1)
          (by fun_prop : DifferentiableAt ℝ (fun p : PolarSpace => p.1) p).mdifferentiableAt
    · exact (((contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
        (hT.mem_nhds hp.2.1)).mdifferentiableAt (by simp)).comp p
          (f := fun p : PolarSpace => p.1 + p.2.1 • p.2.2)
          (by fun_prop : DifferentiableAt ℝ (fun p : PolarSpace => p.1 + p.2.1 • p.2.2)
            p).mdifferentiableAt

omit [T2Space G] [CompactSpace G] [T2Space M] [IsManifold (𝓡 3) ∞ M] [IsManifold I' ∞ P.E] in
/-- At configurations in the domain of a section the form of a graph in an equivariant kernel may be
read in it. -/
theorem graphForm_eq_section (hL : ∀ (a b : G) (p p' : P.E)
      (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L (op a • p) (op b • p') v ξ ζ =
        L p p' v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (hsymm : ∀ x y, B x y = B y x) (hinv : IsInvariantUnderAdjointAction I G B)
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {q : M → P.E} (hq : ∀ y, P.proj (q y) = y) (hs : ∀ y ∈ U, P.proj (s y) = y)
    {m : ℕ} (D : Diagram (Fin m) Empty) {x : Fin m → M} (hx : ∀ i, x i ∈ U) :
    graphForm I D B b L q x = graphForm I D B b L s x := by
  classical
  let a : M → G := fun y =>
    if hy : y ∈ U then (P.exists_smul_eq (p := q y) (q := s y) (by rw [hq, hs y hy])).choose else 1
  have ha : ∀ i, op (a (x i)) • q (x i) = s (x i) := fun i => by
    simp only [a, dif_pos (hx i)]
    exact (P.exists_smul_eq (p := q (x i)) (q := s (x i)) (by rw [hq, hs _ (hx i)])).choose_spec
  rw [← graphForm_eq_of_fibre_change (D := D) hsymm hinv hL hb a]
  funext w
  simp only [graphForm, Diagram.edgeWedge, kernelComponent, ha]

omit [T2Space G] [CompactSpace G] [T2Space M] [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] in
/-- The form of a graph is alternating and multilinear in the tangent vectors. -/
theorem exists_alternatingMap_graphForm {m : ℕ} (D : Diagram (Fin m) Empty)
    (B : LinearMap.BilinForm ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (q : M → P.E) (x : Fin m → M) :
    ∃ ψ : (Fin m → EuclideanSpace ℝ (Fin 3)) [⋀^(Fin m × Fin 3)]→ₗ[ℝ] ℝ,
      ∀ w, graphForm I D B b L q x w = ψ w := by
  classical
  let colour : (Fin m × Fin 3 → Fin (finrank ℝ E)) → ℝ := fun κ => ∏ v : Fin m,
    structureConstant I (G := G) B b (κ (v, 0)) (κ (v, 1)) (κ (v, 2))
  have hex : ∀ κ : Fin m × Fin 3 → Fin (finrank ℝ E),
      ∃ ψ : (Fin m → EuclideanSpace ℝ (Fin 3)) [⋀^(Fin m × Fin 3)]→ₗ[ℝ] ℝ, ∀ w,
        D.edgeWedge (fun t => kernelComponent L q (b (κ t)) (b (κ (D.slotPair t)))) x w = ψ w :=
    fun κ => exists_alternatingMap_edgeWedge (D := D) x
  choose ψ hψ using hex
  refine ⟨∑ κ, colour κ • ψ κ, fun w => ?_⟩
  have hsum : ∀ S : Finset (Fin m × Fin 3 → Fin (finrank ℝ E)),
      (∑ κ ∈ S, colour κ • ψ κ) w = ∑ κ ∈ S, colour κ * ψ κ w := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply,
        AlternatingMap.smul_apply, smul_eq_mul, ih]
  exact (Finset.sum_congr rfl fun κ _ => congrArg (colour κ * ·) (hψ κ w)).trans
    (hsum Finset.univ).symm

omit [T2Space G] [CompactSpace G] [T2Space M] [IsManifold (𝓡 3) ∞ M] [IsManifold I' ∞ P.E]
  [FiniteDimensional ℝ E] in
/-- At configurations of distinct points the form of a graph without an edge from a vertex to
itself only reads the kernel at pairs over distinct points. -/
theorem graphForm_congr {m : ℕ} {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop)
    {B : LinearMap.BilinForm ℝ E} (b : Basis (Fin (finrank ℝ E)) ℝ E)
    {L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p') {q : M → P.E}
    (hq : ∀ y, P.proj (q y) = y) {x : Fin m → M} (hx : Function.Injective x) :
    graphForm I D B b L' q x = graphForm I D B b L q x := by
  funext w
  refine Finset.sum_congr rfl fun κ _ => congrArg (_ * ·) ?_
  unfold Diagram.edgeWedge
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun t _ => ?_))
  simp only [kernelComponent, heq _ _ (show P.proj (q (x t.1)) ≠ P.proj (q (x (D.slotPair t).1)) by
    rw [hq, hq]; exact hx.ne (slot_ends_ne hD t))]

end Gauge.AxelrodSinger

end
