/-
Parallel local sections of a bundle with a flat connection on a three-manifold.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Gauge.FlatLift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parallel local sections

Through every point of a smooth principal bundle with a flat connection over a three-manifold
passes a parallel local section, over an arbitrarily small neighbourhood: a ball in a chart is a
vector space, over which horizontal lifts solve the equation along the rays.

## Main results

* `Gauge.AxelrodSinger.exists_isParallelSection`.
-/

open MulOpposite Set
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
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)

/-- A smooth map from three-space to `M`, a diffeomorphism onto a neighbourhood of `x` inside
`U`, with its inverse. -/
theorem exists_parametrisation {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ (W : Set M) (ψ : EuclideanSpace ℝ (Fin 3) → M) (σ : M → EuclideanSpace ℝ (Fin 3)),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ψ 0 = x ∧ σ x = 0 ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ψ ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ,
          EuclideanSpace ℝ (Fin 3)) ∞ σ W ∧ (∀ u, ψ u ∈ W) ∧
      ∀ y ∈ W, ψ (σ y) = y := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (extChartAt (𝓡 3) x x) r ⊆
      (extChartAt (𝓡 3) x).target ∩ (extChartAt (𝓡 3) x).symm ⁻¹' U := by
    refine Metric.isOpen_iff.1 ((continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) hU) _ ⟨mem_extChartAt_target x, ?_⟩
    show (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) ∈ U
    rwa [extChartAt_to_inv]
  let b := OpenPartialHomeomorph.univBall (extChartAt (𝓡 3) x x) r
  have hsrc : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have htgt : b.target = Metric.ball (extChartAt (𝓡 3) x x) r :=
    OpenPartialHomeomorph.univBall_target _ hr
  have hmem : ∀ u, b u ∈ Metric.ball (extChartAt (𝓡 3) x x) r := fun u => by
    rw [← htgt]
    exact b.map_source (by rw [hsrc]; exact mem_univ u)
  refine ⟨(extChartAt (𝓡 3) x).source ∩
      extChartAt (𝓡 3) x ⁻¹' Metric.ball (extChartAt (𝓡 3) x x) r,
    fun u => (extChartAt (𝓡 3) x).symm (b u), fun y => b.symm (extChartAt (𝓡 3) x y),
    ?_, ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  · have h := (hball hy.2).2
    rwa [mem_preimage, (extChartAt (𝓡 3) x).left_inv hy.1] at h
  · show (extChartAt (𝓡 3) x).symm (b 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, extChartAt_to_inv]
  · exact OpenPartialHomeomorph.univBall_symm_apply_center _ _
  · exact contMDiffOn_univ.1 ((contMDiffOn_extChartAt_symm x).comp
      OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      fun u _ => (hball (hmem u)).1)
  · exact (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn).comp
      ((contMDiffOn_extChartAt (I := 𝓡 3) (x := x)).mono fun y hy =>
        (extChartAt_source (I := 𝓡 3) x).le hy.1) fun y hy => hy.2
  · intro u
    refine ⟨(extChartAt (𝓡 3) x).map_target (hball (hmem u)).1, ?_⟩
    show extChartAt (𝓡 3) x ((extChartAt (𝓡 3) x).symm (b u)) ∈ Metric.ball (extChartAt (𝓡 3) x x) r
    rw [(extChartAt (𝓡 3) x).right_inv (hball (hmem u)).1]
    exact hmem u
  · intro y hy
    show (extChartAt (𝓡 3) x).symm (b (b.symm (extChartAt (𝓡 3) x y))) = y
    rw [b.right_inv (htgt.ge hy.2), (extChartAt (𝓡 3) x).left_inv hy.1]

/-- **Parallel local sections.**  Through every point of the bundle passes a parallel section over
an open set inside a given neighbourhood of its image. -/
theorem exists_isParallelSection (p : P.E) {V : Set M} (hV : IsOpen V) (hp : P.proj p ∈ V) :
    ∃ (U : Set M) (s : M → P.E),
      U ⊆ V ∧ P.proj p ∈ U ∧ IsParallelSection Θ U s ∧ s (P.proj p) = p := by
  have : LieGroup I (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact LieGroup.of_le (I := I) (n := ∞) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨e, hb, he, hes, het⟩ := hP.exists_trivialization (P.proj p)
  obtain ⟨W, ψ, σ, hW, hxW, hWs, hψ0, hσ0, hψ, hσ, hψW, hψσ⟩ :=
    exists_parametrisation (hV.inter e.open_baseSet) ⟨hp, hb⟩
  set c : G := (e p).2
  set r : EuclideanSpace ℝ (Fin 3) → P.E := fun u => e.toOpenPartialHomeomorph.symm (ψ u, c)
  have hrm : ∀ u, (ψ u, c) ∈ e.target := fun u => e.mem_target.2 (hWs (hψW u)).2
  have hr : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I' ∞ r := fun u =>
    (het.contMDiffAt (e.open_target.mem_nhds (hrm u))).comp u
      ((hψ u).prodMk contMDiffAt_const)
  have hproj : ∀ u, P.proj (r u) = ψ u := fun u => e.proj_symm_apply (hrm u)
  obtain ⟨g, hg, hg0, hhor⟩ := PrincipalBundle.exists_horizontal_gauge
    (Θ := fun _ : ℝ => (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G))
    (fun _ => Θ.2.1) (Θ.2.1.contMDiff.comp contMDiff_snd) (fun _ => Θ.2.2) hr
  set S : EuclideanSpace ℝ (Fin 3) → P.E := fun u => op (g (0, u)) • r u
  have hS : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I' ∞ S :=
    hP.contMDiff_smul.comp
      (hr.prodMk (hg.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contMDiff))
  refine ⟨W, fun y => S (σ y), fun y hy => (hWs hy).1, hxW,
    ⟨hW, hS.comp_contMDiffOn hσ, fun y hy => ⟨?_, fun v => ?_⟩⟩, ?_⟩
  · show P.proj (op (g (0, σ y)) • r (σ y)) = y
    rw [P.proj_smul, hproj, hψσ y hy]
  · show (Θ : ∀ q : P.E, TangentSpace I' q →L[ℝ] GroupLieAlgebra I G) ((S ∘ σ) y)
      (mfderiv (𝓡 3) I' (S ∘ σ) y v) = 0
    rw [mfderiv_comp y (hS.mdifferentiableAt (by simp))
      ((hσ.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp))]
    exact hhor 0 (σ y) _
  · show op (g (0, σ (P.proj p))) • r (σ (P.proj p)) = p
    rw [hσ0, hg0, op_one, one_smul]
    show e.toOpenPartialHomeomorph.symm (ψ 0, c) = p
    rw [hψ0, ← e.coe_fst' hb]
    exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hb)

end Gauge.AxelrodSinger

end
