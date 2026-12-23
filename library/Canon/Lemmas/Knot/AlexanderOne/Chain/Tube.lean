/-
Thin tubes around the spheres of chains.
-/
import Canon.Lemmas.DiscEmbedding.NormalThickening
import Canon.Lemmas.Knot.AlexanderOne.Chain.Pushoff
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Tubes around the spheres of chains

Read in the ball, the sphere of a chain whose slope is less than its base has bijective
differential along its core, so with the fibres shrunk it is an immersion of all of `S² × ℝ²`
into any open set that contains the core.

## Main results

* `Knot.AlexanderOne.Chain.eventually_bijective_mfderiv`
* `Knot.AlexanderOne.Chain.MovieChain.exists_tube`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

variable {E H F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map to a vector space with bijective differential at a point has it nearby. -/
theorem eventually_bijective_mfderiv {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {x : M}
    (h : Bijective (mfderiv I 𝓘(ℝ, F) f x)) :
    ∀ᶠ y in 𝓝 x, Bijective (mfderiv I 𝓘(ℝ, F) f y) := by
  set φ := extChartAt I x
  set g : E → F := f ∘ φ.symm with hg
  have hgc : ContDiffOn ℝ ∞ g φ.target := by
    have := (hf.comp_contMDiffOn (s := φ.target) (contMDiffOn_extChartAt_symm x))
    exact contMDiffOn_iff_contDiffOn.1 this
  have ho : IsOpen φ.target := isOpen_extChartAt_target x
  have hchain : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, F) f y =
      (fderiv ℝ g (φ y)).comp (mfderiv I 𝓘(ℝ, E) φ y) := fun y hy => by
    have he : f =ᶠ[𝓝 y] g ∘ φ := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
      simp only [hg, comp_apply, φ.left_inv hz]
    rw [he.mfderiv_eq]
    exact (((hgc.differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds (φ.map_source hy))).hasFDerivAt.hasMFDerivAt.comp y
        (mdifferentiableAt_extChartAt (extChartAt_source I x ▸ hy)).hasMFDerivAt).mfderiv
  have hbij : ∀ y ∈ φ.source, Bijective (mfderiv I 𝓘(ℝ, E) φ y) := fun y hy => by
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) hy
    rw [← he]
    exact e.bijective
  have hx : x ∈ φ.source := mem_extChartAt_source x
  have h0 : Bijective (fderiv ℝ g (φ x)) := by
    have h' : Bijective fun w => fderiv ℝ g (φ x) (mfderiv I 𝓘(ℝ, E) φ x w) := by
      rw [hchain x hx] at h
      exact h
    exact (Bijective.of_comp_iff (fderiv ℝ g (φ x)) (hbij x hx)).1 h'
  have hev := DiscEmbedding.eventually_bijective_of_continuousWithinAt (A := fderiv ℝ g)
    ((hgc.continuousOn_fderiv_of_isOpen ho (by simp)) _ (φ.map_source hx)) h0
  rw [ho.nhdsWithin_eq (φ.map_source hx)] at hev
  filter_upwards [(continuousAt_extChartAt x).eventually hev,
    (isOpen_extChartAt_source x).mem_nhds hx] with y hy hys
  rw [hchain y hys]
  exact hy.comp (hbij y hys)

namespace MovieChain

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable (Q : MovieChain)

/-- The sphere of a chain read in the ball is smooth. -/
theorem contMDiff_depthMap :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓡 4) ∞ Q.depthMap :=
  contDiff_depthPoint.contMDiff.comp Q.contMDiff_point

/-- Along the core its differential is bijective. -/
theorem bijective_mfderiv_depthMap (hb : Q.slope < Q.base)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓡 4) Q.depthMap (u, 0)) := by
  set x := (u, (0 : EuclideanSpace ℝ (Fin 2)))
  have hp := Q.point_zero_snd_pos hb u
  have hd := (contDiff_depthPoint.differentiable (by simp) (Q.point x)).hasFDerivAt
  rw [show Q.depthMap = depthPoint ∘ Q.point from rfl]
  erw [(hd.hasMFDerivAt.comp x ((Q.contMDiff_point x).mdifferentiableAt
    (by simp)).hasMFDerivAt).mfderiv]
  have hb' : Surjective (fderiv ℝ depthPoint (Q.point x)) := ?_
  · have h1 : Bijective (fderiv ℝ depthPoint (Q.point x)) := ⟨injective_fderiv_depthPoint hp, hb'⟩
    have h2 := h1.comp (Q.bijective_mfderiv_point u)
    exact h2
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ depthPoint (Q.point x) :
      EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) (by simp)).1
    (injective_fderiv_depthPoint hp)

/-- **A thin tube.** With the fibres shrunk by a suitable injective map the sphere lies in a given
open set around its core and has everywhere bijective differential. -/
theorem exists_tube (hb : Q.slope < Q.base) {O : Set (EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O)
    (hcore : ∀ u, Q.depthMap (u, 0) ∈ O) :
    ∃ β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ β ∧ β 0 = 0 ∧
      Injective β ∧ ∀ u v, Q.depthMap (u, β v) ∈ O ∧
        Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓡 4)
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
            Q.depthMap (q.1, β q.2)) (u, v)) := by
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ u ∈ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), Q.depthMap (u, v) ∈ O ∧
        Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓡 4) Q.depthMap
          (u, v)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have h1 : ∀ᶠ x in 𝓝 (u, (0 : EuclideanSpace ℝ (Fin 2))), Q.depthMap x ∈ O :=
      Q.contMDiff_depthMap.continuous.continuousAt.eventually_mem (hO.mem_nhds (hcore u))
    have h2 := eventually_bijective_mfderiv Q.contMDiff_depthMap (Q.bijective_mfderiv_depthMap hb u)
    exact (continuous_swap.tendsto ((0 : EuclideanSpace ℝ (Fin 2)), u)).eventually (h1.and h2)
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  set e := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ε
  have hball : ∀ v, e v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε := fun v =>
    OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hε ▸
      e.map_source (by simp [e])
  refine ⟨e, OpenPartialHomeomorph.contDiff_univBall, OpenPartialHomeomorph.univBall_apply_zero _ _,
    fun v w h => e.injOn (by simp [e]) (by simp [e]) h, fun u v => ?_⟩
  obtain ⟨hmem, hbij⟩ := hsub (mem_ball.1 (hball v)) u trivial
  refine ⟨hmem, ?_⟩
  have hed : DifferentiableAt ℝ e v :=
    (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).differentiable (by simp) v
  have hes : DifferentiableAt ℝ e.symm (e v) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds (hball v))).differentiableAt (by simp)
  have hBinj : Injective (fderiv ℝ e v) := by
    have hid : ⇑e.symm ∘ ⇑e = id := funext fun w => e.left_inv (by simp [e])
    have h := hes.hasFDerivAt.comp v hed.hasFDerivAt
    rw [hid] at h
    intro w w' hw
    have h' := h.unique (hasFDerivAt_id v)
    have e1 := congrArg (fun T => T w) h'
    have e2 := congrArg (fun T => T w') h'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
    rw [← e1, ← e2, hw]
  set x := (u, v)
  have hfst := hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x
  have hsnd := hed.hasFDerivAt.hasMFDerivAt.comp x
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x)
  have hc := ((Q.contMDiff_depthMap (u, e v)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (hfst.prodMk hsnd)
  rw [show (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
    Q.depthMap (q.1, e q.2)) = Q.depthMap ∘ _ from rfl]
  erw [hc.mfderiv]
  refine hbij.comp ?_
  refine bijective_id.prodMap ⟨hBinj, ?_⟩
  exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ e v : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 hBinj

end MovieChain

end Knot.AlexanderOne.Chain
