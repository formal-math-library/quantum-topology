/-
The two sides of a smooth arc on a surface.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.PlanarChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Convex

/-!
# The sides of a smooth arc

A smooth arc in the interior of a surface has two sides near each of its inner points, and a smooth
arc on the boundary has one.

## Main definitions and results

* `Published2.Links.EmbeddedGraph.IsSmoothArc`: smooth arcs on a surface;
* `Published2.Links.EmbeddedGraph.IsSmoothArc.exists_sides`: their sides.
-/

open Filter Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.EmbeddedGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- A simple arc on a surface, run through from `0` to `1`, that is smooth with non-zero velocity
between its ends and runs there in the interior of the surface or on its boundary. -/
structure IsSmoothArc (γ : ℝ → M) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  contMDiffOn : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Ioo 0 1)
  immersion : ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) γ t (1 : ℝ) ≠ 0
  interior_or_boundary :
    MapsTo γ (Ioo 0 1) ((𝓡∂ 2).interior M) ∨ MapsTo γ (Ioo 0 1) ((𝓡∂ 2).boundary M)

variable {γ : ℝ → M} {t : ℝ}

/-- A smooth arc read in the chart at an inner point has a non-zero derivative there. -/
theorem IsSmoothArc.exists_hasStrictDerivAt (h : IsSmoothArc γ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ v ≠ 0, HasStrictDerivAt (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s)) v t := by
  have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ t := h.contMDiffOn.contMDiffAt (Ioo_mem_nhds ht.1 ht.2)
  have hc : ContDiffAt ℝ ∞ (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s)) t :=
    ((contMDiffAt_extChartAt (x := γ t)).comp t hγ).contDiffAt
  refine ⟨_, fun hv => h.immersion t ht ?_, hc.hasStrictDerivAt (by simp)⟩
  rw [(hγ.mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, Function.comp_def, mfld_simps, fderivWithin_univ]
  exact hv

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- The inside of a smooth arc on the boundary is a neighbourhood of its points in the boundary. -/
theorem IsSmoothArc.image_mem_nhdsWithin_boundary (h : IsSmoothArc γ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : MapsTo γ (Ioo 0 1) ((𝓡∂ 2).boundary M)) :
    γ '' Ioo 0 1 ∈ 𝓝[(𝓡∂ 2).boundary M] (γ t) := by
  obtain ⟨v, hv, hd⟩ := h.exists_hasStrictDerivAt ht
  set φ := extChartAt (𝓡∂ 2) (γ t)
  have h0 {y : M} (hy : y ∈ φ.source) (hyb : y ∈ (𝓡∂ 2).boundary M) : φ y 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (extChartAt_source (𝓡∂ 2) (γ t) ▸ hy)).1 hyb
  have hγ := h.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hs : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 ∧ γ s ∈ φ.source :=
    (isOpen_Ioo.eventually_mem ht).and (hγ.eventually (extChartAt_source_mem_nhds (γ t)))
  -- the arc runs along the second coordinate axis
  have hd' (i : Fin 2) : HasStrictDerivAt (fun s => φ (γ s) i) (v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasStrictFDerivAt.comp_hasStrictDerivAt t hd
  have hv0 : v 0 = 0 := (hd' 0).hasDerivAt.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq
    (hs.mono fun s hs => h0 hs.2 (hb hs.1)))
  have hv1 : v 1 ≠ 0 := fun e => hv (PiLp.ext (Fin.forall_fin_two.2 ⟨hv0, e⟩))
  have hn := (hd' 1).map_nhds_eq hv1 ▸ image_mem_map hs
  have hc : ContinuousAt (fun y => φ y 1) (γ t) :=
    (PiLp.continuous_apply 2 _ 1).continuousAt.comp (continuousAt_extChartAt (I := 𝓡∂ 2) (γ t))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds hn),
    mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (γ t)), self_mem_nhdsWithin]
    with y ⟨s, ⟨hs, hss⟩, hsy⟩ hy hyb
  exact ⟨s, hs, φ.injOn hss hy (PiLp.ext (Fin.forall_fin_two.2
    ⟨(h0 hss (hb hs)).trans (h0 hy hyb).symm, hsy⟩))⟩

/-- About an inner point of a smooth arc that lies in the interior of the surface there are
coordinates in which the arc is the real axis. -/
theorem IsSmoothArc.exists_straightening (h : IsSmoothArc γ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hi : γ t ∈ (𝓡∂ 2).interior M) :
    ∃ e : OpenPartialHomeomorph ℂ M, (t : ℂ) ∈ e.source ∧ ∀ᶠ s : ℝ in 𝓝 t, e s = γ s := by
  have : IsManifold (𝓡∂ 2) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨v, hv, hd⟩ := h.exists_hasStrictDerivAt ht
  let Φ := Manifold.planarChart (𝓡∂ 2) (γ t)
  have hΦ : γ t ∈ Φ.source := Manifold.mem_planarChart_source.2 ⟨mem_chart_source _ _, hi⟩
  let w : ℂ := Manifold.planeToComplex v
  have hw : w ≠ 0 := (LinearIsometryEquiv.map_eq_zero_iff _).not.2 hv
  have hc : HasStrictDerivAt (fun s => Φ (γ s)) w t :=
    (Manifold.planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasStrictFDerivAt
      |>.comp_hasStrictDerivAt t hd
  let G : ℂ → ℂ := fun z => Φ (γ z.re) + z.im • (Complex.I * w)
  have hG : HasStrictFDerivAt G (((ContinuousLinearEquiv.smulLeft (Units.mk0 w hw) :
      ℂ ≃L[ℂ] ℂ).restrictScalars ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) t := by
    have h1 := HasStrictFDerivAt.comp (f := Complex.re) (t : ℂ) hc.hasStrictFDerivAt
      Complex.reCLM.hasStrictFDerivAt
    refine (h1.add (Complex.imCLM.hasStrictFDerivAt.smul_const (Complex.I * w))).congr_fderiv ?_
    ext z
    show z.re • w + z.im • (Complex.I * w) = w * z
    conv_rhs => rw [← Complex.re_add_im z]
    simp only [Complex.real_smul]
    ring
  have hG0 (s : ℝ) : G s = Φ (γ s) := by simp [G]
  refine ⟨(hG.toOpenPartialHomeomorph G).trans Φ.symm,
    ⟨hG.mem_toOpenPartialHomeomorph_source, ?_⟩, ?_⟩
  · show G t ∈ Φ.target
    rw [hG0]
    exact Φ.map_source hΦ
  · have hγ := h.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)
    filter_upwards [hγ.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)] with s hs
    show Φ.symm (G s) = γ s
    rw [hG0, Φ.left_inv hs]

/-- **The sides of a smooth arc.**  Near an inner point a smooth arc cuts the surface into two
connected sides, which are one if the point is on the boundary.  All points of the arc nearby are in
the closure of both. -/
theorem IsSmoothArc.exists_sides [T2Space M] (h : IsSmoothArc γ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {O : Set M} (hO : O ∈ 𝓝 (γ t)) :
    ∃ N P Q : Set M, IsOpen N ∧ γ t ∈ N ∧ N ⊆ O ∧ IsPreconnected P ∧ IsPreconnected Q ∧
      N \ γ '' Ioo 0 1 = P ∪ Q ∧ N ∩ γ '' Ioo 0 1 ⊆ closure P ∩ closure Q ∧
      (γ t ∈ (𝓡∂ 2).boundary M → P = Q) := by
  rcases h.interior_or_boundary with hi | hb
  · obtain ⟨e, hte, he⟩ := h.exists_straightening ht (hi ht)
    have het : e t = γ t := he.self_of_nhds
    -- a disc about the point in which the arc is the diameter on the real axis
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 (he.and ((isOpen_Ioo.eventually_mem
      ht).and ((Complex.continuous_ofReal.tendsto t).eventually (e.open_source.mem_nhds hte))))
    have hO' : O \ γ '' (Icc 0 1 \ ball t δ) ∈ 𝓝 (e t) := by
      have hc : IsCompact (Icc (0 : ℝ) 1 \ ball t δ) := isCompact_Icc.diff isOpen_ball
      refine het ▸ inter_mem hO ((hc.image_of_continuousOn
        (h.continuousOn.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨s, hs, hst⟩
      exact hs.2 (h.injOn hs.1 (Ioo_subset_Icc_self ht) hst ▸ mem_ball_self hδ)
    obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff_ball.1 ((e.open_source.eventually_mem
      hte).and (((e.continuousAt hte).eventually hO').and
        ((Complex.continuous_re.tendsto (t : ℂ)).eventually (ball_mem_nhds t hδ))))
    have hB : ball (t : ℂ) ε ⊆ e.source := fun z hz => (hεB z hz).1
    have hreal {z : ℂ} (hz : z ∈ ball (t : ℂ) ε) : e z ∈ γ '' Ioo 0 1 ↔ z.im = 0 := by
      constructor
      · rintro ⟨s, hs, hsz⟩
        have hst : s ∈ ball t δ := by
          by_contra hn
          exact (hεB z hz).2.1.2 ⟨s, ⟨Ioo_subset_Icc_self hs, hn⟩, hsz⟩
        obtain ⟨h1, -, h2⟩ := hδs s hst
        rw [← e.injOn h2 (hB hz) (h1.trans hsz), Complex.ofReal_im]
      · intro h0
        obtain ⟨h1, h2, -⟩ := hδs z.re (hεB z hz).2.2
        rw [← Complex.re_add_im z, h0]
        simpa using ⟨_, h2, h1.symm⟩
    have hside {s : Set ℂ} (hs : Convex ℝ s) : IsPreconnected (e '' (ball (t : ℂ) ε ∩ s)) :=
      ((convex_ball _ _).inter hs).isPreconnected.image _
        (e.continuousOn.mono (inter_subset_left.trans hB))
    have hcl {s : Set ℂ} (hs : {z : ℂ | z.im = 0} ⊆ closure s) :
        e '' ball t ε ∩ γ '' Ioo 0 1 ⊆ closure (e '' (ball (t : ℂ) ε ∩ s)) := by
      rintro _ ⟨⟨z, hz, rfl⟩, hzγ⟩
      exact (e.continuousAt (hB hz)).continuousWithinAt.mem_closure_image
        (isOpen_ball.inter_closure ⟨hz, hs ((hreal hz).1 hzγ)⟩)
    refine ⟨e '' ball t ε, e '' (ball t ε ∩ {z | 0 < z.im}), e '' (ball t ε ∩ {z | z.im < 0}),
      e.isOpen_image_of_subset_source isOpen_ball hB, ⟨t, mem_ball_self hε, het⟩, ?_,
      hside (convex_halfSpace_im_gt 0), hside (convex_halfSpace_im_lt 0), ?_,
      fun y hy => ⟨hcl ?_ hy, hcl ?_ hy⟩, fun hb => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hεB z hz).2.1.1
    · rw [← image_union, ← inter_union_distrib_left]
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hzγ⟩
        exact ⟨z, ⟨hz, (lt_or_gt_of_ne fun e => hzγ ((hreal hz).2 e)).symm⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun hzγ =>
          hz'.elim (fun h => h.ne' ((hreal hz).1 hzγ)) fun h => h.ne ((hreal hz).1 hzγ)⟩
    · rw [Complex.closure_setOfPred_lt_im]
      exact fun z hz => hz.ge
    · rw [Complex.closure_setOfPred_im_lt]
      exact fun z hz => hz.le
    · exact absurd hb (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hi ht))
  · -- on the boundary the arc is open, and the interior is connected near each point
    obtain ⟨O', hO', htO', hO'γ⟩ := mem_nhdsWithin.1 (h.image_mem_nhdsWithin_boundary ht hb)
    obtain ⟨N, hN, htN, hNO, hNc⟩ := Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior
      (n := 2) (γ t) (inter_mem hO (hO'.mem_nhds htO'))
    have hcl : N ⊆ closure (N ∩ (𝓡∂ 2).interior M) := fun y hy =>
      hN.inter_closure ⟨hy, (𝓡∂ 2).dense_interior y⟩
    refine ⟨N, _, _, hN, htN, hNO.trans inter_subset_left, hNc, hNc, ?_,
      fun y hy => ⟨hcl hy.1, hcl hy.1⟩, fun _ => rfl⟩
    rw [union_self]
    ext y
    refine and_congr_right fun hy => ⟨fun hyγ => ?_, fun hyi hyγ => ?_⟩
    · by_contra hi
      exact hyγ (hO'γ ⟨(hNO hy).2, (𝓡∂ 2).compl_interior.subset hi⟩)
    · obtain ⟨s, hs, rfl⟩ := hyγ
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hyi (hb hs)

end Published2.Links.EmbeddedGraph
