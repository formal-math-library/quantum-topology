/-
Half-plane charts at the ends of bands which have been pushed along the boundary.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherTheorems.DiagramSkein.ChartDirection
import Canon.Lemmas.FurtherTheorems.DiagramSkein.HalfRectChart
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.MixedLemmas.Skein.ForwardFlow
import Canon.Lemmas.MixedLemmas.Skein.MarkedEnd

/-!
# Charts at the ends of pushed bands

The bands of a marked link end at marked points with a direction along the boundary, which a forward
flow keeps.  So the half-plane charts in which a pushed band runs straight into the surface all
reverse the orientation.

## Main results

* `MixedLemmas.Skein.IsEndCharts.exists_forall_isSmoothChart`: half-plane charts at the end of a
  rectangle which has been pushed along the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {φ : ℝ → F → F}

/-- The maps of a forward flow preserve the orientation. -/
theorem IsForwardFlow.preserves (hφ : IsForwardFlow o B φ) (t : ℝ) :
    o.Preserves o (hφ.diffeomorph t) :=
  o.preserves_of_diffeomorph_family hφ.diffeomorph hφ.1 (Diffeomorph.ext hφ.2.1) t

/-- **Half-plane charts at the end of a rectangle** which has been pushed along the boundary. -/
theorem IsEndCharts.exists_forall_isSmoothChart (hκ : IsEndCharts o B κ)
    (hφ : IsForwardFlow o B φ) {G : ℝ × ℝ → F × ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ G bandRect)
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => push φ (G q)) bandRect (0, 0)))
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, (G (0, t)).1 ∈ (𝓡∂ 2).boundary F)
    (hm : IsMarkedEnd B κ fun t => G (0, t)) (h0B : (G (0, 0)).1 ∈ B) {U : Set F}
    (hU : IsOpen U) (h0 : push φ (G (0, 0)) ∈ U) :
    ∃ ε > 0, ∀ d ∈ Ioc 0 ε, ∃ χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2),
      SurfaceDiagram.IsSmoothChart (𝓡∂ 2) χ ∧ χ.target = {z | ‖z.1‖ < 2} ∧ χ.source ⊆ U ∧
      (∀ z ∈ χ.target, (d * z.1 0, d * z.1 1) ∈ bandRect ∧
        χ.symm z = push φ (G (d * z.1 0, d * z.1 1))) ∧
      ∀ x ∈ χ.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) χ x := by
  have hpush : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (push φ) :=
    hφ.1.comp ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)
  obtain ⟨ε, hε, hχ⟩ := exists_forall_isSmoothChart_of_rect (hpush.comp_contMDiffOn hG) hi
    (fun t ht => (hφ.mem_boundary_iff _).2 (hb t ht)) hU h0
  -- the coordinate along the boundary increases near the marked point
  obtain ⟨i, hi0⟩ : ∃ i, (G (0, 0)).1 ∈ (κ i).source := by
    rw [← hκ.range_eq] at h0B
    obtain ⟨i, hi⟩ := h0B
    exact ⟨i, hi ▸ hκ.symm_mem _ _⟩
  have hGc : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => G (0, t)) (Icc (-1) 1) :=
    hG.comp (contDiff_prodMk_right 0).contMDiff.contMDiffOn fun t ht => ⟨by norm_num, ht⟩
  set u : ℝ → ℝ := fun t => (κ i (G (0, t)).1).1 1
  have h01 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨ρ, hρ, hρs⟩ :
      ∃ ρ > 0, ∀ t, |t| < ρ → t ∈ Ioo (-1 : ℝ) 1 ∧ (G (0, t)).1 ∈ (κ i).source := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-1 : ℝ) 1 ∧ (G (0, t)).1 ∈ (κ i).source :=
      Filter.Eventually.and (Ioo_mem_nhds (by norm_num) (by norm_num))
        ((continuous_fst.continuousAt.comp ((hGc.continuousOn 0 h01).continuousAt
          (Icc_mem_nhds (by norm_num) (by norm_num)))).eventually
            ((κ i).open_source.mem_nhds hi0))
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ρ, hρ, fun t ht => h2 (by rwa [Real.dist_eq, sub_zero])⟩
  have hlt : ∀ d > 0, d < ρ → u 0 < u d := fun d hd hdρ => by
    have h1 : ∀ t ∈ Icc 0 d, |t| < ρ := fun t ht => by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans_lt hdρ
    have h2 : ∀ t ∈ Icc 0 d, 0 < deriv u t := fun t ht => by
      obtain ⟨h3, h4⟩ := hρs t (h1 t ht)
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds h3.1 h3.2)]
      exact hm.deriv_pos i t (Ioo_subset_Icc_self h3) h4
    exact strictMonoOn_of_deriv_pos (convex_Icc 0 d) (fun t ht =>
      (differentiableAt_of_deriv_ne_zero (h2 t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht => h2 t (interior_subset ht)) ⟨le_rfl, hd.le⟩ ⟨hd.le, le_rfl⟩ hd
  refine ⟨min ε (ρ / 2), lt_min hε (half_pos hρ), fun d hd => ?_⟩
  obtain ⟨χ, hχs, hχt, hχU, hχg⟩ := hχ d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
  have hdρ : d < ρ := (hd.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  refine ⟨χ, hχs, hχt, hχU, hχg, ?_⟩
  -- the end chart carried along by the flow
  set T := Real.exp (G (0, 0)).2
  set κ' := (hφ.diffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph (κ i)
  have hκ' : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) κ' := (hκ.isSmoothChart i).comp_diffeomorph _
  have hκs : ∀ x, x ∈ κ'.source ↔ φ (-T) x ∈ (κ i).source := fun x => Iff.rfl
  have hκo : ∀ x ∈ κ'.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) κ' x :=
    fun x hx => (hκ.preservesAt i _ hx).comp (f := hφ.diffeomorph (-T)) (hφ.preserves (-T) x)
      (((hκ.isSmoothChart i).1.contMDiffAt ((κ i).open_source.mem_nhds hx)).mdifferentiableAt
        (by simp)) ((hφ.diffeomorph (-T)).contMDiff.mdifferentiableAt (by simp))
  have hz : ∀ w ∈ Icc (0 : ℝ) 1, halfPoint 0 w ∈ χ.target ∧
      φ (-T) (χ.symm (halfPoint 0 w)) = (G (0, d * w)).1 := fun w hw => by
    have h1 : halfPoint 0 w ∈ χ.target := hχt.superset (norm_halfPoint_lt zero_le_one
      (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩))
    refine ⟨h1, ?_⟩
    have h2 := hχg _ h1
    have h3 : d * (halfPoint 0 w).1 0 = 0 := by simp [halfPoint]
    rw [h3] at h2
    rw [h2.2]
    have h4 : (G (0, d * w)).2 = (G (0, 0)).2 := hm.snd_eq _ h2.1.2
    show φ (-T) (φ (Real.exp (G (0, d * w)).2) (G (0, d * w)).1) = _
    rw [h4]
    exact hφ.apply_neg_apply T _
  refine preservesAt_neg_of_lt hχs ?_ hκ' hκo zero_lt_one (fun w hw => ⟨(hz w hw).1, ?_⟩) ?_
  · rw [← χ.symm_image_target_eq_source, hχt]
    refine IsPreconnected.image ?_ _ (hχt ▸ χ.continuousOn_symm)
    refine (𝓡∂ 2).isClosedEmbedding.isInducing.isPreconnected_image.1 ?_
    have h1 : (𝓡∂ 2) '' {z | ‖z.1‖ < 2} = Metric.ball 0 2 ∩ range (𝓡∂ 2) := by
      rw [inter_comm, ← image_preimage_eq_range_inter]
      refine congrArg _ (Set.ext fun z => ?_)
      exact mem_ball_zero_iff.symm
    rw [h1]
    exact ((convex_ball 0 2).inter (𝓡∂ 2).convex_range).isPreconnected
  · rw [hκs, (hz w hw).2]
    refine (hρs _ ?_).2
    rw [abs_of_nonneg (mul_nonneg hd.1.le hw.1)]
    exact (mul_le_of_le_one_right hd.1.le hw.2).trans_lt hdρ
  · show (κ i (φ (-T) _)).1 1 < (κ i (φ (-T) _)).1 1
    rw [(hz 0 ⟨le_rfl, zero_le_one⟩).2, (hz 1 ⟨zero_le_one, le_rfl⟩).2, mul_zero, mul_one]
    exact hlt d hd.1 hdρ

end MixedLemmas.Skein
