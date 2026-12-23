/-
Smooth curves and fields along them in a thickened surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.OrientedChart
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth fields along curves in a thickened surface

A smooth curve on the unit interval in a manifold without boundary continues to the line. Along
a smooth curve in the product of an oriented surface with the line, two independent smooth fields
are the first vectors of right-handed bases whose last vectors form a smooth field. This field can
be prescribed near the ends of the unit interval, and it is periodic if the curve and the two given
fields are.

## Main definitions

* `Published2.Links.SkeinCategory.IsSmoothField`: smooth fields along a curve.
* `Published2.Links.SkeinCategory.spread`: a tangent vector at one point read as one at another
  point by means of a chart.

## Main results

* `Published2.Links.SkeinCategory.exists_contMDiff_eqOn_Icc`: smooth curves continue to the line.
* `Published2.Links.SkeinCategory.exists_normal_field`,
  `Published2.Links.SkeinCategory.exists_periodic_normal_field`: normals along curves.
-/

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.SkeinCategory

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

/-- Vectors along a smooth curve, in convex sets, exist when they exist locally. -/
theorem exists_field_of_local {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {t : ℝ → Set E}
    (ht : ∀ s, Convex ℝ (t s))
    (hloc : ∀ s₀, ∃ U ∈ 𝓝 s₀, ∃ w : ℝ → E,
      ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s => (⟨γ s, w s⟩ : TangentBundle I N)) U ∧
        ∀ s ∈ U, w s ∈ t s) :
    ∃ w : ℝ → E, ContMDiff 𝓘(ℝ) I.tangent ∞ (fun s => (⟨γ s, w s⟩ : TangentBundle I N)) ∧
      ∀ s, w s ∈ t s := by
  choose U hU w hw hwt using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ) isClosed_univ
    (fun s₀ => interior (U s₀)) (fun _ => isOpen_interior) fun s _ =>
      mem_iUnion.2 ⟨s, mem_interior_iff_mem_nhds.2 (hU s)⟩
  refine ⟨fun s => ∑ᶠ i, ρ i s • w i s, fun s₀ => ?_, fun s =>
    ρ.finsum_smul_mem_convex (mem_univ s) (fun i hi => hwt i s (interior_subset
      (hρ i (subset_tsupport _ hi)))) (ht s)⟩
  refine contMDiffAt_totalSpace.2 ⟨hγ s₀, ?_⟩
  set e := trivializationAt E (TangentSpace I) (γ s₀)
  have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞
      (fun s => ∑ᶠ i, ρ i s • (e (⟨γ s, w i s⟩ : TangentBundle I N)).2) s₀ := by
    refine ρ.contMDiffAt_finsum (n := ⊤) fun i hi => ?_
    have h2 : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s => (⟨γ s, w i s⟩ : TangentBundle I N)) s₀ :=
      (hw i).contMDiffAt (mem_interior_iff_mem_nhds.1 (hρ i hi))
    exact (contMDiffAt_totalSpace.1 h2).2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (γ s₀)))] with s hs
  let L : E →L[ℝ] E := e.continuousLinearMapAt ℝ (γ s)
  have key : ∀ v : E, (e (⟨γ s, v⟩ : TangentBundle I N)).2 = L v := fun v =>
    (congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hs) v).symm
  simp only [key]
  refine (map_finsum L ?_).trans (finsum_congr fun i => L.map_smul _ _)
  exact (ρ.locallyFinite.point_finite s).subset fun i hi h => hi (by simp [h])

/-- A smooth map of the line that fixes the unit interval and stays near it. -/
theorem exists_clamp {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s ∈ Icc (0 : ℝ) 1, χ s = s) ∧
      ∀ s, χ s ∈ Ioo (-δ) (1 + δ) := by
  classical
  obtain ⟨χ, hχ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ)
    (t := fun s : ℝ => if s ∈ Icc (0 : ℝ) 1 then {s} else Ioo (-δ) (1 + δ))
    (fun s => by split_ifs; exacts [convex_singleton _, convex_Ioo _ _]) fun s₀ => by
      by_cases hs : s₀ ∈ Ioo (-δ) (1 + δ)
      · exact ⟨_, isOpen_Ioo.mem_nhds hs, id, contMDiffOn_id, fun s hs => by
          split_ifs
          exacts [rfl, hs]⟩
      · refine ⟨(Icc 0 1)ᶜ, isClosed_Icc.isOpen_compl.mem_nhds fun h => hs ⟨by linarith [h.1],
          by linarith [h.2]⟩, fun _ => 0, contMDiffOn_const, fun s hs => ?_⟩
        rw [if_neg hs]
        exact ⟨by linarith, by linarith⟩
  refine ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, fun s hs => ?_, fun s => ?_⟩
  · have h := hχ s
    rwa [if_pos hs] at h
  · have h := hχ s
    split_ifs at h with hs
    · rw [show χ s = s from h]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact h

variable [CompleteSpace E] [I.Boundaryless]

/-- A smooth curve on the unit interval continues across one of its ends. -/
theorem exists_contMDiffOn_near_end {f : ℝ → N} (hf : ContMDiffOn 𝓘(ℝ) I ∞ f (Icc 0 1)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) : ∃ δ > 0, ∃ g : ℝ → N,
      ContMDiffOn 𝓘(ℝ) I ∞ g (Ioo (s₀ - δ) (s₀ + δ)) ∧
        ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), s ∈ Icc (0 : ℝ) 1 → g s = f s := by
  set φ := extChartAt I (f s₀)
  obtain ⟨ε, hε, hsrc⟩ := Metric.mem_nhdsWithin_iff.1
    ((hf.continuousOn s₀ hs₀).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) (f s₀)))
  have hsrc' : ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| < ε → f s ∈ φ.source := fun s hs h => hsrc ⟨h, hs⟩
  have hab : max 0 (s₀ - ε / 2) < min 1 (s₀ + ε / 2) :=
    max_lt (lt_min one_pos (by linarith [hs₀.1])) (lt_min (by linarith [hs₀.2]) (by linarith))
  have hsub : ∀ s ∈ Icc (max 0 (s₀ - ε / 2)) (min 1 (s₀ + ε / 2)),
      s ∈ Icc (0 : ℝ) 1 ∧ f s ∈ φ.source := fun s hs => by
    have h1 := max_le_iff.1 hs.1
    have h2 := le_min_iff.1 hs.2
    exact ⟨⟨h1.1, h2.1⟩, hsrc' s ⟨h1.1, h2.1⟩ (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  obtain ⟨u, hu, huf⟩ := Canon.exists_contDiff_eqOn_Icc (u := fun s => φ (f s)) hab
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := ∞)).comp
      (hf.mono fun s hs => (hsub s hs).1) fun s hs => by
        simpa [φ] using (hsub s hs).2))
  have h0 : u s₀ = φ (f s₀) := huf ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
  obtain ⟨δ, hδ, htgt⟩ := Metric.mem_nhds_iff.1 (hu.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_target (I := I) (f s₀)).mem_nhds
      (h0 ▸ φ.map_source (mem_extChartAt_source (f s₀)))))
  refine ⟨min δ (ε / 2), by positivity, fun s => φ.symm (u s),
    (contMDiffOn_extChartAt_symm (f s₀)).comp hu.contMDiff.contMDiffOn fun s hs => htgt ?_,
    fun s hs hI => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left δ (ε / 2)]
  · have hs' : s ∈ Icc (max 0 (s₀ - ε / 2)) (min 1 (s₀ + ε / 2)) :=
      ⟨max_le hI.1 (by linarith [hs.1, min_le_right δ (ε / 2)]),
        le_min hI.2 (by linarith [hs.2, min_le_right δ (ε / 2)])⟩
    exact (congrArg φ.symm (huf hs')).trans (φ.left_inv (hsub s hs').2)

/-- **A smooth curve on the unit interval continues to the line.** -/
theorem exists_contMDiff_eqOn_Icc {f : ℝ → N} (hf : ContMDiffOn 𝓘(ℝ) I ∞ f (Icc 0 1)) :
    ∃ g : ℝ → N, ContMDiff 𝓘(ℝ) I ∞ g ∧ EqOn g f (Icc 0 1) := by
  obtain ⟨δ₀, hδ₀, g₀, hg₀, he₀⟩ := exists_contMDiffOn_near_end hf (left_mem_Icc.2 zero_le_one)
  obtain ⟨δ₁, hδ₁, g₁, hg₁, he₁⟩ := exists_contMDiffOn_near_end hf (right_mem_Icc.2 zero_le_one)
  obtain ⟨δ, hδ, h0, h1, h2⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ 1 :=
    ⟨min (min δ₀ δ₁) 1, by positivity, by simp, by simp, by simp⟩
  obtain ⟨χ, hχ, hχI, hχm⟩ := exists_clamp hδ
  set F : ℝ → N := fun s => if s < 0 then g₀ s else if s ≤ 1 then f s else g₁ s with hF
  have hFs : ContMDiffOn 𝓘(ℝ) I ∞ F (Ioo (-δ) (1 + δ)) := by
    intro s hs
    refine ContMDiffAt.contMDiffWithinAt ?_
    have near : ∀ (g : ℝ → N) (c η : ℝ), ContMDiffOn 𝓘(ℝ) I ∞ g (Ioo (c - η) (c + η)) →
        s ∈ Ioo (c - δ) (c + δ) → δ ≤ η → (∀ x ∈ Ioo (c - δ) (c + δ), F x = g x) →
        ContMDiffAt 𝓘(ℝ) I ∞ F s := fun g c η hg hs hη he =>
      (hg.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], by linarith [hs.2]⟩))
        |>.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hs) he)
    by_cases h : s ≤ 0
    · refine near g₀ 0 δ₀ hg₀ ⟨by linarith [hs.1], by linarith⟩ h0 fun x hx => ?_
      by_cases hx0 : x < 0
      · simp only [hF, hx0, if_true]
      · have hx1 : x ≤ 1 := by linarith [hx.2]
        simp only [hF, hx0, hx1, if_true, if_false]
        exact (he₀ x ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨not_lt.1 hx0, hx1⟩).symm
    by_cases h' : 1 ≤ s
    · refine near g₁ 1 δ₁ hg₁ ⟨by linarith, by linarith [hs.2]⟩ h1 fun x hx => ?_
      have hx0 : ¬ x < 0 := by linarith [hx.1]
      by_cases hx1 : x ≤ 1
      · simp only [hF, hx0, hx1, if_true, if_false]
        exact (he₁ x ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨not_lt.1 hx0, hx1⟩).symm
      · simp only [hF, hx0, hx1, if_false]
    · push Not at h h'
      refine (hf.contMDiffAt (Icc_mem_nhds h h')).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h h'] with x hx
      simp only [hF, not_lt.2 hx.1.le, hx.2.le, if_true, if_false]
  refine ⟨fun s => F (χ s), hFs.comp_contMDiff hχ.contMDiff hχm, fun s hs => ?_⟩
  simp only [hχI s hs, hF, not_lt.2 hs.1, hs.2, if_true, if_false]

end General

/-! ### Fields along curves in the thickened surface -/

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The model of the product of a surface with the line. -/
abbrev thickModel := ModelWithCorners.prod 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)

/-- A tangent vector of the product of a surface with the line as a triple. -/
abbrev triple := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The tangent vectors `w` along the curve `γ` depend smoothly on the parameter. -/
abbrev IsSmoothField (γ : ℝ → M × ℝ) (w : ℝ → (ℝ × ℝ) × ℝ) : Prop :=
  ContMDiff 𝓘(ℝ) thickModel.tangent ∞ fun s => (⟨γ s, w s⟩ : TangentBundle thickModel (M × ℝ))

/-- The tangent vector `v` at `z` read in the chart at `z₀`. -/
abbrev readAt (z₀ z : M × ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (trivializationAt ((ℝ × ℝ) × ℝ) (TangentSpace thickModel) z₀
    (⟨z, v⟩ : TangentBundle thickModel (M × ℝ))).2

/-- In a chart at another point the height of a tangent vector is the same. -/
theorem readAt_eq {z₀ z : M × ℝ} (hz : z.1 ∈ (chartAt (ℝ × ℝ) z₀.1).source) (v : (ℝ × ℝ) × ℝ) :
    readAt z₀ z v = (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) z.1 z₀.1 z.1 v.1, v.2) := by
  have h1 : HasFDerivAt (extChartAt 𝓘(ℝ, ℝ × ℝ) z₀.1 ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) z.1).symm)
      (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) z.1 z₀.1 z.1) (extChartAt 𝓘(ℝ, ℝ × ℝ) z.1 z.1) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℝ × ℝ)) (x := z.1) (y := z₀.1)
      (z := z.1) ⟨mem_extChartAt_source z.1, by rwa [extChartAt_source]⟩
    rwa [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
  have h2 := HasFDerivAt.prodMap (extChartAt thickModel z z) h1 (hasFDerivAt_id z.2)
  rw [readAt, TangentBundle.trivializationAt_apply]
  dsimp only
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact (congrArg (fun L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ => L v) h2.fderiv :)

/-- The tangent vector at `z` that reads `v` in the chart at `z₀`. -/
def spread (z₀ z : M × ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (trivializationAt ((ℝ × ℝ) × ℝ) (TangentSpace thickModel) z₀).symm z v

/-- Over one point of the surface a vector is spread unchanged. -/
theorem spread_eq {z₀ z : M × ℝ} (h : z.1 = z₀.1) (v : (ℝ × ℝ) × ℝ) : spread z₀ z v = v := by
  have hz : z.1 ∈ (chartAt (ℝ × ℝ) z₀.1).source := h ▸ mem_chart_source _ _
  have h1 := readAt_eq hz v
  rw [h, tangentCoordChange_self (mem_extChartAt_source _)] at h1
  have h2 := (trivializationAt ((ℝ × ℝ) × ℝ) (TangentSpace thickModel) z₀).symm_apply_apply_mk
    (b := z) ⟨hz, mem_univ _⟩ v
  exact (congrArg _ h1.symm).trans h2

/-- A vector spread along a curve is smooth. -/
theorem contMDiffOn_spread {γ : ℝ → M × ℝ} (hγ : ContMDiff 𝓘(ℝ) thickModel ∞ γ) (z₀ : M × ℝ)
    (v : (ℝ × ℝ) × ℝ) :
    ContMDiffOn 𝓘(ℝ) thickModel.tangent ∞
      (fun s => (⟨γ s, spread z₀ (γ s) v⟩ : TangentBundle thickModel (M × ℝ)))
      {s | (γ s).1 ∈ (chartAt (ℝ × ℝ) z₀.1).source} := by
  set e := trivializationAt ((ℝ × ℝ) × ℝ) (TangentSpace thickModel) z₀
  have hb : ∀ s ∈ {s | (γ s).1 ∈ (chartAt (ℝ × ℝ) z₀.1).source}, γ s ∈ e.baseSet :=
    fun s hs => ⟨hs, mem_univ _⟩
  have h1 : ContMDiff 𝓘(ℝ) thickModel.tangent ∞ fun s => (γ s, v) := hγ.prodMk contMDiff_const
  exact (e.contMDiffOn_symm.comp h1.contMDiffOn fun s hs => e.mem_target.2 (hb s hs)).congr
    fun s hs => e.mk_symm (hb s hs) v

variable [RibbonGraphB.IsOrientedAtlas M]

open RibbonGraphB (det3 level)

/-- Three vectors are right-handed in one chart exactly when they are in another. -/
theorem det3_readAt {z₀ z : M × ℝ} (hz : z.1 ∈ (chartAt (ℝ × ℝ) z₀.1).source) :
    ∃ d > 0, ∀ a b c : (ℝ × ℝ) × ℝ,
      det3 (triple (readAt z₀ z a)) (triple (readAt z₀ z b)) (triple (readAt z₀ z c)) =
        d * det3 (triple a) (triple b) (triple c) := by
  refine ⟨(tangentCoordChange 𝓘(ℝ, ℝ × ℝ) z.1 z₀.1 z.1).det, ?_, fun a b c => ?_⟩
  · have h := RibbonGraphB.det_fderiv_chartAt_symm_trans_pos (chart_mem_atlas (ℝ × ℝ) z₀.1) hz
    simpa [tangentCoordChange_def] using h
  · rw [readAt_eq hz, readAt_eq hz, readAt_eq hz]
    exact RibbonGraphB.det3_liftPlane _ (triple a) (triple b) (triple c)

omit [ChartedSpace (ℝ × ℝ) M] in
/-- Two independent vectors are the first ones of a right-handed basis. -/
theorem exists_det3_pos {a b : (ℝ × ℝ) × ℝ} (h : LinearIndependent ℝ ![a, b]) :
    ∃ c : (ℝ × ℝ) × ℝ, 0 < det3 (triple a) (triple b) (triple c) := by
  refine ⟨triple.symm (RibbonGraphB.cross3 (triple a) (triple b)), ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine RibbonGraphB.det3_cross3_pos (LinearIndependent.pair_iff.2 fun x y hxy =>
    LinearIndependent.pair_iff.1 h x y (triple.injective ?_))
  rw [map_add, map_smul, map_smul, hxy, map_zero]

/-- Along a curve a right-handed basis stays one when its last vector is spread. -/
theorem eventually_det3_spread_pos {γ : ℝ → M × ℝ} {u v : ℝ → (ℝ × ℝ) × ℝ}
    (hu : IsSmoothField γ u) (hv : IsSmoothField γ v)
    {s₀ : ℝ} {w : (ℝ × ℝ) × ℝ} (h : 0 < det3 (triple (u s₀)) (triple (v s₀)) (triple w)) :
    ∀ᶠ s in 𝓝 s₀, (γ s).1 ∈ (chartAt (ℝ × ℝ) (γ s₀).1).source ∧
      0 < det3 (triple (u s)) (triple (v s)) (triple (spread (γ s₀) (γ s) w)) := by
  set e := trivializationAt ((ℝ × ℝ) × ℝ) (TangentSpace thickModel) (γ s₀)
  have hγ : Continuous γ := (FiberBundle.continuous_proj _ _).comp hu.continuous
  have hsrc : ∀ᶠ s in 𝓝 s₀, (γ s).1 ∈ (chartAt (ℝ × ℝ) (γ s₀).1).source :=
    (continuous_fst.comp hγ).continuousAt.preimage_mem_nhds
      ((chartAt (ℝ × ℝ) (γ s₀).1).open_source.mem_nhds (mem_chart_source _ _))
  have hcoord : ∀ {x : ℝ → (ℝ × ℝ) × ℝ}, IsSmoothField γ x →
        ContinuousAt (fun s => triple (readAt (γ s₀) (γ s) (x s))) s₀ := fun hx =>
    triple.continuous.continuousAt.comp (contMDiffAt_totalSpace.1 (hx s₀)).2.continuousAt
  have hpos : ∀ᶠ s in 𝓝 s₀, 0 < det3 (triple (readAt (γ s₀) (γ s) (u s)))
      (triple (readAt (γ s₀) (γ s) (v s))) (triple w) := by
    have h1 := hcoord hu
    have h2 := hcoord hv
    have hc : ContinuousAt (fun s => det3 (triple (readAt (γ s₀) (γ s) (u s)))
      (triple (readAt (γ s₀) (γ s) (v s))) (triple w)) s₀ := by
      unfold det3
      fun_prop
    have hself : ∀ x : (ℝ × ℝ) × ℝ, readAt (γ s₀) (γ s₀) x = x := fun x => by
      rw [readAt_eq (mem_chart_source _ _),
        tangentCoordChange_self (mem_extChartAt_source _)]
    refine hc.eventually (lt_mem_nhds ?_)
    exact h.trans_eq (congrArg₂ (fun a b => det3 (triple a) (triple b) (triple w)) (hself (u s₀))
      (hself (v s₀))).symm
  filter_upwards [hsrc, hpos] with s hs h1
  refine ⟨hs, ?_⟩
  obtain ⟨d, hd, he⟩ := det3_readAt hs
  have h2 := he (u s) (v s) (spread (γ s₀) (γ s) w)
  have h3 : readAt (γ s₀) (γ s) (spread (γ s₀) (γ s) w) = w :=
    congrArg Prod.snd (e.apply_mk_symm (b := γ s) ⟨hs, mem_univ _⟩ w)
  rw [h3] at h2
  exact (mul_pos_iff_of_pos_left hd).1 (h2 ▸ h1)

/-- **Normals along a curve.** Two smooth fields `u` and `v` along a curve in the thickened surface
that are independent on a closed set are there the first vectors of right-handed bases whose last
vectors form a smooth field `w`. Near `0` and near `1` the field `w` is a given vector spread along
the curve. -/
theorem exists_normal_field {γ : ℝ → M × ℝ} {u v : ℝ → (ℝ × ℝ) × ℝ}
    (hu : IsSmoothField γ u) (hv : IsSmoothField γ v)
    {J : Set ℝ} (hJ : IsClosed J) (hi : ∀ s ∈ J, LinearIndependent ℝ ![u s, v s])
    (w₀ : Bool → (ℝ × ℝ) × ℝ)
    (hw₀ : ∀ e, 0 < det3 (triple (u (level e))) (triple (v (level e))) (triple (w₀ e))) :
    ∃ w : ℝ → (ℝ × ℝ) × ℝ,
      IsSmoothField γ w ∧
      (∀ s ∈ J, 0 < det3 (triple (u s)) (triple (v s)) (triple (w s))) ∧
      ∀ e, ∀ᶠ s in 𝓝 (level e),
        w s = spread (γ (level e)) (γ s) (w₀ e) := by
  have hγ : ContMDiff 𝓘(ℝ) thickModel ∞ γ := (contMDiff_proj _).comp hu
  choose δ hδ hδs using fun e => Metric.eventually_nhds_iff.1
    (eventually_det3_spread_pos hu hv (hw₀ e))
  obtain ⟨η, hη, hη1, hηδ⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ ∀ e, η ≤ δ e :=
    ⟨min (min (δ false) (δ true)) (1 / 2), by have := hδ false; have := hδ true; positivity,
      min_le_right _ _, fun e => by cases e <;> simp⟩
  have hsep : ∀ {e e' : Bool} {s : ℝ}, |s - level e| < η → |s - level e'| ≤ η / 2 → e' = e := by
    intro e e' s h h'
    rw [abs_lt] at h
    rw [abs_le] at h'
    cases e <;> cases e' <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h h' ⊢ <;>
      linarith [h.1, h.2, h'.1, h'.2]
  obtain ⟨w, hw, hwt⟩ := exists_field_of_local hγ
    (t := fun s => {w | (s ∈ J → 0 < det3 (triple (u s)) (triple (v s)) (triple w)) ∧
      ∀ e, |s - level e| ≤ η / 2 → w = spread (γ (level e)) (γ s) (w₀ e)})
    (fun s x hx y hy a b ha hb hab => ⟨fun hs => by
      rw [map_add, map_smul, map_smul, RibbonGraphB.det3_add_right, RibbonGraphB.det3_smul_right,
        RibbonGraphB.det3_smul_right]
      exact convex_Ioi (0 : ℝ) (hx.1 hs) (hy.1 hs) ha hb hab, fun e he => by
      rw [hx.2 e he, hy.2 e he, ← add_smul, hab, one_smul]⟩) fun s₀ => by
      by_cases hs : ∃ e, |s₀ - level e| ≤ η / 2
      · obtain ⟨e, he⟩ := hs
        refine ⟨Metric.ball (level e) η, Metric.isOpen_ball.mem_nhds (by
          rw [Metric.mem_ball, Real.dist_eq]; linarith), fun s => spread (γ (level e)) (γ s) (w₀ e),
          (contMDiffOn_spread hγ _ _).mono fun s hs => (hδs e (lt_of_lt_of_le hs (hηδ e))).1,
          fun s hs => ⟨fun _ => (hδs e (lt_of_lt_of_le hs (hηδ e))).2, fun e' he' => ?_⟩⟩
        rw [hsep hs he']
      push Not at hs
      have hU : ∀ᶠ s in 𝓝 s₀, ∀ e, η / 2 < |s - level e| := eventually_all.2 fun e =>
        (continuous_id.sub continuous_const).abs.continuousAt.eventually (lt_mem_nhds (hs e))
      by_cases hJs : s₀ ∈ J
      · obtain ⟨x, hx⟩ := exists_det3_pos (hi s₀ hJs)
        refine ⟨_, hU.and (eventually_det3_spread_pos hu hv hx), fun s => spread (γ s₀) (γ s) x,
          (contMDiffOn_spread hγ _ _).mono fun s hs => hs.2.1,
          fun s hs => ⟨fun _ => hs.2.2, fun e he => absurd he (not_le.2 (hs.1 e))⟩⟩
      · exact ⟨_, hU.and (hJ.isOpen_compl.mem_nhds hJs), u, hu.contMDiffOn,
          fun s hs => ⟨fun h => absurd h hs.2, fun e he => absurd he (not_le.2 (hs.1 e))⟩⟩
  refine ⟨w, hw, fun s hs => (hwt s).1 hs, fun e => ?_⟩
  filter_upwards [Metric.ball_mem_nhds (level e) (half_pos hη)] with s hs
  exact (hwt s).2 e (le_of_lt hs)

/-- **Normals along a closed curve.** -/
theorem exists_periodic_normal_field {γ : ℝ → M × ℝ} {u v : ℝ → (ℝ × ℝ) × ℝ}
    (hu : IsSmoothField γ u) (hv : IsSmoothField γ v)
    (hγp : Periodic γ 1) (hup : Periodic u 1) (hvp : Periodic v 1)
    (hi : ∀ s, LinearIndependent ℝ ![u s, v s]) :
    ∃ w : ℝ → (ℝ × ℝ) × ℝ,
      IsSmoothField γ w ∧
      Periodic w 1 ∧ ∀ s, 0 < det3 (triple (u s)) (triple (v s)) (triple (w s)) := by
  have hγ1 : γ 1 = γ 0 := by simpa using hγp 0
  have hu1 : u 1 = u 0 := by simpa using hup 0
  have hv1 : v 1 = v 0 := by simpa using hvp 0
  obtain ⟨x, hx⟩ := exists_det3_pos (hi 0)
  obtain ⟨w, hw, hpos, hend⟩ := exists_normal_field hu hv isClosed_univ (fun s _ => hi s)
    (fun _ => x) fun e => by
      cases e
      · simpa [level] using hx
      · simpa [level, hu1, hv1] using hx
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), w s = spread (γ 0) (γ s) x := hend false
  have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), w s = spread (γ 1) (γ s) x := hend true
  have hstep : ∀ᶠ s in 𝓝 (0 : ℝ), w (s + 1) = w s := by
    have h2 : Tendsto (fun s : ℝ => s + 1) (𝓝 0) (𝓝 1) := by
      simpa using (continuous_add_const (1 : ℝ)).tendsto 0
    filter_upwards [h0, h2.eventually h1] with s hs hs'
    rw [hs, hs', hγ1, hγp]
  refine ⟨fun s => w (Int.fract s), fun s₀ => ?_, fun s => by simp, fun s => ?_⟩
  · set n := ⌊s₀⌋
    have hn : (n : ℝ) ≤ s₀ ∧ s₀ < n + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have h2 : Tendsto (fun s : ℝ => s - n) (𝓝 n) (𝓝 0) := by
      simpa using (continuous_sub_right (n : ℝ)).tendsto n
    have h3 : ∀ᶠ s : ℝ in 𝓝 s₀, s < n → w (s - n + 1) = w (s - n) := by
      rcases hn.1.eq_or_lt with h | h
      · rw [← h]
        exact (h2.eventually hstep).mono fun s hs _ => hs
      · filter_upwards [lt_mem_nhds h] with s hs h'
        exact absurd h' hs.not_gt
    have h4 : ContMDiff 𝓘(ℝ) thickModel.tangent ∞
        fun s => (⟨γ (s - n), w (s - n)⟩ : TangentBundle thickModel (M × ℝ)) :=
      hw.comp (contDiff_id.sub contDiff_const).contMDiff
    refine (h4 s₀).congr_of_eventuallyEq ?_
    filter_upwards [h3, Ioo_mem_nhds (show (n : ℝ) - 1 < s₀ by linarith) hn.2] with s hs hs'
    have h5 : γ (s - n) = γ s := by simpa using hγp.sub_zsmul_eq n
    rw [h5]
    refine congrArg (fun v => (⟨γ s, v⟩ : TangentBundle thickModel (M × ℝ))) ?_
    rcases le_or_gt (n : ℝ) s with h | h
    · rw [Int.fract, Int.floor_eq_iff.2 ⟨h, hs'.2⟩]
    · have h6 : ⌊s⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; exact hs'.1.le,
        by push_cast; linarith⟩
      rw [← hs h, Int.fract, h6]
      push_cast
      congr 1
      ring
  · have h3 := hpos (Int.fract s) (mem_univ _)
    have h4 := hup.sub_zsmul_eq (x := s) ⌊s⌋
    have h5 := hvp.sub_zsmul_eq (x := s) ⌊s⌋
    rw [zsmul_one] at h4 h5
    rwa [Int.fract, h4, h5] at h3

omit [RibbonGraphB.IsOrientedAtlas M] in
/-- The velocity of a smooth curve is a smooth field along it. -/
theorem isSmoothField_velocity {γ : ℝ → M × ℝ} (hγ : ContMDiff 𝓘(ℝ) thickModel ∞ γ) :
    IsSmoothField γ fun s => mfderiv 𝓘(ℝ) thickModel γ s (1 : ℝ) := by
  have h1 : ContMDiff 𝓘(ℝ) (𝓘(ℝ)).tangent ∞ fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact (hγ.contMDiff_tangentMap (m := ∞) le_rfl).comp h1

omit [RibbonGraphB.IsOrientedAtlas M] in
/-- A field along a curve in the thickened surface is smooth exactly when its horizontal and its
vertical part are. -/
theorem isSmoothField_iff {γ : ℝ → M × ℝ} (hγ : ContMDiff 𝓘(ℝ) thickModel ∞ γ)
    {w : ℝ → (ℝ × ℝ) × ℝ} :
    IsSmoothField γ w ↔
      (ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun s =>
        (⟨(γ s).1, (w s).1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧ ContDiff ℝ ∞ fun s => (w s).2 := by
  constructor
  · intro h
    have h1 := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ) (n := ∞)).comp h
    refine ⟨contMDiff_fst.comp h1, contMDiff_iff_contDiff.1 ?_⟩
    exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp (contMDiff_snd.comp h1)
  · rintro ⟨h1, h2⟩
    have h3 : ContMDiff 𝓘(ℝ) (𝓘(ℝ)).tangent ∞ fun s =>
        (⟨(γ s).2, (w s).2⟩ : TangentBundle 𝓘(ℝ) ℝ) := fun s => by
      refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_snd.comp s (hγ s), ?_⟩
      refine h2.contMDiff.contMDiffAt.congr_of_eventuallyEq (.of_forall fun t => ?_)
      exact congrArg Prod.snd (trivializationAt_model_space_apply (I := 𝓘(ℝ)) _ _)
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ) (n := ∞)).comp (h1.prodMk h3)

end Surface

end Published2.Links.SkeinCategory

end
