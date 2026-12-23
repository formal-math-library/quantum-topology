/-
The thickened neighbourhood of a banded graph near its coloured points.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Tips
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Flat
import Canon.Lemmas.FurtherNotions.TransverseEnds.ConvexCharts
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# The thickened neighbourhood of a banded graph near its coloured points

Near the coloured points of a banded graph its thickened neighbourhood is a half space in suitable
coordinates.  So it can be pushed inwards there, and rectangles which are straight in the strips
near their ends meet its boundary transversally.

## Main results

* `FurtherTheory.ColouredRelExists.isConvexChart_prod`: the half space.
* `FurtherTheory.ColouredRelExists.isPushable_pointRegion`: the region can be pushed inwards near
  the framed points.
* `FurtherTheory.ColouredRelExists.isTransverseToBoundary_of_depth`: rectangles whose depth in a
  strip is an affine function of the lengthwise variable near each end are transverse to the
  boundary.
-/

open scoped Manifold ContDiff Topology
open Set Skein FurtherNotions.TransverseEnds

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A thickened region of a surface is a half space where the region is a half plane. -/
theorem isConvexChart_prod {P : Set F} {E : OpenPartialHomeomorph F ℂ}
    (hE : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source)
    (hE' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target)
    (hP : ∀ z ∈ E.target, E.symm z ∈ P ↔ z.re ≤ 0) :
    IsConvexChart ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1)
      (E.prod (OpenPartialHomeomorph.ofSet (Ioo (-1 : ℝ) 1) isOpen_Ioo)) {z | z.1.re ≤ 0} := by
  refine ⟨?_, ?_, ?_, ⟨(-1, 0), ?_⟩, ?_⟩
  · exact (hE.comp contMDiff_fst.contMDiffOn fun x hx => hx.1).prodMk_space
      contMDiff_snd.contMDiffOn
  · exact (hE'.comp contDiff_fst.contMDiff.contMDiffOn fun x hx => hx.1).prodMk
      contDiff_snd.contMDiff.contMDiffOn
  · exact (convex_halfSpace_re_le 0).linear_preimage (LinearMap.fst ℝ ℂ ℝ)
  · refine mem_interior.2 ⟨{z | z.1.re < 0}, fun z (hz : z.1.re < 0) => hz.le, ?_, by simp⟩
    exact isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const
  · rintro ⟨x, s⟩ ⟨hx, hs⟩
    have h1 := hP _ (E.map_source hx)
    rw [E.left_inv hx] at h1
    exact ⟨fun h2 => ⟨h1.2 h2, Ioo_subset_Icc_self hs⟩, fun h2 => h1.1 h2.1⟩

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} (G : StripGraph F nV nE)

/-- **The thickened neighbourhood of a graph can be pushed inwards** near the framed points. -/
theorem isPushable_pointRegion {colour : Fin nE → ℕ} {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}
    (hξ : G.IsPointCable colour ξ) :
    IsPushable ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      (⋃ i, ξ i '' Icc (-1 : ℝ) 1) := by
  have hend : ∀ i, ∃ e ∈ G.pointEnds, ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, g t ∈ Ioo (-1 : ℝ) 1 ∧ ξ i t = (endStrip G e.1 e.2 (0, g t), 0) := by
    intro i
    obtain ⟨φ, hφ⟩ := hξ
    obtain ⟨σ, hσ, h⟩ := hφ i
    refine ⟨_, (φ i).1.2, fun t => cableStrand _ (φ i).2 (σ * t), ?_, fun t ht => ⟨?_, ?_⟩⟩
    · unfold cableStrand
      fun_prop
    · refine ColouredRelUnique.cableStrand_mem_Ioo _ ?_
      have := abs_le.2 ht
      rcases hσ with rfl | rfl <;> simpa using this
    · rw [endStrip, endCoord_zero]
      exact h t ht
  refine isPushable_of_convexChart (V := ℂ × ℝ) (isCompact_iUnion fun i => ?_) ?_ ?_
  · obtain ⟨e, he, g, hg, h⟩ := hend i
    refine isCompact_Icc.image_of_continuousOn (ContinuousOn.congr ?_ fun t ht => (h t ht).2)
    exact ((contMDiffOn_endStrip G e.1 e.2).continuousOn.comp
      (continuous_const.prodMk hg).continuousOn fun t ht => ⟨⟨le_rfl, zero_le_one⟩,
        Ioo_subset_Icc_self (h t ht).1⟩).prodMk continuousOn_const
  · rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩
    obtain ⟨e, he, g, hg, h⟩ := hend i
    rw [(h t ht).2]
    exact ⟨Or.inr (mem_iUnion.2 ⟨e.1, _, endCoord_mem e.2 ⟨⟨le_rfl, zero_le_one⟩,
      Ioo_subset_Icc_self (h t ht).1⟩, rfl⟩), by norm_num, by norm_num⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩
    obtain ⟨e, he, g, hg, h⟩ := hend i
    obtain ⟨E, hE, hE', hE0, hEp, hEside⟩ := exists_pointChart G he (h t ht).1
    refine ⟨_, _, isConvexChart_prod hE hE' fun z hz => (hEside z hz).1, ?_⟩
    rw [(h t ht).2]
    exact ⟨hEp ▸ E.map_target hE0, by norm_num, by norm_num⟩

/-- **Straight bands are transverse to the boundary.**  Let the rectangles near each end run in the
strip of a univalent end, at a depth which is an affine function of the lengthwise variable.  Then
they are transverse to the boundary of the thickened neighbourhood of the graph. -/
theorem isTransverseToBoundary_of_depth {m : ℕ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect)
    (h : ∀ j, ∀ q ∈ bandRect, q.1 = 0 ∨ q.1 = 1 → (a j q).2 ∈ Ioo (-1 : ℝ) 1 ∧
      ∃ e ∈ G.pointEnds, ∃ (μ ν : ℝ) (g : ℝ × ℝ → ℝ), ν ≠ 0 ∧ μ + ν * q.1 = 0 ∧
        g q ∈ Ioo (-1 : ℝ) 1 ∧ ∀ᶠ q' in 𝓝[bandRect] q, (μ + ν * q'.1, g q') ∈ bandRect ∧
          (a j q').1 = endStrip G e.1 e.2 (μ + ν * q'.1, g q')) :
    IsTransverseToBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) a := by
  refine .of_pos fun j q hq hq1 => ?_
  obtain ⟨hr, e, he, μ, ν, g, hν, hq0, hg, hev⟩ := h j q hq hq1
  obtain ⟨E, hE, hE', hE0, hEp, hEside⟩ := exists_pointChart G he hg
  have hφ := isConvexChart_prod hE hE' fun z hz => (hEside z hz).1
  have haq : (a j q).1 = endStrip G e.1 e.2 (0, g q) := by
    rw [(hev.self_of_nhdsWithin hq).2, hq0]
  have hsrc : (a j q).1 ∈ E.source := by
    rw [haq, ← hEp]
    exact E.map_target hE0
  have hnear := (E.prod (OpenPartialHomeomorph.ofSet (Ioo (-1 : ℝ) 1)
    isOpen_Ioo)).open_source.mem_nhds (show a j q ∈ _ from ⟨hsrc, hr⟩)
  -- the depth below the end
  obtain ⟨f, hf⟩ : ∃ f : F × ℝ → ℝ, ∀ x, f x = -(E x.1).re := ⟨_, fun _ => rfl⟩
  have hfd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f (a j q) := by
    rw [funext hf]
    exact ((Complex.reCLM.contMDiff.neg.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)).comp _
      (((hE _ hsrc).contMDiffAt (E.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp) |>.comp _
        mdifferentiableAt_fst)
  have hfa : ∀ᶠ q' in 𝓝[bandRect] q, f (a j q') = μ + ν * q'.1 := by
    filter_upwards [hev, (ha j q hq).continuousWithinAt.eventually hnear] with q' h1 h2
    have h3 : (E (a j q').1).re ≤ 0 := by
      refine (hEside _ (E.map_source h2.1)).1.1 ?_
      rw [E.left_inv h2.1, h1.2]
      exact Or.inr (mem_iUnion.2 ⟨e.1, _, endCoord_mem e.2 h1.1, rfl⟩)
    obtain ⟨h4, h5⟩ := (hEside _ (E.map_source h2.1)).2 h3
    rw [E.left_inv h2.1] at h5
    have h6 := congrArg (endCoord e.2) (endStrip_injective G h1.1 h4 (h1.2.symm.trans h5)).2
    rw [endCoord_endCoord, endCoord_endCoord] at h6
    rw [hf]
    exact (congrArg Prod.fst h6).symm
  refine ⟨Unit, inferInstance, fun _ => f, fun _ => hfd, fun _ q' hq' hne => ?_, ?_⟩
  · let T : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f (a j q)
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect q
    have h1 : HasFDerivWithinAt (fun p => f (a j p)) (T.comp D) bandRect q :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hfd.hasMFDerivAt.comp_hasMFDerivWithinAt q
        ((ha j q hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
    have h2 : HasFDerivWithinAt (fun p => f (a j p)) (ν • ContinuousLinearMap.fst ℝ ℝ ℝ)
        bandRect q :=
      ((hasFDerivAt_fst.const_mul ν).const_add μ).hasFDerivWithinAt.congr_of_eventuallyEq hfa
        (hfa.self_of_nhdsWithin hq)
    have h3 : T (D (q' - q)) = ν * (q'.1 - q.1) :=
      DFunLike.congr_fun ((uniqueDiffOn_bandRect q hq).eq h1 h2) (q' - q)
    have hmin : IsLocalMinOn (fun p => f (a j p)) bandRect q := by
      filter_upwards [hfa, hev] with p hp hp'
      rw [hfa.self_of_nhdsWithin hq, hq0, hp]
      exact hp'.1.1.1
    exact lt_of_le_of_ne (hmin.hasFDerivWithinAt_nonneg h1
      (sub_mem_posTangentConeAt_of_segment_subset
        (((convex_Icc 0 1).prod (convex_Icc (-1) 1)).segment_subset hq hq')))
      (h3.trans_ne (mul_ne_zero hν (sub_ne_zero.2 hne))).symm
  · filter_upwards [hnear] with x hx hfx hxb
    rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty,
      union_empty] at hxb
    have h1 : (E x.1).re = 0 := frontier_le_subset_eq
      (Complex.continuous_re.comp continuous_fst) continuous_const ((hφ.isImage.frontier hx).2 hxb)
    refine (hfx ()).ne' ?_
    rw [hfa.self_of_nhdsWithin hq, hq0, hf, h1, neg_zero]

end FurtherTheory.ColouredRelExists
