/-
The product of the end coordinates along the tautological map of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.PunctureProduct
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Entries

/-!
# The product at the puncture for twisted curves

Along the tautological map of a twisted curve the product of the end coordinates of the points
inside a small circle about the puncture is holomorphic on the open strip, as the structures are
split and nothing is twisted near the puncture, and has no zeros there.

## Main results

* `BorderedFloer.Isotopy.IsCurveMap.exists_finite_nodup`: the tuples are of distinct points.
* `BorderedFloer.Isotopy.IsCurveMap.differentiableOn_punctureProd`: holomorphy along curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis BorderedRiemannSurface CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Near the puncture nothing is twisted. -/
theorem Twist.apply_of_mem_endChart {H : AnalyticBorderedDiagram Z} (T : Twist H) (z : ℂ)
    {a : H.Surface} (ha : a ∈ H.endChart.source) : T z a = a :=
  T.toFun_of_notMem z a (disjoint_right.1 T.disjoint_support ha)

variable {H : TwistedDiagram Z} {ε : ℝ}

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {M : ℕ}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- Off finitely many points of the open strip the tuples of a curve are of distinct points. -/
theorem IsCurveMap.exists_finite_nodup (hw : IsCurveMap H J x y ρs M w) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → z ∉ B →
      (SymmetricProductSpace.points (atPoint H.1 w z)).Nodup := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, B, hB, hfib⟩ := hw
  refine ⟨(fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) '' B, hB.image _, fun z hz hzB => ?_⟩
  obtain ⟨s, hs, hsw⟩ := hfib (z.re, z.im) (fun h' => hzB ⟨_, h', Complex.re_add_im z⟩) hz
  show (SymmetricProductSpace.points (stripForm w (z.re, z.im))).Nodup
  rw [hsw]
  refine (Finset.nodup _).map_on fun a ha b hb hab => ?_
  obtain ⟨ha1, ha2⟩ := (hs a).1 ha
  obtain ⟨hb1, hb2⟩ := (hs b).1 hb
  have hE : ∀ r, r ∉ Pm ∪ Pp → v r = z.re + z.im * Complex.I → r ∈ (Pm ∪ Pp ∪ E)ᶜ :=
    fun r hr hvr hmem => hmem.elim hr fun hmem => by
      have h1 := (isSimpleCurve_of_isCurve h).re_east hmem
      rw [hvr, Complex.re_add_im] at h1
      exact hz.2.ne h1
  exact h.embedded (hE a ha1 ha2) (hE b hb1 hb2) (Prod.ext hab (ha2.trans hb2.symm))

/-- Over the open strip and over the β-edge a curve does not meet the puncture. -/
theorem IsCurveMap.puncture_notMem (hw : IsCurveMap H J x y ρs M w) {z : ℂ}
    (hz : z.re ∈ Ico (0 : ℝ) 1) :
    H.puncture ∉ SymmetricProductSpace.points (atPoint H.1 w z) := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  show H.puncture ∉ SymmetricProductSpace.points (stripForm w (z.re, z.im))
  rw [hT.unique hw', hpts (z.re, z.im) (Ico_subset_Icc_self hz)]
  rintro ⟨q, -, hv, hu⟩
  have h1 := (isSimpleCurve_of_isCurve h).re_east ((h.eq_puncture_iff q).1 hu)
  rw [hv, Complex.re_add_im] at h1
  exact hz.2.ne h1

/-- **Holomorphy along curves.**  Where the structures are split over the disc, the product is
holomorphic along the tautological map of a curve over the open strip. -/
theorem IsCurveMap.differentiableOn_punctureProd (hw : IsCurveMap H J x y ρs M w)
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hε : ε < 1)
    (hεV : endDisc H.1 ε ⊆ V) {U : Set ℂ} (hU : IsOpen U)
    (hUs : U ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1})
    (hUnear : ∀ z ∈ U, atPoint H.1 w z ∈ nearPuncture H.1 ε) :
    DifferentiableOn ℂ (fun z => punctureProd H.1 ε (atPoint H.1 w z)) U := by
  obtain ⟨B, hB, hnd⟩ := hw.exists_finite_nodup
  set G := fun z => punctureProd H.1 ε (atPoint H.1 w z)
  have hGc : ContinuousOn G U := (continuousOn_punctureProd hε).comp
    ((continuousOn_atPoint w).mono fun z hz => Ioo_subset_Icc_self (hUs hz)) hUnear
  have hgood : ∀ z ∈ U, z ∉ B → DifferentiableAt ℂ G z := fun z hz hzB => by
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 (hU.sdiff hB.isClosed) z ⟨hz, hzB⟩
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (atPoint H.1 w z)
    obtain ⟨T, hT, -, hmk⟩ := SymmetricProductSpace.exists_continuousOn_ordering (convex_ball z ρ)
      ((continuousOn_atPoint w).mono fun a ha => Ioo_subset_Icc_self (hUs (hρU ha).1))
      (fun a ha => hnd a (hUs (hρU ha).1) (hρU ha).2) (mem_ball_self hρ) hq
    have hcurve := fun i => hw.isSurfaceCurveOn_entry hJ isOpen_ball
      (fun a ha => hUs (hρU ha).1) hT hmk (fun a ha => SymmetricProductSpace.nodup_points_mk.1
        ((hmk a ha).symm ▸ hnd a (hUs (hρU ha).1) (hρU ha).2)) i
    have heq : G =ᶠ[𝓝 z] fun a => ∏ i, endValue H.1 ε (T a i) :=
      eventually_of_mem (ball_mem_nhds z hρ) fun a ha => by
        show punctureProd H.1 ε (atPoint H.1 w a) = _
        rw [← hmk a ha, punctureProd_mk]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq)
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    have hTi : ContinuousAt (fun a => T a i) z :=
      ((continuous_apply i).comp_continuousOn hT).continuousAt (ball_mem_nhds z hρ)
    have hTz := hUnear z hz (T z i) (by
      rw [← hmk z (mem_ball_self hρ)]
      exact SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩)
    obtain ⟨hin, hout⟩ := isOpen_inside_union_outside (H := H.1) hε
    rcases hTz with hTz | hTz
    swap
    · exact (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
        ((hTi.eventually_mem (hout.mem_nhds hTz)).mono fun a ha => if_neg ha)
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      ((hTi.eventually_mem (hin.mem_nhds hTz)).mono fun a ha =>
        (endValue_eq_of_mem_inside hε ha).2)
    -- in the chart at the puncture nothing is twisted, and the entry solves the Cauchy–Riemann
    -- equation
    set U₁ := fun a => T a i
    set a₀ := U₁ z
    have hsrc : a₀ ∈ H.endChart.source := (endValue_eq_of_mem_inside hε hTz).1
    have hev : (fun a => H.twist a (T a i)) =ᶠ[𝓝 z] U₁ :=
      (hTi.eventually_mem (H.endChart.open_source.mem_nhds hsrc)).mono fun a ha =>
        H.twist.apply_of_mem_endChart a ha
    have hcd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H.endChart a₀ :=
      H.endChart_spec.2.2.2.1.mdifferentiableAt (H.endChart.open_source.mem_nhds hsrc)
    have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₁ z :=
      ((((hcurve i).smooth z (mem_ball_self hρ)).contMDiffAt
        (ball_mem_nhds z hρ)).congr_of_eventuallyEq hev.symm).mdifferentiableAt (by simp)
    have hCd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart a₀ :=
      (((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_source
        H.endChart_spec.2.2.2.1) a₀ hsrc).contMDiffAt
        (H.endChart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart a₀
    set dU : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₁ z
    have hfd : fderiv ℝ (fun a => H.endChart (U₁ a)) z = D.comp dU := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp z hCd hUd
    have hI : ∀ e : ℂ, D (Complex.I * e) = Complex.I * D e := fun e =>
      HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hcd e
    have hJI : dU Complex.I = Complex.I * dU 1 := by
      have heq := (hcurve i).equation z (mem_ball_self hρ)
      rw [hev.mfderiv_eq, hev.eq_of_nhds] at heq
      exact heq.trans <| (hJ.2 z.re (Ioo_subset_Icc_self (hUs hz))).2 a₀
        (hεV (image_mono ball_subset_closedBall hTz)) (dU 1)
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨mdifferentiableAt_iff_differentiableAt.1 (hCd.comp z hUd), ?_⟩
    rw [hfd]
    show D (dU Complex.I) = Complex.I • D (dU 1)
    rw [hJI, hI, smul_eq_mul]
  intro z hz
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1
    (hU.sdiff (hB.subset (sdiff_subset (t := {z}))).isClosed) z ⟨hz, fun h' => h'.2 rfl⟩
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (hGc.continuousAt (hU.mem_nhds hz))).differentiableAt.differentiableWithinAt
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hρ), self_mem_nhdsWithin] with a ha hne
  exact hgood a (hρU ha).1 fun hB' => (hρU ha).2 ⟨hB', hne⟩

end BorderedFloer.Isotopy
