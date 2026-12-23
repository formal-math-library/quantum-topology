/-
Charts at a marked boundary point: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.EdgeOrder
import Canon.Lemmas.QuantumTrace.BadArc.CornerArcLocal
import Canon.Lemmas.QuantumTrace.BadArc.CornerCusp
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArc

/-!
# Charts at a marked boundary point

The proofs work with a compact surface with marked points and take half-plane charts at a marked
point of the boundary.  Officially the marked points are taken out, and a chart at a boundary
puncture is defined away from the origin of the half-plane.  A chart of the first kind gives one of
the second kind.  We also compare two charts at one puncture: near the puncture every chart of the
second kind runs in a given chart of the first kind, and on the boundary it keeps the direction.

## Main definitions and results

* `Published2.Links.StatedTangle.puncturedChart`: the chart at the puncture.
* `Published2.Links.StatedTangle.exists_pos_forall_eq_puncturedChart`: the comparison of charts.
-/

noncomputable section

open Set Filter Canon Canon.Skein Skein Skein.HalfPlaneBoundary
open Published2.Links.MarkedSurface (puncturedOrientation preserves_val)
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {S : MarkedSurface} {p : S.carrier} {χ : EuclideanHalfSpace 2 → S.carrier}

/-- A corner chart sends the origin to its marked point. -/
theorem cornerChart_zero (h : IsCornerChart S p χ) : χ 0 = p := by
  rw [← h.origin]
  exact congrArg χ (Subtype.ext (by ext i; fin_cases i <;> simp [halfPlanePoint] <;> rfl))

/-- A corner chart meets its marked point only at the origin. -/
theorem mem_punctured (h : IsCornerChart S p χ) {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    χ x ∈ S.punctured := fun hm =>
  hx (h.chart.1.injective ((h.isolated x hm).trans (cornerChart_zero h).symm))

/-- The origin of the half-plane as a boundary point. -/
theorem bpt_zero : bpt 0 = 0 := Subtype.ext (by ext i; fin_cases i <;> simp [bpt] <;> rfl)

/-- The boundary points of the half-plane other than the origin. -/
theorem bpt_ne_zero {s : ℝ} (hs : s ≠ 0) : bpt s ≠ 0 :=
  PuncturedHalfPlane.ne_zero_of_val (.inr (by rwa [bpt_val_one]))

/-- Along the boundary one comes to the origin of the half-plane. -/
theorem tendsto_bpt : Tendsto bpt (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(Skein.BoundaryDirection.continuous_bpt.tendsto' 0 0 bpt_zero).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hs => bpt_ne_zero hs⟩

open Classical in
/-- A chart at a marked point of the boundary, as a chart of the surface without its marked points
at a boundary puncture.  The value at the origin plays no role. -/
def puncturedChart (h : IsCornerChart S p χ) (x : EuclideanHalfSpace 2) : S.punctured :=
  if hx : x = 0 then ⟨χ (bpt 1), mem_punctured h (bpt_ne_zero one_ne_zero)⟩
  else ⟨χ x, mem_punctured h hx⟩

/-- Away from the origin the two charts agree. -/
theorem coe_puncturedChart (h : IsCornerChart S p χ) {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    (puncturedChart h x : S.carrier) = χ x := by
  rw [puncturedChart, dif_neg hx]

/-- The chart at a puncture is injective away from the origin. -/
theorem injOn_puncturedChart (h : IsCornerChart S p χ) : InjOn (puncturedChart h) {0}ᶜ :=
  fun x hx y hy e => h.chart.1.injective (by
    rw [← coe_puncturedChart h hx, ← coe_puncturedChart h hy, e])

/-- The chart at a puncture is smooth away from the origin. -/
theorem contMDiffOn_puncturedChart (h : IsCornerChart S p χ) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (puncturedChart h) {0}ᶜ := fun x hx =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ((h.chart.2.1 x).contMDiffWithinAt.congr
    (fun _ hy => coe_puncturedChart h hy) (coe_puncturedChart h hx))

/-- The chart at a puncture sends exactly the boundary points to boundary points. -/
theorem puncturedChart_mem_boundary_iff (h : IsCornerChart S p χ) {x : EuclideanHalfSpace 2}
    (hx : x ≠ 0) : puncturedChart h x ∈ (𝓡∂ 2).boundary S.punctured ↔ x.1 0 = 0 := by
  have e : puncturedChart h x ∈ (𝓡∂ 2).boundary S.punctured ↔
      (puncturedChart h x : S.carrier) ∈ (𝓡∂ 2).boundary S.carrier :=
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
  rw [e, coe_puncturedChart h hx]
  exact h.chart.isBoundaryPoint_iff.trans (isBoundaryPoint_halfPlane x)

/-- The chart at a puncture preserves the orientation. -/
theorem preservesAt_puncturedChart (h : IsCornerChart S p χ) {x : EuclideanHalfSpace 2}
    (hx : x ≠ 0) :
    halfPlaneOrientation.PreservesAt (puncturedOrientation S) (puncturedChart h) x := by
  have hU : ({0}ᶜ : Set (EuclideanHalfSpace 2)) ∈ 𝓝 x := isOpen_compl_zero.mem_nhds hx
  have hd : IsOrientedHalfDisc (.ofOther S.orientation) χ :=
    Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart h.chart
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_val _)
    ((hd.2.1 x).congr_of_eventuallyEq ?_)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (((contMDiffOn_puncturedChart h).contMDiffAt hU).mdifferentiableAt (by simp))
  filter_upwards [hU] with y hy using (coe_puncturedChart h hy).symm

/-- The chart at a puncture is a closed embedding of the half-disc without the origin. -/
theorem isClosedEmbedding_puncturedChart (h : IsCornerChart S p χ) :
    Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict (puncturedChart h)) := by
  have hval : Subtype.val ∘ (standardHalfDisc \ {0}).domRestrict (puncturedChart h) =
      (standardHalfDisc \ {0}).domRestrict χ := funext fun x => coe_puncturedChart h x.2.2
  have hc : Continuous ((standardHalfDisc \ {0}).domRestrict (puncturedChart h)) :=
    ((contMDiffOn_puncturedChart h).continuousOn.mono fun x hx => hx.2).domRestrict
  refine ⟨.of_comp hc continuous_subtype_val ?_, ?_⟩
  · rw [hval]
    exact h.chart.1.isEmbedding.comp .subtypeVal
  · have e : range ((standardHalfDisc \ {0}).domRestrict (puncturedChart h)) =
        Subtype.val ⁻¹' (χ '' standardHalfDisc) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2.1, (coe_puncturedChart h x.2.2).symm⟩
      · rintro ⟨x, hx, e⟩
        have hx0 : x ≠ 0 := fun h0 => y.2 (by
          rw [← e, h0, cornerChart_zero h]
          exact h.mem)
        exact ⟨⟨x, hx, hx0⟩, Subtype.ext ((coe_puncturedChart h hx0).trans e)⟩
    rw [e]
    exact (TwoPunctures.isCompact_standardHalfDisc.image h.chart.1.continuous).isClosed.preimage
      continuous_subtype_val

/-- A function which tends to zero at zero and has positive derivatives near it has the sign of the
variable. -/
theorem mul_pos_of_hasDerivAt {g : ℝ → ℝ} {δ : ℝ} (h0 : Tendsto g (𝓝[≠] 0) (𝓝 0))
    (hg : ∀ s ≠ 0, |s| < δ → ∃ d : ℝ, 0 < d ∧ HasDerivAt g d s) {s : ℝ} (hs : s ≠ 0)
    (hsδ : |s| < δ) : 0 < s * g s := by
  have hδ : 0 < δ := (abs_nonneg s).trans_lt hsδ
  have hd (t : ℝ) (ht : t ≠ 0) (htδ : |t| < δ) :
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (Function.update g 0 0) d t := by
    obtain ⟨d, hd, h⟩ := hg t ht htδ
    refine ⟨d, hd, h.congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_ne.mem_nhds ht] with u hu using Function.update_of_ne hu _ _
  have hmono {J : Set ℝ} (hJ : Convex ℝ J) (hJδ : ∀ t ∈ J, |t| < δ) (hJ0 : (0 : ℝ) ∉ interior J) :
      StrictMonoOn (Function.update g 0 0) J := by
    refine strictMonoOn_of_deriv_pos hJ (fun t ht => ?_) fun t ht => ?_
    · refine ContinuousAt.continuousWithinAt ?_
      by_cases ht0 : t = 0
      · subst ht0
        exact continuousAt_update_same.2 h0
      · obtain ⟨d, -, hd⟩ := hd t ht0 (hJδ t ht)
        exact hd.continuousAt
    · obtain ⟨d, hd0, hd⟩ := hd t (fun e => hJ0 (e ▸ ht)) (hJδ t (interior_subset ht))
      rwa [hd.deriv]
  obtain ⟨h1, h2⟩ := abs_lt.1 hsδ
  rcases hs.lt_or_gt with h | h
  · have := hmono (convex_Ioc (-δ) 0) (fun t ht => abs_lt.2 ⟨ht.1, ht.2.trans_lt hδ⟩)
      (by simp) ⟨h1, h.le⟩ ⟨by linarith, le_rfl⟩ h
    rw [Function.update_self, Function.update_of_ne hs] at this
    exact mul_pos_of_neg_of_neg h this
  · have := hmono (convex_Ico 0 δ) (fun t ht => abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)
      (by simp) ⟨le_rfl, hδ⟩ ⟨h.le, h2⟩ h
    rw [Function.update_self, Function.update_of_ne hs] at this
    exact mul_pos h this

/-- **Two charts at one puncture.**  Near the puncture every official chart `ψ` runs in the chart
of the proofs, and a point of the boundary has the same side of the puncture in both. -/
theorem exists_pos_forall_eq_puncturedChart (h : IsCornerChart S p χ)
    {ψ : EuclideanHalfSpace 2 → S.punctured} (hψ : IsOrientedCorner (puncturedOrientation S) ψ)
    (hp : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p)) :
    ∃ δ > 0, ∀ x ≠ 0, ‖x.1‖ < δ → ∃ y ∈ cornerSquare, puncturedChart h y = ψ x ∧
      (x.1 0 = 0 → 0 < x.1 1 * y.1 1) := by
  have hχ : IsOrientedHalfDisc (.ofOther S.orientation) χ :=
    Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart h.chart
  have hinv (y : EuclideanHalfSpace 2) : Function.invFun χ (χ y) = y :=
    Function.leftInverse_invFun h.chart.1.injective y
  set G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x => Function.invFun χ (ψ x)
  have hG0 : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := ((h.chart.contMDiffAt_invFun 0).continuousAt.tendsto.comp (cornerChart_zero h ▸ hp))
    rwa [hinv] at this
  -- near the puncture
  have hsq : ∀ᶠ y : EuclideanHalfSpace 2 in 𝓝 0, ∀ k, |y.1 k| < 3 := by
    refine eventually_all.2 fun k => ?_
    have hc : Continuous fun y : EuclideanHalfSpace 2 => |y.1 k| :=
      ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val).abs
    exact hc.tendsto' 0 0 (by simp [show (0 : EuclideanHalfSpace 2).1 k = 0 from rfl])
      |>.eventually_lt_const (by norm_num)
  have hev : ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), χ (G x) = ψ x ∧ ∀ k, |(G x).1 k| < 3 := by
    refine Eventually.and ?_ (hG0.eventually hsq)
    filter_upwards [hp.eventually (h.chart.1.isOpen_range.mem_nhds ⟨0, cornerChart_zero h⟩)] with x hx
    exact Function.invFun_eq hx
  obtain ⟨δ, hδ, hG⟩ : ∃ δ > 0, ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ‖x.1‖ < δ →
      χ (G x) = ψ x ∧ ∀ k, |(G x).1 k| < 3 := by
    have h1 := eventually_nhdsWithin_iff.1 hev
    rw [show 𝓝 (0 : EuclideanHalfSpace 2) = comap Subtype.val (𝓝 0) from nhds_subtype_eq_comap,
      eventually_comap] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun x hx hxδ => h2 (by simpa [dist_eq_norm] using hxδ) x rfl hx⟩
  have hG' {x : EuclideanHalfSpace 2} (hx : x ≠ 0) (hxδ : ‖x.1‖ < δ) : G x ≠ 0 := fun h0 =>
    (ψ x).2 (by rw [← (hG x hx hxδ).1, h0, cornerChart_zero h]; exact h.mem)
  have heq {x : EuclideanHalfSpace 2} (hx : x ≠ 0) (hxδ : ‖x.1‖ < δ) :
      puncturedChart h (G x) = ψ x :=
    Subtype.ext ((coe_puncturedChart h (hG' hx hxδ)).trans (hG x hx hxδ).1)
  have hb {x : EuclideanHalfSpace 2} (hx : x ≠ 0) (hxδ : ‖x.1‖ < δ) :
      x.1 0 = 0 ↔ (G x).1 0 = 0 := by
    rw [← hψ.2.2.2.1 x hx, ← heq hx hxδ, puncturedChart_mem_boundary_iff h (hG' hx hxδ)]
  have hnorm (s : ℝ) : ‖(bpt s).1‖ = |s| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, bpt_val_zero, bpt_val_one]
    simp [Real.sqrt_sq_eq_abs]
  -- the boundary coordinate
  set g : ℝ → ℝ := fun s => (G (bpt s)).1 1
  have hder {s : ℝ} (hs : s ≠ 0) (hsδ : |s| < δ) : ∃ d : ℝ, 0 < d ∧ HasDerivAt g d s := by
    have hx : bpt s ≠ 0 := bpt_ne_zero hs
    have hxδ : ‖(bpt s).1‖ < δ := by rwa [hnorm]
    have hψd : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x => (ψ x : S.carrier)) (bpt s) :=
      contMDiff_subtype_val.contMDiffAt.comp _
        ((hψ.1 _ hx).contMDiffAt (isOpen_compl_zero.mem_nhds hx))
    have hGd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G (bpt s) := by
      have := h.chart.contMDiffAt_invFun (G (bpt s))
      rw [(hG _ hx hxδ).1] at this
      exact (ContMDiffAt.comp (f := fun x => (ψ x : S.carrier)) _ this hψd).mdifferentiableAt
        (by simp)
    refine exists_hasDerivAt_pos_of_preservesAt hGd
      (.of_comp_left (hχ.2.1 _) ?_ (hχ.1.mdifferentiableAt (by simp)) hGd)
      ((hb hx hxδ).1 (bpt_val_zero s))
    refine ((preserves_val (ψ (bpt s))).comp (hψ.2.1 _ hx)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (((hψ.1 _ hx).contMDiffAt (isOpen_compl_zero.mem_nhds hx)).mdifferentiableAt
        (by simp))).congr_of_eventuallyEq ?_
    have hc : Continuous fun x : EuclideanHalfSpace 2 => ‖x.1‖ := continuous_subtype_val.norm
    filter_upwards [isOpen_compl_zero.mem_nhds hx, hc.continuousAt.eventually_lt_const hxδ]
      with x hx hxδ using (hG x hx hxδ).1.symm
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun y : EuclideanHalfSpace 2 => y.1 1 :=
      (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
    exact (hc.tendsto 0).comp (hG0.comp tendsto_bpt)
  refine ⟨δ, hδ, fun x hx hxδ => ⟨G x, ⟨hG' hx hxδ, (hG x hx hxδ).2⟩, heq hx hxδ, fun h0 => ?_⟩⟩
  obtain ⟨s, rfl⟩ : ∃ s, bpt s = x := ⟨x.1 1, (eq_bpt h0).symm⟩
  rw [bpt_val_one]
  exact mul_pos_of_hasDerivAt hlim (fun t ht htδ => hder ht htδ)
    (fun e => hx (e ▸ bpt_zero))
    ((hnorm s).symm.trans_lt hxδ)

end Published2.Links.StatedTangle
