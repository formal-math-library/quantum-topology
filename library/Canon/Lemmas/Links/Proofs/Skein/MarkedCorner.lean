import Canon.Lemmas.Links.Proofs.Skein.CornerDetection
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Homotopic

/-!
# Corner arcs at a marked point

The marked points of a marked surface on its boundary are the boundary punctures of the punctured
surface.  A topological chart at a boundary puncture tends to one marked point, and the corner arcs
which it recognises are parallel to the half circle around this point.  Conversely, embedded arcs
parallel to this half circle that do not cut off a half-disc are corner arcs at one puncture.

## Main results

* `exists_tendsto_of_isCornerChart`: a chart at a boundary puncture tends to a marked point.
* `exists_forall_areParallel`: corner arcs are parallel to the half circle around a marked point.
* `exists_forall_isCornerCurveAt`: arcs parallel to this half circle are corner arcs.
-/

open Set Function Topology Filter
open Canon.Skein (endTime endTime_mem IsCornerArc halfPlanePoint)
open Skein Skein.HalfPlaneBoundary Skein.PuncturedHalfPlane
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.MullerDiagram

variable {S : Canon.MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}

/-- Being parallel depends only on the paths on `[0, 1]`. -/
theorem AreParallel.congr_left {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {g g' k : ℝ → M} (h : AreParallel g k)
    (e : EqOn g' g (Icc 0 1)) : AreParallel g' k :=
  let ⟨r, H, hH, h₀, h₁, hb⟩ := h
  ⟨r, H, hH, fun t ht => (h₀ t ht).trans (e ht).symm, h₁, hb⟩

/-- The origin of the half-plane. -/
theorem halfPlanePoint_zero : halfPlanePoint 0 = 0 := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [halfPlanePoint] <;> rfl

/-- A corner chart misses the marked points away from the origin. -/
theorem apply_mem_punctured (hψ : Canon.Skein.IsCornerChart S p ψ) {x : EuclideanHalfSpace 2}
    (hx : x ≠ 0) : ψ x ∈ S.punctured := fun h =>
  hx (hψ.chart.1.injective ((hψ.isolated x h).trans
    (hψ.origin.symm.trans (congrArg ψ halfPlanePoint_zero))))

/-- A corner chart as a map to the punctured surface, with an arbitrary value at the origin. -/
def puncturedChart (hψ : Canon.Skein.IsCornerChart S p ψ) (x : EuclideanHalfSpace 2) :
    S.punctured :=
  open scoped Classical in
  if h : x = 0 then
    ⟨ψ (pt 1 0 zero_le_one), apply_mem_punctured hψ (ne_zero_of_val (.inl (by simp)))⟩
  else ⟨ψ x, apply_mem_punctured hψ h⟩

variable (hψ : Canon.Skein.IsCornerChart S p ψ)

theorem val_puncturedChart {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    (puncturedChart hψ x : S.carrier) = ψ x := by
  simp [puncturedChart, hx]

theorem continuousOn_puncturedChart : ContinuousOn (puncturedChart hψ) {0}ᶜ :=
  IsInducing.subtypeVal.continuousOn_iff.2
    (hψ.chart.1.continuous.continuousOn.congr fun _ hx => val_puncturedChart hψ hx)

theorem puncturedChart_mem_boundary_iff {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    puncturedChart hψ x ∈ (𝓡∂ 2).boundary S.punctured ↔ x.1 0 = 0 := by
  refine ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).trans ?_
  rw [val_puncturedChart hψ hx, hψ.chart.isBoundaryPoint_iff,
    Canon.Skein.isBoundaryPoint_halfPlane]

/-- The chart at a marked point is a chart at a boundary puncture of the punctured surface. -/
theorem isCornerChart_puncturedChart : IsCornerChart (𝓡∂ 2) (puncturedChart hψ) := by
  refine ⟨continuousOn_puncturedChart hψ, ⟨?_, ?_⟩, fun x hx =>
    puncturedChart_mem_boundary_iff hψ hx⟩
  · refine IsEmbedding.of_comp (g := (Subtype.val : S.punctured → S.carrier))
      ((continuousOn_puncturedChart hψ).mono fun x hx => hx.2).domRestrict continuous_subtype_val ?_
    have : (Subtype.val : S.punctured → S.carrier) ∘
        (standardHalfDisc \ {0}).domRestrict (puncturedChart hψ) = ψ ∘ Subtype.val :=
      funext fun x => val_puncturedChart hψ x.2.2
    rw [this]
    exact hψ.chart.1.isEmbedding.comp IsEmbedding.subtypeVal
  · have : range ((standardHalfDisc \ {0}).domRestrict (puncturedChart hψ)) =
        (Subtype.val : S.punctured → S.carrier) ⁻¹' (ψ '' standardHalfDisc) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2.1, (val_puncturedChart hψ x.2.2).symm⟩
      · rintro ⟨x, hx, hxz⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          refine z.2 ?_
          rw [← hxz, ← halfPlanePoint_zero, hψ.origin]
          exact hψ.mem
        exact ⟨⟨x, hx, hx0⟩, Subtype.ext ((val_puncturedChart hψ hx0).trans hxz)⟩
    rw [this]
    exact (TwoPunctures.isCompact_standardHalfDisc.image hψ.chart.1.continuous).isClosed.preimage
      continuous_subtype_val

/-- Paths around a marked point are parallel to its corner arcs. -/
theorem areParallel_cornerArc {c : ℝ → EuclideanHalfSpace 2} (hc : ContinuousOn c (Icc 0 1))
    (hc0 : ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ 0) (hce : ∀ b, (c (endTime b)).1 0 = 0)
    (hcs : (c 0).1 1 * (c 1).1 1 < 0) {ε ε' : ℤˣ} {β : Canon.Skein.StatedTangle S.punctured}
    (hβ : IsCornerArc S p ε ε' β) (j : Fin β.numArcs) :
    AreParallel (puncturedChart hψ ∘ c) fun t => (β.arc j t).proj.1 := by
  -- the half circle
  let q : ℝ → EuclideanHalfSpace 2 := fun t => (Canon.Skein.cornerBand t).proj.1
  have hsin : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * t) := fun t ht =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2)
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, (q t).1 0 = Real.sin (Real.pi * t) / 2 ∧
      (q t).1 1 = -Real.cos (Real.pi * t) / 2 := by
    intro t ht
    have e : (q t).1 = !₂[Real.sin (Real.pi * t) / 2, -Real.cos (Real.pi * t) / 2] := by
      refine (Canon.Skein.val_halfPlanePoint ?_).trans ?_
      · exact div_nonneg (hsin t ht) zero_le_two
      · simp
    rw [e]
    exact ⟨rfl, rfl⟩
  have hqc : ContinuousOn q (Icc 0 1) := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h : Continuous fun t : ℝ => (!₂[Real.sin (Real.pi * t) / 2,
        -Real.cos (Real.pi * t) / 2] : EuclideanSpace ℝ (Fin 2)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      fin_cases k <;> simp <;> fun_prop
    refine h.continuousOn.congr fun t ht => PiLp.ext fun k => ?_
    fin_cases k
    exacts [(hq t ht).1, (hq t ht).2]
  have h₁ : AreParallel (puncturedChart hψ ∘ c) (puncturedChart hψ ∘ q) := by
    refine areParallel_comp (continuousOn_puncturedChart hψ)
      (fun x hx h => (puncturedChart_mem_boundary_iff hψ hx).2 h) hc hqc hc0 (fun t ht => ?_) hce
      (fun b => ?_) hcs ?_
    · rw [(hq t (Ioo_subset_Icc_self ht)).1]
      exact half_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (mul_lt_of_lt_one_right Real.pi_pos ht.2))
    · rw [(hq _ (endTime_mem b)).1]
      cases b <;> simp [endTime]
    · rw [(hq 0 (by simp)).2, (hq 1 (by simp)).2]
      norm_num
  obtain ⟨r, H, hH, h0, h1, hb⟩ := (hψ.isCornerArc 1 1).areHomotopicArcs hβ (0 : Fin 1) j
  refine h₁.trans ⟨r, H, hH, fun t ht => (h0 t ht).trans (Subtype.ext ?_), h1, hb⟩
  have hqt : q t ≠ 0 := fun e => by
    have e₀ := (hq t ht).1.symm.trans (congrArg (fun x => x.1 0) e)
    have e₁ := (hq t ht).2.symm.trans (congrArg (fun x => x.1 1) e)
    have z₀ : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
    have z₁ : (0 : EuclideanHalfSpace 2).1 1 = 0 := rfl
    simp only [z₀, z₁] at e₀ e₁
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  rw [comp_apply, val_puncturedChart hψ hqt]
  show (Canon.Skein.insertPoint ψ (1 / 2) (1 / 2)
    (Canon.Skein.cornerBand (projIcc 0 1 zero_le_one t))).proj.1 = _
  rw [projIcc_of_mem _ ht]
  rfl

/-! ### The standard curve -/

/-- The standard curve `4 x₀ = 1 - x₁²` of the half-plane, scaled by the factor `r`. -/
def scaledArch (r t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max 0 (r * (t * (1 - t))), r * (2 * t - 1)], le_max_left _ _⟩

theorem scaledArch_val_zero {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    (scaledArch r t).1 0 = r * (t * (1 - t)) :=
  max_eq_right (mul_nonneg hr (mul_nonneg ht.1 (by linarith [ht.2])))

theorem scaledArch_val_one (r t : ℝ) : (scaledArch r t).1 1 = r * (2 * t - 1) := rfl

theorem continuous_scaledArch (r : ℝ) : Continuous (scaledArch r) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
  fin_cases k <;> simp <;> fun_prop

theorem scaledArch_endTime (r : ℝ) (b : Bool) : (scaledArch r (endTime b)).1 0 = 0 := by
  show max 0 (r * (endTime b * (1 - endTime b))) = 0
  cases b <;> simp [endTime]

theorem scaledArch_ne_zero {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    scaledArch r t ≠ 0 := fun h => by
  have e₀ := (scaledArch_val_zero hr.le ht).symm.trans (congrArg (fun x => x.1 0) h)
  have e₁ := (scaledArch_val_one r t).symm.trans (congrArg (fun x => x.1 1) h)
  have z₀ : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
  have z₁ : (0 : EuclideanHalfSpace 2).1 1 = 0 := rfl
  simp only [z₀, z₁, mul_eq_zero, hr.ne', false_or] at e₀ e₁
  rcases e₀ with rfl | e₀ <;> linarith

theorem image_scaledArch : scaledArch 1 '' Icc 0 1 = cornerCurve := by
  rw [TwoPunctures.cornerCurve_eq_image_arch]
  refine image_congr fun t ht => Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k
  · exact (scaledArch_val_zero zero_le_one ht).trans (by
      rw [one_mul]
      exact (max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))).symm)
  · exact one_mul _

/-- The standard curve of a chart at a boundary puncture is a corner arc there. -/
theorem isCornerCurveAt_self {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {χ : EuclideanHalfSpace 2 → M}
    (hχ : IsCornerChart (𝓡∂ 2) χ) : IsCornerCurveAt (𝓡∂ 2) χ (χ '' cornerCurve) := by
  refine ⟨χ, hχ, ?_, rfl⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero]
    with x hx0 hx
  exact ⟨x, ⟨hx, hx0⟩, rfl⟩

/-- The standard curve of a chart at a boundary puncture is a proper arc. -/
theorem isProperArc_comp_scaledArch {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {χ : EuclideanHalfSpace 2 → M}
    (hχ : IsCornerChart (𝓡∂ 2) χ) : IsProperArc (χ ∘ scaledArch 1) := by
  refine ⟨hχ.1.comp (continuous_scaledArch 1).continuousOn fun t ht =>
    scaledArch_ne_zero one_pos ht, fun t ht t' ht' e => ?_, fun t ht => ?_⟩
  · have hd : ∀ u ∈ Icc (0 : ℝ) 1, scaledArch 1 u ∈ standardHalfDisc \ {0} := fun u hu =>
      ⟨closedUnderCurve_subset (cornerCurve_subset (image_scaledArch.subset
        (mem_image_of_mem _ hu))), scaledArch_ne_zero one_pos hu⟩
    have := congrArg (fun x => x.1.1 1) (hχ.2.1.injective (a₁ := ⟨_, hd t ht⟩)
      (a₂ := ⟨_, hd t' ht'⟩) e)
    simp only [scaledArch_val_one] at this
    linarith
  · rw [comp_apply, hχ.2.2 _ (scaledArch_ne_zero one_pos ht), scaledArch_val_zero zero_le_one ht,
      one_mul, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-! ### Charts at boundary punctures tend to a marked point -/

/-- The origin of the half-plane has small neighbourhoods which are connected without it. -/
theorem exists_isPreconnected_nhdsNE {U : Set (EuclideanHalfSpace 2)}
    (hU : U ∈ 𝓝[≠] (0 : EuclideanHalfSpace 2)) :
    ∃ V ⊆ U, V ∈ 𝓝[≠] (0 : EuclideanHalfSpace 2) ∧ IsPreconnected V := by
  obtain ⟨O, hO, h0, hOU⟩ := mem_nhdsWithin.1 hU
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO' 0 h0
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < ρ / (1 + ‖x.1‖) := fun x => by positivity
  let f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    ⟨(ρ / (1 + ‖x.1‖)) • x.1, mul_nonneg (hpos x).le x.2⟩
  have hv : Continuous fun x : EuclideanHalfSpace 2 => x.1 := continuous_subtype_val
  have hf : Continuous f := by
    have : Continuous fun x : EuclideanHalfSpace 2 => (ρ / (1 + ‖x.1‖)) • x.1 :=
      (continuous_const.div (continuous_const.add hv.norm) fun x =>
        (by positivity : (0 : ℝ) < 1 + ‖x.1‖).ne').smul hv
    exact this.subtype_mk _
  refine ⟨f '' {0}ᶜ, ?_, ?_, TwoPunctures.isPreconnected_compl_zero.image _ hf.continuousOn⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine hOU ⟨hball ?_, fun h => hx ?_⟩
    · rw [mem_ball_zero_iff]
      show ‖(ρ / (1 + ‖x.1‖)) • x.1‖ < ρ
      rw [norm_smul, Real.norm_of_nonneg (hpos x).le, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg x.1]
    · have h' : (ρ / (1 + ‖x.1‖)) • x.1 = 0 := congrArg Subtype.val h
      exact Subtype.ext ((smul_eq_zero.1 h').resolve_left (hpos x).ne')
  · refine mem_nhdsWithin.2 ⟨Subtype.val ⁻¹' Metric.ball 0 ρ,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hρ, ?_⟩
    rintro y ⟨hy, hy0⟩
    have hy' : 0 < ρ - ‖y.1‖ := sub_pos.2 (mem_ball_zero_iff.1 hy)
    refine ⟨⟨(ρ - ‖y.1‖)⁻¹ • y.1, mul_nonneg (inv_pos.2 hy').le y.2⟩, fun h => hy0 ?_, ?_⟩
    · have h' : (ρ - ‖y.1‖)⁻¹ • y.1 = 0 := congrArg Subtype.val h
      exact Subtype.ext ((smul_eq_zero.1 h').resolve_left (inv_pos.2 hy').ne')
    · refine Subtype.ext ?_
      show (ρ / (1 + ‖(ρ - ‖y.1‖)⁻¹ • y.1‖)) • (ρ - ‖y.1‖)⁻¹ • y.1 = y.1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hy').le, smul_smul]
      convert one_smul ℝ y.1
      field_simp
      ring

theorem bpt_ne_zero {t : ℝ} (ht : t ≠ 0) : bpt t ≠ 0 := fun h => ht (by
  rw [← bpt_val_one t, h]
  rfl)

theorem tendsto_bpt : Tendsto bpt (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : EuclideanHalfSpace 2)) := by
  have hbpt : bpt 0 = 0 := (eq_bpt (x := 0) rfl).symm
  exact tendsto_nhdsWithin_iff.2 ⟨hbpt ▸ continuous_bpt.continuousWithinAt.tendsto,
    eventually_mem_nhdsWithin.mono fun _ ht => bpt_ne_zero ht⟩

/-- **A chart at a boundary puncture tends to a marked point** on the boundary. -/
theorem exists_tendsto_of_isCornerChart {χ : EuclideanHalfSpace 2 → S.punctured}
    (hχ : IsCornerChart (𝓡∂ 2) χ) : ∃ p ∈ S.marked, p ∈ S.boundary ∧
      Tendsto (fun x => (χ x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
  have hne := TwoPunctures.neBot_nhdsNE_zero
  have hA : ∀ W : Set S.carrier, IsOpen W → (S.marked : Set S.carrier) ⊆ W →
      ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), (χ x : S.carrier) ∈ W := by
    intro W hW hMW
    have hK : IsCompact ((Subtype.val : S.punctured → S.carrier) ⁻¹' Wᶜ) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff (by
        rw [Subtype.range_coe]
        exact fun x hx hm => hx (hMW hm))).2 hW.isClosed_compl.isCompact
    have hL := (hχ.2.1.isCompact_preimage hK).image continuous_subtype_val
    have : T2Space (EuclideanHalfSpace 2) :=
      inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    have h0 : (0 : EuclideanHalfSpace 2) ∈ (Subtype.val ''
        ((standardHalfDisc \ {0}).domRestrict χ ⁻¹' (Subtype.val ⁻¹' Wᶜ)))ᶜ := by
      rintro ⟨x, -, hx⟩
      exact x.2.2 hx
    filter_upwards [nhdsWithin_le_nhds (hL.isClosed.isOpen_compl.mem_nhds h0),
      nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero, self_mem_nhdsWithin] with x hx hd hx0
    by_contra h
    exact hx ⟨⟨x, hd, hx0⟩, h, rfl⟩
  obtain ⟨U, hU, hUd⟩ := S.marked.finite_toSet.t2_separation
  obtain ⟨V, hVU, hV, hVc⟩ := exists_isPreconnected_nhdsNE (Filter.inter_mem
    (hA (⋃ m ∈ (S.marked : Set S.carrier), U m) (isOpen_biUnion fun m _ => (hU m).2)
      fun m hm => mem_biUnion hm (hU m).1) self_mem_nhdsWithin)
  obtain ⟨x₀, hx₀⟩ := hne.nonempty_of_mem hV
  obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.1 (hVU hx₀).1
  have hrest : IsOpen (⋃ m ∈ (S.marked : Set S.carrier) \ {p}, U m) :=
    isOpen_biUnion fun m _ => (hU m).2
  have hdis : Disjoint (U p) (⋃ m ∈ (S.marked : Set S.carrier) \ {p}, U m) :=
    disjoint_iUnion₂_right.2 fun m hm => hUd hp hm.1 (Ne.symm hm.2)
  have hVp : (fun x => (χ x : S.carrier)) '' V ⊆ U p := by
    refine IsPreconnected.subset_left_of_subset_union (hU p).2 hrest hdis ?_
      ⟨_, mem_image_of_mem _ hx₀, hpx⟩ (hVc.image _
        (continuous_subtype_val.comp_continuousOn (hχ.1.mono fun x hx => (hVU hx).2)))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hmx⟩ := mem_iUnion₂.1 (hVU hx).1
    by_cases hmp : m = p
    · exact .inl (hmp ▸ hmx)
    · exact .inr (mem_iUnion₂.2 ⟨m, ⟨hm, hmp⟩, hmx⟩)
  have hlim : Tendsto (fun x => (χ x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
    refine tendsto_nhds.2 fun N hN hpN => ?_
    have hcov : (S.marked : Set S.carrier) ⊆ N ∪ ⋃ m ∈ (S.marked : Set S.carrier) \ {p}, U m := by
      intro m hm
      by_cases hmp : m = p
      · exact .inl (hmp ▸ hpN)
      · exact .inr (mem_iUnion₂.2 ⟨m, ⟨hm, hmp⟩, (hU m).1⟩)
    filter_upwards [hV, hA _ (hN.union hrest) hcov] with x hx hxN
    exact hxN.resolve_right (disjoint_left.1 hdis (hVp (mem_image_of_mem _ hx)))
  refine ⟨p, hp, ?_, hlim⟩
  refine ((𝓡∂ 2).isClosed_boundary (M := S.carrier) (n := ∞) (by simp)).mem_of_tendsto
    (hlim.comp tendsto_bpt) (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
    ((hχ.2.2 _ (bpt_ne_zero ht)).2 (bpt_val_zero t))

/-- Charts at one boundary puncture tend to one marked point. -/
theorem eq_of_eventually_mem {χ χ' : EuclideanHalfSpace 2 → S.punctured}
    (hχ : IsCornerChart (𝓡∂ 2) χ)
    (hnear : ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), χ' x ∈ χ '' (standardHalfDisc \ {0}))
    {p p' : S.carrier} (hp : Tendsto (fun x => (χ x : S.carrier)) (𝓝[≠] 0) (𝓝 p))
    (hp' : Tendsto (fun x => (χ' x : S.carrier)) (𝓝[≠] 0) (𝓝 p')) (hm : p' ∈ S.marked) :
    p' = p := by
  by_contra hne
  obtain ⟨N', N, hN', hN, hpN', hpN, hd⟩ := t2_separation hne
  obtain ⟨O, hO, h0, hON⟩ := mem_nhdsWithin.1 (hp (hN.mem_nhds hpN))
  have hQ : IsCompact ((fun x => (χ x : S.carrier)) '' (standardHalfDisc \ O)) :=
    (TwoPunctures.isCompact_standardHalfDisc.diff hO).image_of_continuousOn
      (continuous_subtype_val.comp_continuousOn (hχ.1.mono fun x hx h => hx.2 (h ▸ h0)))
  have hpQ : p' ∉ (fun x => (χ x : S.carrier)) '' (standardHalfDisc \ O) := by
    rintro ⟨x, -, rfl⟩
    exact (χ x).2 hm
  have := TwoPunctures.neBot_nhdsNE_zero
  obtain ⟨x, ⟨y, ⟨hyd, hy0⟩, hyx⟩, hxN, hxQ⟩ := (hnear.and
    ((hp'.eventually_mem (hN'.mem_nhds hpN')).and
      (hp'.eventually_mem (hQ.isClosed.isOpen_compl.mem_nhds hpQ)))).exists
  by_cases hyO : y ∈ O
  · refine disjoint_left.1 hd hxN ?_
    rw [← hyx]
    exact hON ⟨hyO, hy0⟩
  · exact hxQ ⟨y, ⟨hyd, hyO⟩, congrArg Subtype.val hyx⟩

/-- The boxes at the origin of the half-plane are neighbourhoods. -/
theorem exists_box {U : Set (EuclideanHalfSpace 2)} (hU : U ∈ 𝓝[≠] (0 : EuclideanHalfSpace 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ → x ∈ U := by
  obtain ⟨O, hO, h0, hOU⟩ := mem_nhdsWithin.1 hU
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO' 0 h0
  refine ⟨ρ / 2, half_pos hρ, fun x hx hx0 hx1 => hOU ⟨hball ?_, hx⟩⟩
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hρ,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  nlinarith [x.2, abs_nonneg (x.1 1)]

/-- **A corner arc at a boundary puncture is parallel to the corner arcs at its marked point.** -/
theorem exists_forall_areParallel {χ : EuclideanHalfSpace 2 → S.punctured}
    (hχ : IsCornerChart (𝓡∂ 2) χ) :
    ∃ p ∈ S.marked, p ∈ S.boundary ∧ ∀ g : ℝ → S.punctured, IsProperArc g →
      IsCornerCurveAt (𝓡∂ 2) χ (g '' Icc 0 1) →
      ∀ {ε ε' : ℤˣ} {β : Canon.Skein.StatedTangle S.punctured}, IsCornerArc S p ε ε' β →
        ∀ j : Fin β.numArcs, AreParallel g fun t => (β.arc j t).proj.1 := by
  obtain ⟨p, hp, hpb, hlim⟩ := exists_tendsto_of_isCornerChart hχ
  refine ⟨p, hp, hpb, fun g hg ⟨φ, hφ, hnear, himg⟩ ε ε' β hβ j => ?_⟩
  obtain ⟨p', hp', -, hlim'⟩ := exists_tendsto_of_isCornerChart hφ
  obtain rfl := eq_of_eventually_mem hχ hnear hlim hlim' hp'
  obtain ⟨ψ, hψ⟩ := Canon.Skein.exists_isCornerChart hp hpb
  -- the standard curve of the chart, and the same curve near the puncture
  have hφ0 : ∀ x, x ≠ 0 → x.1 0 = 0 → φ x ∈ (𝓡∂ 2).boundary S.punctured := fun x hx h =>
    (hφ.2.2 x hx).2 h
  have h₁ : AreParallel g (φ ∘ scaledArch 1) := by
    refine hg.areParallel (isProperArc_comp_scaledArch hφ) ?_
    rw [image_comp, image_scaledArch, himg]
    exact mapsTo_image g _
  obtain ⟨δ, hδ, hbox⟩ := exists_box (hlim' (hψ.chart.1.isOpen_range.mem_nhds
    ⟨_, hψ.origin⟩))
  set r : ℝ := min (δ / 2) 1 with hr
  have hr0 : 0 < r := lt_min (half_pos hδ) one_pos
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h₂ : AreParallel (φ ∘ scaledArch 1) (φ ∘ scaledArch r) := by
    refine areParallel_comp hφ.1 hφ0 (continuous_scaledArch 1).continuousOn
      (continuous_scaledArch r).continuousOn (fun t ht => scaledArch_ne_zero one_pos ht)
      (fun t ht => ?_) (scaledArch_endTime 1) (scaledArch_endTime r) ?_ ?_
    · rw [scaledArch_val_zero hr0.le (Ioo_subset_Icc_self ht)]
      exact mul_pos hr0 (mul_pos ht.1 (by linarith [ht.2]))
    · norm_num [scaledArch_val_one]
    · simp only [scaledArch_val_one]
      nlinarith
  refine h₁.trans (h₂.trans ?_)
  -- the curve near the puncture, read in the chart at the marked point
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (φ (scaledArch r t) : S.carrier) ∈ range ψ := fun t ht => by
    refine hbox _ (scaledArch_ne_zero hr0 ht) ?_ ?_
    · rw [scaledArch_val_zero hr0.le ht]
      nlinarith [ht.1, ht.2, sq_nonneg (t - 1 / 2)]
    · rw [scaledArch_val_one, abs_mul, abs_of_pos hr0]
      have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith [abs_nonneg (2 * t - 1)]
  have : Nonempty (EuclideanHalfSpace 2) := ⟨0⟩
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  choose! c hc using hmem
  have hψ0 : ψ 0 = p' := halfPlanePoint_zero ▸ hψ.origin
  have hcc : ContinuousOn c (Icc 0 1) := hψ.chart.1.isInducing.continuousOn_iff.2
    ((continuous_subtype_val.comp_continuousOn (hφ.1.comp (continuous_scaledArch r).continuousOn
      fun t ht => scaledArch_ne_zero hr0 ht)).congr hc)
  have hc0 : ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ 0 := fun t ht h =>
    (φ (scaledArch r t)).2 (by
      rw [← hc t ht, h, hψ0]
      exact hp)
  have hcb : ∀ b, (c (endTime b)).1 0 = 0 := fun b => by
    have hb := (hφ.2.2 _ (scaledArch_ne_zero hr0 (endTime_mem b))).2 (scaledArch_endTime r b)
    have hb' := (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hb
    rw [← hc _ (endTime_mem b), hψ.chart.isBoundaryPoint_iff] at hb'
    exact (Canon.Skein.isBoundaryPoint_halfPlane _).1 hb'
  have hcs : (c 0).1 1 * (c 1).1 1 < 0 := by
    -- the boundary line through the marked point
    set h : ℝ → S.carrier := update (fun v => (φ (bpt v) : S.carrier)) 0 p' with hh
    have hv : ∀ {v : ℝ}, v ≠ 0 → h v = φ (bpt v) := fun hv => update_of_ne hv _ _
    have hv0 : h 0 = p' := update_self _ _ _
    have hhc : Continuous h := continuous_iff_continuousAt.2 fun v => by
      by_cases e : v = 0
      · subst e
        exact continuousAt_update_same.2 (hlim'.comp tendsto_bpt)
      · exact (continuousAt_update_of_ne e).2 (continuous_subtype_val.continuousAt.comp
          ((hφ.1.continuousAt (isOpen_compl_singleton.mem_nhds (bpt_ne_zero e))).comp
            continuous_bpt.continuousAt))
    have hhm : ∀ v ∈ Icc (-r) r, h v ∈ range ψ := fun v hvr => by
      by_cases e : v = 0
      · exact ⟨0, by rw [e, hv0, hψ0]⟩
      · rw [hv e]
        refine hbox _ (bpt_ne_zero e) (by rwa [bpt_val_zero]) ?_
        rw [bpt_val_one]
        exact (abs_le.2 hvr).trans_lt hrδ
    choose! k hk using hhm
    have hkc : ContinuousOn k (Icc (-r) r) :=
      hψ.chart.1.isInducing.continuousOn_iff.2 (hhc.continuousOn.congr hk)
    have h0m : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr0.le⟩
    have hk0 : k 0 = 0 := hψ.chart.1.injective ((hk 0 h0m).trans (hv0.trans hψ0.symm))
    have hkb : ∀ v ∈ Icc (-r) r, (k v).1 0 = 0 := fun v hvr => by
      by_cases e : v = 0
      · rw [e, hk0]
        rfl
      · have hb := (hφ.2.2 _ (bpt_ne_zero e)).2 (bpt_val_zero v)
        have hb' := (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hb
        rw [← hv e, ← hk v hvr, hψ.chart.isBoundaryPoint_iff] at hb'
        exact (Canon.Skein.isBoundaryPoint_halfPlane _).1 hb'
    have hki : InjOn (fun v => (k v).1 1) (Icc (-r) r) := by
      intro v hvr w hwr e
      have hvw : h v = h w := by
        rw [← hk v hvr, ← hk w hwr, eq_bpt (hkb v hvr), eq_bpt (hkb w hwr)]
        exact congrArg (fun u => ψ (bpt u)) e
      by_cases ev : v = 0 <;> by_cases ew : w = 0
      · rw [ev, ew]
      · rw [ev, hv0, hv ew] at hvw
        exact absurd (hvw ▸ hp) (φ (bpt w)).2
      · rw [ew, hv0, hv ev] at hvw
        exact absurd (hvw ▸ hp) (φ (bpt v)).2
      · rw [hv ev, hv ew] at hvw
        have hd : ∀ u ∈ Icc (-r) r, bpt u ∈ standardHalfDisc := fun u hu =>
          bpt_mem_standardHalfDisc ((abs_le.2 hu).trans ((min_le_right _ _).trans (by norm_num)))
        have := congrArg (fun x => x.1.1 1) (hφ.2.1.injective
          (a₁ := ⟨_, hd v hvr, bpt_ne_zero ev⟩) (a₂ := ⟨_, hd w hwr, bpt_ne_zero ew⟩)
          (Subtype.ext hvw))
        simpa only [bpt_val_one] using this
    have hcends : ∀ b : Bool, c (endTime b) = k (r * (2 * endTime b - 1)) := fun b => by
      have hb : r * (2 * endTime b - 1) ∈ Icc (-r) r ∧ r * (2 * endTime b - 1) ≠ 0 := by
        have : 2 * endTime b - 1 = -1 ∨ 2 * endTime b - 1 = 1 := by
          cases b <;> norm_num [endTime]
        rcases this with e | e <;> rw [e] <;>
          exact ⟨⟨by linarith, by linarith⟩, mul_ne_zero hr0.ne' (by norm_num)⟩
      refine hψ.chart.1.injective ?_
      rw [hc _ (endTime_mem b), hk _ hb.1, hv hb.2, eq_bpt (scaledArch_endTime r b),
        scaledArch_val_one]
    have hcl : c 0 = k (-r) := (hcends false).trans (congrArg k (by simp [endTime]))
    have hcr : c 1 = k r := (hcends true).trans (congrArg k (by norm_num [endTime]))
    rw [hcl, hcr]
    have hl : -r ∈ Icc (-r) r := left_mem_Icc.2 (by linarith)
    have hr' : r ∈ Icc (-r) r := right_mem_Icc.2 (by linarith)
    have hz : (k 0).1 1 = 0 := by
      rw [hk0]
      rfl
    rcases ((continuous_coord 1).comp_continuousOn hkc).strictMonoOn_of_injOn_Icc' (by linarith) hki
      with hm | hm
    · have h₁ := hm hl h0m (by linarith)
      have h₂ := hm h0m hr' hr0
      simp only [comp_apply, hz] at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := hm hl h0m (by linarith)
      have h₂ := hm h0m hr' hr0
      simp only [comp_apply, hz] at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
  refine (areParallel_cornerArc hψ hcc hc0 hcb hcs hβ j).congr_left fun t ht => Subtype.ext ?_
  rw [comp_apply, comp_apply, val_puncturedChart hψ (hc0 t ht), hc t ht]

/-- The embedded arcs parallel to a corner arc at a marked point that are not trivial are corner
arcs at one boundary puncture. -/
theorem exists_forall_isCornerCurveAt {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (hS : Surface.IsPuncturedBordered o) {δ δ' : ℤˣ} {γ : Canon.Skein.StatedTangle S.punctured}
    (hγ : IsCornerArc S p δ δ' γ) :
    ∃ χ : EuclideanHalfSpace 2 → S.punctured, IsCornerChart (𝓡∂ 2) χ ∧
      ∀ g : ℝ → S.punctured, IsProperArc g → ¬ IsTrivialArc (𝓡∂ 2) (g '' Icc 0 1) →
        ∀ {ε ε' : ℤˣ} {β : Canon.Skein.StatedTangle S.punctured}, IsCornerArc S p ε ε' β →
          ∀ j : Fin β.numArcs, AreParallel g (fun t => (β.arc j t).proj.1) →
            IsCornerCurveAt (𝓡∂ 2) χ (g '' Icc 0 1) := by
  obtain ⟨hp, ψ, hc, h0, hm, -, -⟩ := hγ
  have hψ : Canon.Skein.IsCornerChart S p ψ := ⟨hp, hc, h0, hm⟩
  have hχ := isCornerChart_puncturedChart hψ
  obtain ⟨χ, hχ', H⟩ := hasCornerChart_of_isPuncturedBordered hS (isProperArc_comp_scaledArch hχ)
    ⟨_, by
      rw [image_comp, image_scaledArch]
      exact isCornerCurveAt_self hχ⟩
  refine ⟨χ, hχ', fun g hg hnt ε ε' β hβ j hgβ => H g hg hnt (hgβ.trans ?_)⟩
  refine (areParallel_cornerArc hψ (continuous_scaledArch 1).continuousOn
    (fun t ht => scaledArch_ne_zero one_pos ht) (scaledArch_endTime 1) ?_ hβ j).symm
  norm_num [scaledArch_val_one]

end Published.Links.MullerDiagram

end
