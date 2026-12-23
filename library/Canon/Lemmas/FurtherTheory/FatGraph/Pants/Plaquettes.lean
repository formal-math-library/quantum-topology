import Canon.Lemmas.FurtherTheory.FatGraph.Pants.Embedding
import Canon.Lemmas.FurtherTheory.FatGraph.Puncture
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The fat graph of two annuli in the plane without the origin

The surface of two annuli leaves out of the plane without the origin a round disc, in which the
cilium ends, and two rectangles, the one without the origin and the other round infinity.

## Main definitions

* `FurtherTheory.FatGraph.Pants.puncturedPlane`: the plane without the origin.
* `FurtherTheory.FatGraph.Pants.pantsGraph`: the fat graph.
-/

open Set Function Metric Topology FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph.Pants

open DefectTQFT.AGS Annulus

/-- The plane without the origin, the sphere with two punctures. -/
def puncturedPlane : TopologicalSpace.Opens Plane := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- A rectangle round the origin. -/
def box : Set Plane := {w | w 0 ∈ Icc (-1 / 4 : ℝ) (1 / 4) ∧ w 1 ∈ Icc (-1 / 4 : ℝ) (1 / 2)}

theorem convex_box : Convex ℝ box := by
  have h : ∀ j : Fin 2, IsLinearMap ℝ fun q : Plane => q j := fun j =>
    IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)
  exact ((convex_halfSpace_ge (h 0) _).inter (convex_halfSpace_le (h 0) _)).inter
    ((convex_halfSpace_ge (h 1) _).inter (convex_halfSpace_le (h 1) _))

theorem isClosed_box : IsClosed box := by
  have h : ∀ j : Fin 2, Continuous fun q : Plane => q j := fun j => by fun_prop
  exact (isClosed_Icc.preimage (h 0)).inter (isClosed_Icc.preimage (h 1))

theorem norm_le_of_mem_box {w : Plane} (h : w ∈ box) : ‖w‖ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith

/-- A homeomorphism of the plane that makes the rectangle round. -/
theorem exists_homeomorph_box : ∃ H : Plane ≃ₜ Plane, H 0 = 0 ∧
    ∀ w, H w ∈ closedBall (0 : Plane) 1 ↔ w ∈ box := by
  have h0 : box ∈ 𝓝 (0 : Plane) := by
    have h : ∀ j : Fin 2, Continuous fun q : Plane => q j := fun j => by fun_prop
    filter_upwards [(isOpen_Ioo.preimage (h 0)).mem_nhds (x := 0)
      (show (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) by norm_num), (isOpen_Ioo.preimage (h 1)).mem_nhds
        (x := 0) (show (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 2) by norm_num)] with w h1 h2
    exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
  have hb : Bornology.IsVonNBounded ℝ box := (NormedSpace.isVonNBounded_iff ℝ).2
    (isBounded_closedBall.subset fun w hw => mem_closedBall_zero_iff.2 (norm_le_of_mem_box hw))
  refine ⟨gaugeRescaleHomeomorph box (closedBall 0 1) convex_box h0 hb (convex_closedBall 0 1)
    (closedBall_mem_nhds _ one_pos) (NormedSpace.isVonNBounded_closedBall ℝ _ 1),
      gaugeRescale_zero _ _, fun w => ?_⟩
  have h := image_gaugeRescaleHomeomorph_closure convex_box h0 hb (convex_closedBall (0 : Plane) 1)
    (closedBall_mem_nhds _ one_pos) (NormedSpace.isVonNBounded_closedBall ℝ _ 1)
  rw [isClosed_box.closure_eq, isClosed_closedBall.closure_eq] at h
  exact (Set.ext_iff.1 h _).symm.trans (Homeomorph.injective _).mem_set_image

/-- The closed set of the points that the inversion carries into the rectangle round `p`. -/
def hole (p : Plane) : Set puncturedPlane :=
  {v | (v : Plane) ≠ far ∧ exchange (v - far) - p ∈ box}

/-- The disc in which the cilium ends. -/
def disc : Set puncturedPlane := {v | ‖(v : Plane) - !₂[3 / 2, -3]‖ ≤ 3}

theorem continuousAt_exchange {v : Plane} (hv : v ≠ 0) : ContinuousAt exchange v :=
  (isLocalDiffeomorphAt_exchange hv).contMDiffAt.continuousAt

/-- The other puncture is at infinity. -/
theorem exchange_neg_far : exchange (0 - far) = !₂[2, 0] := by
  rw [exchange_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> norm_num [far, EuclideanSpace.norm_sq_eq]

theorem isClosed_hole (p : Plane) : IsClosed (hole p) := by
  have h : hole p = {v : puncturedPlane | 3 / (‖p‖ + 1) ≤ ‖(v : Plane) - far‖} ∩
      (fun v : puncturedPlane => exchange (v - far) - p) ⁻¹' box := by
    ext v
    refine and_congr_left fun hv => ⟨fun hne => ?_, fun hle h => ?_⟩
    · have h1 : ‖exchange (v - far)‖ ≤ ‖p‖ + 1 := by
        rw [← add_sub_cancel p (exchange (v - far))]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_le_of_mem_box hv)
      have h2 : 0 < ‖(v : Plane) - far‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [norm_exchange, div_le_iff₀ h2] at h1
      exact (div_le_iff₀' (by positivity)).2 h1
    · have : 0 < 3 / (‖p‖ + 1) := by positivity
      rw [mem_ofPred_eq, h, sub_self, norm_zero] at hle
      linarith
  rw [h]
  refine ContinuousOn.preimage_isClosed_of_isClosed (fun v hv => ContinuousAt.continuousWithinAt ?_)
    (isClosed_le continuous_const (by fun_prop)) isClosed_box
  have hne : (v : Plane) - far ≠ 0 := fun h => by
    have : 0 < 3 / (‖p‖ + 1) := by positivity
    rw [mem_ofPred_eq, h, norm_zero] at hv
    linarith
  exact ((continuousAt_exchange hne).comp (f := fun v : puncturedPlane => (v : Plane) - far)
    (by fun_prop)).sub continuousAt_const

theorem exchange_ne_zero {v : Plane} (hv : v ≠ 0) : exchange v ≠ 0 := fun h => by
  have h' := congrArg norm h
  rw [norm_exchange, norm_zero, div_eq_zero_iff] at h'
  exact hv (norm_eq_zero.1 (h'.resolve_left (by norm_num)))

/-- Each rectangle lacks one interior point. -/
theorem nonempty_hole_homeomorph {p : Plane} (hp : p = 0 ∨ p = !₂[2, 0]) :
    Nonempty (hole p ≃ₜ ↥(closedBall (0 : Plane) 1 \ {0})) := by
  obtain ⟨H, H0, hH⟩ := exists_homeomorph_box
  -- the inversion does not take the value `p`
  have h1 : ∀ v : hole p, exchange (v.1 - far) - p ≠ 0 := fun v h => by
    rcases hp with rfl | rfl
    · exact exchange_ne_zero (sub_ne_zero.2 v.2.1) (by simpa using h)
    · exact v.1.2 (sub_left_injective
        (exchange_injective ((sub_eq_zero.1 h).trans exchange_neg_far.symm)))
  -- nor the other one near `p`
  have h2 : ∀ u : ↥(closedBall (0 : Plane) 1 \ {0}),
      p + H.symm u ≠ 0 ∧ p + H.symm u ≠ !₂[2, 0] := fun u => by
    have hb : H.symm u ∈ box := (hH _).1 (by simpa using u.2.1)
    have hne : H.symm u ≠ 0 := fun h => u.2.2 ((H.toEquiv.symm_apply_eq.1 h).trans H0)
    rcases hp with rfl | rfl
    · refine ⟨by simpa using hne, fun h => ?_⟩
      have := hb.1.2
      rw [zero_add] at h
      rw [h] at this
      norm_num at this
    · refine ⟨fun h => ?_, fun h => hne (add_eq_left.1 h)⟩
      have := hb.1.1
      rw [eq_neg_of_add_eq_zero_right h] at this
      norm_num at this
  refine ⟨{
    toFun := fun v => ⟨H (exchange (v.1 - far) - p), (hH _).2 v.2.2, fun h =>
      h1 v (H.injective (h.trans H0.symm))⟩
    invFun := fun u => ⟨⟨far + exchange (p + H.symm u), fun h => (h2 u).2 ?_⟩, ?_, ?_⟩
    left_inv := fun v => ?_
    right_inv := fun u => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · rw [← exchange_neg_far, ← eq_sub_of_add_eq' h, exchange_exchange (h2 u).1]
  · exact fun h => exchange_ne_zero (h2 u).1 (add_eq_left.1 h)
  · show exchange (far + exchange (p + H.symm u) - far) - p ∈ box
    rw [add_sub_cancel_left, exchange_exchange (h2 u).1, add_sub_cancel_left]
    exact (hH _).1 (by simpa using u.2.1)
  · refine Subtype.ext (Subtype.ext ?_)
    show far + exchange (p + H.symm (H (exchange (v.1 - far) - p))) = v.1
    rw [H.symm_apply_apply, add_sub_cancel, exchange_exchange (sub_ne_zero.2 v.2.1), add_sub_cancel]
  · refine Subtype.ext ?_
    show H (exchange (far + exchange (p + H.symm u) - far) - p) = u
    rw [add_sub_cancel_left, exchange_exchange (h2 u).1, add_sub_cancel_left, H.apply_symm_apply]
  · refine Continuous.subtype_mk (H.continuous.comp (Continuous.sub ?_ continuous_const)) _
    exact continuous_iff_continuousAt.2 fun v => (continuousAt_exchange (sub_ne_zero.2 v.2.1)).comp
      (f := fun v : hole p => (v.1 : Plane) - far) (by fun_prop)
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.add ?_) _) _
    exact continuous_iff_continuousAt.2 fun u => (continuousAt_exchange (h2 u).1).comp
      (f := fun u : ↥(closedBall (0 : Plane) 1 \ {0}) => p + H.symm u) (by fun_prop)

theorem isPreconnected_hole {p : Plane} (hp : p = 0 ∨ p = !₂[2, 0]) : IsPreconnected (hole p) := by
  obtain ⟨h⟩ := nonempty_hole_homeomorph hp
  have : PreconnectedSpace ↥(closedBall (0 : Plane) 1 \ {0}) := by
    refine isPreconnected_iff_preconnectedSpace.1 ?_
    convert isPreconnected_norm_mem (isPreconnected_Ioc (a := (0 : ℝ)) (b := 1))
      Ioc_subset_Ioi_self using 1
    ext x
    simp [and_comm]
  exact isPreconnected_iff_preconnectedSpace.2
    (h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous)

theorem mem_disc_iff {v : puncturedPlane} :
    v ∈ disc ↔ (v : Plane) ≠ far → exchange (v - far) 1 ≤ -1 / 2 := by
  have h : v ∈ disc ↔ ‖(v : Plane) - far‖ ^ 2 + 6 * ((v : Plane) - far) 1 ≤ 0 := by
    show ‖_‖ ≤ (3 : ℝ) ↔ _
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    constructor <;> intro h <;> simp [far] at h ⊢ <;> linarith
  rw [h]
  by_cases hv : (v : Plane) = far
  · simp [hv]
  · have h1 : 0 < ‖(v : Plane) - far‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hv)
      positivity
    have e : exchange (v - far) 1 = 3 * ((v : Plane) - far) 1 / ‖(v : Plane) - far‖ ^ 2 := by
      rw [exchange_apply]
      rfl
    rw [e, div_le_iff₀ h1]
    constructor
    · intro h _
      linarith
    · intro h
      linarith [h hv]

theorem nonempty_disc_homeomorph : Nonempty (disc ≃ₜ closedBall (0 : Plane) 1) := by
  have hne : ∀ u : closedBall (0 : Plane) 1,
      !₂[3 / 2, -3] + (3 : ℝ) • (u : Plane) ≠ 0 := fun u h => by
    have h1 := mem_closedBall_zero_iff.1 u.2
    have h2 : ‖(3 : ℝ) • (u : Plane)‖ = ‖(!₂[3 / 2, -3] : Plane)‖ := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg]
    rw [norm_smul, EuclideanSpace.norm_eq !₂[3 / 2, -3], eq_comm, Real.sqrt_eq_iff_mul_self_eq
      (by positivity) (by positivity)] at h2
    norm_num [Fin.sum_univ_two] at h2
    nlinarith [norm_nonneg (u : Plane)]
  refine ⟨{
    toFun := fun v => ⟨(3⁻¹ : ℝ) • ((v.1 : Plane) - !₂[3 / 2, -3]), ?_⟩
    invFun := fun u => ⟨⟨!₂[3 / 2, -3] + (3 : ℝ) • (u : Plane), hne u⟩, ?_⟩
    left_inv := fun v => ?_
    right_inv := fun u => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · have h : ‖(v.1 : Plane) - !₂[3 / 2, -3]‖ ≤ 3 := v.2
    rw [mem_closedBall_zero_iff, norm_smul]
    norm_num
    linarith
  · show ‖!₂[3 / 2, -3] + (3 : ℝ) • (u : Plane) - !₂[3 / 2, -3]‖ ≤ 3
    have h1 := mem_closedBall_zero_iff.1 u.2
    rw [add_sub_cancel_left, norm_smul]
    norm_num
    linarith
  · exact Subtype.ext (Subtype.ext (by simp))
  · exact Subtype.ext (by simp)
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

/-- The map of the surface to the plane without the origin. -/
def pantsMap : C(GluingPattern.Carrier.{0} (standardPattern 0 2), puncturedPlane) :=
  restrictCod ⟨pants, isLocalDiffeomorph_pants.contMDiff.continuous⟩ puncturedPlane fun m h => by
    have h' := (mem_range_pants.1 ⟨m, h⟩).2.2
    rw [exchange_neg_far] at h'
    norm_num [boxes] at h'

theorem mem_boxes_iff {w : Plane} : w ∈ boxes ↔ w - 0 ∈ box ∨ w - !₂[2, 0] ∈ box := by
  simp only [boxes, box, mem_ofPred_eq, mem_Icc, PiLp.sub_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h1, h2⟩ | h, h'⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, h'⟩
    · exact Or.inl ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨⟨h1, h2⟩, h'⟩)
    · exact ⟨Or.inr h, h'⟩
    · exact ⟨Or.inl ⟨by linarith, by linarith⟩, h'⟩

theorem compl_range_pantsMap : (range pantsMap)ᶜ = disc ∪ (hole 0 ∪ hole !₂[2, 0]) := by
  ext v
  have h : v ∈ range pantsMap ↔ (v : Plane) ∈ range pants :=
    ⟨fun ⟨m, hm⟩ => ⟨m, congrArg Subtype.val hm⟩, fun ⟨m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩
  have h' : v ∈ hole 0 ∪ hole !₂[2, 0] ↔ (v : Plane) ≠ far ∧ exchange (v - far) ∈ boxes := by
    rw [mem_boxes_iff, and_or_left]
    rfl
  rw [mem_compl_iff, h, mem_range_pants, mem_union, mem_disc_iff, h', ← not_lt, neg_div]
  tauto

/-- The disc and the two rectangles do not meet. -/
theorem disjoint_disc_hole (p : Plane) (hp : p = 0 ∨ p = !₂[2, 0]) : Disjoint disc (hole p) := by
  refine Set.disjoint_left.2 fun v hv h => ?_
  have h1 := mem_disc_iff.1 hv h.1
  have h2 := h.2.2.1
  rcases hp with rfl | rfl <;> simp at h2 <;> linarith

theorem disjoint_hole_hole : Disjoint (hole 0) (hole !₂[2, 0]) := by
  refine Set.disjoint_left.2 fun v h h' => ?_
  have h1 := h.2.1.2
  have h2 := h'.2.1.1
  simp at h1 h2
  linarith

/-- One of two disjoint closed sets is a component of their union if it is connected. -/
theorem connectedComponentIn_union {X : Type*} [TopologicalSpace X] {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L) (hc : IsPreconnected K) {x : X}
    (hx : x ∈ K) : connectedComponentIn (K ∪ L) x = K := by
  refine Subset.antisymm ?_ (hc.subset_connectedComponentIn hx subset_union_left)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K L hK
    hL (connectedComponentIn_subset _ _)
      (by rw [hd.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact Set.disjoint_left.1 hd hx (h (mem_connectedComponentIn (Or.inl hx)))

theorem isClosed_disc : IsClosed disc := isClosed_le (by fun_prop) continuous_const

theorem isPreconnected_disc : IsPreconnected disc := by
  obtain ⟨h⟩ := nonempty_disc_homeomorph
  have : PreconnectedSpace ↥(closedBall (0 : Plane) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  exact isPreconnected_iff_preconnectedSpace.2
    (h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous)

theorem component_disc {v : puncturedPlane} (hv : v ∈ disc) :
    connectedComponentIn (range pantsMap)ᶜ v = disc := by
  rw [compl_range_pantsMap]
  exact connectedComponentIn_union isClosed_disc ((isClosed_hole _).union (isClosed_hole _))
    ((disjoint_disc_hole _ (.inl rfl)).union_right (disjoint_disc_hole _ (.inr rfl)))
      isPreconnected_disc hv

theorem component_hole {p : Plane} (hp : p = 0 ∨ p = !₂[2, 0]) {v : puncturedPlane}
    (hv : v ∈ hole p) : connectedComponentIn (range pantsMap)ᶜ v = hole p := by
  rcases hp with rfl | rfl
  · rw [compl_range_pantsMap, union_left_comm]
    exact connectedComponentIn_union (isClosed_hole _) (isClosed_disc.union (isClosed_hole _))
      ((disjoint_disc_hole _ (.inl rfl)).symm.union_right disjoint_hole_hole)
        (isPreconnected_hole (.inl rfl)) hv
  · rw [compl_range_pantsMap, union_comm (hole 0), union_left_comm]
    exact connectedComponentIn_union (isClosed_hole _) (isClosed_disc.union (isClosed_hole _))
      ((disjoint_disc_hole _ (.inr rfl)).symm.union_right disjoint_hole_hole.symm)
        (isPreconnected_hole (.inr rfl)) hv

theorem exchange_pantsMap (m : GluingPattern.Carrier.{0} (standardPattern 0 2)) :
    exchange (pantsMap m - far) = flat m := by
  show exchange (far + exchange (flat m) - far) = flat m
  rw [add_sub_cancel_left, exchange_exchange (flat_ne_zero m)]

/-- No puncture is an end of the surface. -/
theorem isCompact_closure_range_pantsMap : IsCompact (closure (range pantsMap)) := by
  have hc : IsCompact (closure (range pants)) := by
    refine (isBounded_closedBall (x := far) (r := 12)).subset ?_ |>.isCompact_closure
    rintro _ ⟨m, rfl⟩
    rw [mem_closedBall, dist_eq_norm, pants, add_sub_cancel_left, norm_exchange,
      div_le_iff₀ (norm_pos_iff.2 (flat_ne_zero m))]
    by_contra! h
    have h1 : ‖flat m‖ ≤ 1 / 4 := by linarith
    have h2 := fun i => abs_le.1 ((PiLp.norm_apply_le (flat m) i).trans h1)
    refine (range_flat.subset (mem_range_self m)).2 ⟨Or.inr ⟨?_, (h2 0).2⟩, ?_, ?_⟩ <;>
      linarith [(h2 0).1, (h2 1).1, (h2 1).2]
  have h0 : closure (range pants) ⊆ puncturedPlane := by
    rintro v hv (rfl : v = 0)
    have hne : (0 : Plane) - far ≠ 0 := fun h => by
      have h' := congrArg (fun q : Plane => q 0) h
      norm_num [far] at h'
    have h1 : ContinuousAt (fun v : Plane => exchange (v - far)) 0 :=
      (continuousAt_exchange hne).comp (f := fun v : Plane => v - far) (by fun_prop)
    have hj : ∀ j : Fin 2, Continuous fun q : Plane => q j := fun j => by fun_prop
    have h2 := h1.eventually (((isOpen_Ioo.preimage (hj 0)).inter
      (isOpen_Ioo.preimage (hj 1))).mem_nhds (x := exchange (0 - far))
        (show exchange (0 - far) 0 ∈ Ioo (7 / 4 : ℝ) (9 / 4) ∧
          exchange (0 - far) 1 ∈ Ioo (-1 / 4 : ℝ) (1 / 2) by
            rw [exchange_neg_far]; norm_num))
    obtain ⟨v, hv, h3, h4⟩ := ((mem_closure_iff_frequently.1 hv).and_eventually h2).exists
    exact (mem_range_pants.1 hv).2.2
      ⟨Or.inl (Ioo_subset_Icc_self h3), Ioo_subset_Icc_self h4⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← range_comp]
  exact IsInducing.subtypeVal.isCompact_preimage' hc (h0.trans Subtype.range_coe.superset)

/-- **The fat graph of two annuli in the plane without the origin.** -/
def pantsGraph : FatGraph (standardPattern 0 2)
    ((Manifold.Orientation.euclidean 2).restrictOpens puncturedPlane) where
  toMap := pantsMap
  isFatGraphEmbedding := by
    have hd := Manifold.isLocalDiffeomorph_codRestrict_opens isLocalDiffeomorph_pants puncturedPlane
      fun m => (pantsMap m).2
    refine ⟨.of_continuous_injective_isOpenMap pantsMap.continuous
      (fun m m' h => injective_pants (congrArg Subtype.val h)) hd.isOpenMap, hd, fun m => ?_,
        isCompact_closure_range_pantsMap, fun v hv => ?_⟩
    · exact Manifold.Orientation.PreservesAt.of_comp_left
        (g := (Subtype.val : puncturedPlane → Plane))
        ((-Manifold.Orientation.euclidean 2).restrictOpens_preserves puncturedPlane _)
        (reverses_pants m) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (hd.contMDiff.mdifferentiable (by simp) m)
    · rw [compl_range_pantsMap] at hv
      rcases hv with hv | hv | hv
      · exact Or.inl (component_disc hv ▸ nonempty_disc_homeomorph)
      · exact Or.inr (component_hole (.inl rfl) hv ▸ nonempty_hole_homeomorph (.inl rfl))
      · exact Or.inr (component_hole (.inr rfl) hv ▸ nonempty_hole_homeomorph (.inr rfl))

/-- The cilium ends in the disc. -/
theorem mem_disc_of_mem_closure {v : puncturedPlane}
    (hv : v ∈ closure (pantsMap '' cilium (standardPattern 0 2))) (hv' : v ∉ range pantsMap) :
    v ∈ disc := by
  refine (compl_range_pantsMap.subset hv').resolve_right fun h => ?_
  have h1 : ∃ p : Plane, p 0 ≤ 2 ∧ v ∈ hole p := h.elim (fun h => ⟨0, by simp, h⟩) fun h =>
    ⟨!₂[2, 0], by simp, h⟩
  obtain ⟨p, hp, hne, hb, -⟩ := h1
  have h2 : exchange (v - far) 0 < 3 := by
    have := hb.2
    simp at this
    linarith
  have h3 : ContinuousAt (fun v : puncturedPlane => exchange (v - far) 0) v :=
    ((PiLp.continuous_apply 2 _ 0).continuousAt).comp ((continuousAt_exchange
      (sub_ne_zero.2 hne)).comp (f := fun v : puncturedPlane => (v : Plane) - far) (by fun_prop))
  obtain ⟨_, ⟨m, hm, rfl⟩, hlt⟩ := ((mem_closure_iff_frequently.1 hv).and_eventually
    (h3.eventually (isOpen_Iio.mem_nhds h2))).exists
  have h4 : flat m 0 = 3 := by
    show 3 - m.down.1.1 0 = 3
    rw [hm.2, sub_zero]
  rw [exchange_pantsMap, h4] at hlt
  exact lt_irrefl _ hlt

end FurtherTheory.FatGraph.Pants
